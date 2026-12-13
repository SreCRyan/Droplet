#include <windows.h>
#include <commdlg.h>
#include <shlobj.h>
#include <mmsystem.h>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>
#include <map>
#include <cmath>
#include <algorithm>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <climits>
#include <sstream>
#include <cctype>
#include <iterator>
#include <utility>
#include <stdexcept>
void UpdateTimelineScroll(HWND hwnd);

namespace fs = std::filesystem;


// Droplet stores phoneme aliases as UTF-8. Win32 EDIT controls use UTF-16,
// so convert only at the UI boundary instead of treating UTF-8 bytes as letters.
std::string WideToUTF8(const std::wstring& text) {
    if (text.empty()) return {};
    int needed = WideCharToMultiByte(CP_UTF8, 0, text.c_str(), -1, nullptr, 0, nullptr, nullptr);
    if (needed <= 1) return {};
    std::string result(static_cast<size_t>(needed), '\0');
    WideCharToMultiByte(CP_UTF8, 0, text.c_str(), -1, result.data(), needed, nullptr, nullptr);
    result.resize(static_cast<size_t>(needed - 1));
    return result;
}

std::wstring UTF8ToWide(const std::string& text) {
    if (text.empty()) return {};
    int needed = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, text.c_str(), -1, nullptr, 0);
    if (needed <= 1) return {};
    std::wstring result(static_cast<size_t>(needed), L'\0');
    MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, text.c_str(), -1, result.data(), needed);
    result.resize(static_cast<size_t>(needed - 1));
    return result;
}

// UTAU voicebanks are frequently distributed with CP932/Shift-JIS oto.ini files.
// Keep the engine's internal strings UTF-8, decoding legacy text only at import.
std::string DecodeVoicebankText(const std::string& bytes) {
    if (bytes.empty()) return {};
    std::string raw = bytes;
    if (raw.size() >= 3 && (unsigned char)raw[0] == 0xEF &&
        (unsigned char)raw[1] == 0xBB && (unsigned char)raw[2] == 0xBF) raw.erase(0, 3);
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, raw.c_str(), (int)raw.size(), nullptr, 0);
    if (n > 0) {
        std::wstring w((size_t)n, L'\0');
        MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, raw.c_str(), (int)raw.size(), w.data(), n);
        return WideToUTF8(w);
    }
    n = MultiByteToWideChar(932, 0, raw.c_str(), (int)raw.size(), nullptr, 0); // CP932
    if (n <= 0) return raw;
    std::wstring w((size_t)n, L'\0');
    MultiByteToWideChar(932, 0, raw.c_str(), (int)raw.size(), w.data(), n);
    return WideToUTF8(w);
}

std::string GetWindowTextUTF8(HWND control) {
    int length = GetWindowTextLengthW(control);
    if (length <= 0) return {};
    std::wstring wide(static_cast<size_t>(length + 1), L'\0');
    GetWindowTextW(control, wide.data(), length + 1);
    wide.resize(static_cast<size_t>(length));
    return WideToUTF8(wide);
}

void SetWindowTextUTF8(HWND control, const std::string& text) {
    if (!control) return;
    std::wstring wide = UTF8ToWide(text);
    SetWindowTextW(control, wide.c_str());
}

// --- Globals ---
HWND hMainWindow, hEditLyric, hBtnAdd, hBtnPlay, hBtnExportZip, hPitchBend, hComboSinger, hBtnMakeSinger, hBtnImportZip, hBtnLoadFolder;
HWND hComboTrack = NULL, hBtnAddTrack = NULL;
HWND hEditNotePitch = NULL, hBtnApplyPitch = NULL, hRecPitchEdit = NULL, hBtnApplyLyric = NULL;
HWND hPitchScroll = NULL, hBtnSingerSettings = NULL;
HWND hSingerSettings = NULL, hOtoEdit = NULL;
HWND hBitmapWindow = NULL;
int pitchViewTop = 71; // top MIDI note visible in piano roll
int bitmapPixels[64 * 64] = {};
int bitmapDrawColor = RGB(40, 190, 190);
int bitmapScale = 6;
struct OtoEntry { std::string alias; double offset=0, consonant=0, cutoff=0, preutterance=0, overlap=0; std::string wav; };
std::map<std::string, OtoEntry> otoEntries;
bool otoWasProvided = false;

std::map<std::string, int> recordedBasePitches;
std::map<std::string, int> phonemeBasePitch;
const int DEFAULT_BASE_PITCH = 60;
const int MIN_NOTE_PITCH = 0;   // MIDI C-1
const int MAX_NOTE_PITCH = 127; // G9
const int DEFAULT_NOTE_PITCH = 48; // C3: one octave below the old default
const int PITCH_ROW_H = 16;
std::string currentSingerPath = "";
std::string currentSingerName = "No Singer Loaded";
std::map<std::string, std::vector<float>> phonemeAudio;
std::vector<std::string> availablePhonemes;

// Modern arrangement / piano-roll layout. The left column is the track list;
// the piano keyboard occupies the narrow strip immediately left of the grid.
const int TRACK_PANEL_X = 12;
const int TRACK_PANEL_W = 176;
const int TRACK_ROW_H = 58;
const int KEYBOARD_W = 38;
const int PR_X = 220;
const int PR_Y = 176;
int PR_W = 1000;
int PR_H = 440;
int timelineScrollX = 0;
int timelineContentWidth = 3000;
int trackListScroll = 0;

enum Tool { TOOL_SELECT, TOOL_DRAW, TOOL_ERASE, TOOL_BEND };
Tool currentTool = TOOL_DRAW;

bool isPlaying = false;
DWORD playStartTime = 0;
DWORD totalPlayTimeMs = 0;
int playheadX = -1;
int playheadStartX = -1;

struct SampleAnalysis {
    size_t activeStart = 0;
    size_t activeEnd = 0;
    size_t likelyVowelStart = 0;
    float peak = 0.0f;
    float rms = 0.0f;
};

struct Note {
    int time;
    int pitch;
    int length;
    std::string lyric;
    float pitchBend;
};

// Each track owns its notes and the voicebank snapshot assigned to it.
// This lets different tracks render with different UTAU voicebanks.
struct Track {
    std::string name;
    std::vector<Note> notes;
    std::string singerPath;
    std::string singerName = "No Singer Loaded";
    std::map<std::string, std::vector<float>> audio;
    std::map<std::string, OtoEntry> oto;
    std::map<std::string, int> basePitches;
    std::map<std::string, SampleAnalysis> analysis;
};

std::vector<Track> projectTracks;
int activeTrackIndex = 0;
Track& ActiveTrack() {
    if (projectTracks.empty()) {
        Track t; t.name = "Track 1"; projectTracks.push_back(std::move(t));
    }
    if (activeTrackIndex < 0 || activeTrackIndex >= (int)projectTracks.size()) activeTrackIndex = 0;
    return projectTracks[(size_t)activeTrackIndex];
}
int selectedNote = -1;
bool isDragging = false;
bool isResizing = false; // NEW
int dragOffsetX = 0;
int dragOffsetY = 0;

// --- Recording Globals ---
HWND hSetupWindow = NULL, hRecWindow = NULL;
HWND hSetupName, hSetupPhonemes;
HWND hRecLblName, hRecLblPhoneme, hRecStatus, hBtnRecStart, hBtnRecLoad, hBtnRecStop, hBtnRecPreview, hBtnRecNext, hRecWaveform, hSliderStart, hSliderEnd;
bool isRecordingMic = false;
HWAVEIN hWaveIn = NULL;
WAVEHDR waveHeader = {0};
std::vector<short> micBuffer;
std::vector<float> currentRecBuffer;

std::string newSingerName = "";
std::vector<std::string> customPhonemes;
int currentRecIdx = 0;
int cutStartSample = 0;
int cutEndSample = 0;
int maxRecSamples = 44100 * 5;

// --- Audio Helpers ---
void WriteWAV(const std::string& path, const std::vector<float>& audio, int sampleRate = 44100) {
    std::ofstream file(path, std::ios::binary);
    if (!file) return;
    int dataSize = audio.size() * sizeof(short);
    int fileSize = 36 + dataSize;
    file.write("RIFF", 4); file.write(reinterpret_cast<const char*>(&fileSize), 4);
    file.write("WAVEfmt ", 8);
    int fmtSize = 16; file.write(reinterpret_cast<const char*>(&fmtSize), 4);
    short format = 1; file.write(reinterpret_cast<const char*>(&format), 2);
    short channels = 1; file.write(reinterpret_cast<const char*>(&channels), 2);
    file.write(reinterpret_cast<const char*>(&sampleRate), 4);
    int byteRate = sampleRate * channels * sizeof(short); file.write(reinterpret_cast<const char*>(&byteRate), 4);
    short blockAlign = channels * sizeof(short); file.write(reinterpret_cast<const char*>(&blockAlign), 2);
    short bitsPerSample = 16; file.write(reinterpret_cast<const char*>(&bitsPerSample), 2);
    file.write("data", 4); file.write(reinterpret_cast<const char*>(&dataSize), 4);
    for (float f : audio) {
        short s = (short)(std::max(-1.0f, std::min(1.0f, f)) * 32767.0f);
        file.write(reinterpret_cast<const char*>(&s), sizeof(short));
    }
    file.close();
}

// Automatic sample analysis. We deliberately KEEP the original recording:
// trimming every WAV by a fixed loudness threshold can destroy quiet consonants.
// The measurements are used by the renderer for gentle fades and timing hints.
std::map<std::string, SampleAnalysis> sampleAnalysis;

SampleAnalysis AnalyzeSample(const std::vector<float>& audio) {
    SampleAnalysis a;
    if (audio.empty()) return a;
    a.activeEnd = audio.size() - 1;
    double sum = 0.0;
    for (float v : audio) { a.peak = std::max(a.peak, std::abs(v)); sum += (double)v * v; }
    a.rms = (float)std::sqrt(sum / audio.size());
    // Use short-window energy so quiet lead-in consonants are not discarded.
    const size_t window = 220; // 5 ms at 44.1 kHz
    const float threshold = std::max(0.003f, a.peak * 0.035f);
    size_t first = 0, last = audio.size();
    for (size_t i = 0; i < audio.size(); i += window) {
        float peak = 0.0f;
        for (size_t j = i; j < std::min(audio.size(), i + window); ++j) peak = std::max(peak, std::abs(audio[j]));
        if (peak >= threshold) { first = i; break; }
    }
    for (size_t i = audio.size(); i > 0;) {
        size_t begin = i > window ? i - window : 0;
        float peak = 0.0f;
        for (size_t j = begin; j < i; ++j) peak = std::max(peak, std::abs(audio[j]));
        if (peak >= threshold) { last = i; break; }
        i = begin;
    }
    a.activeStart = first;
    a.activeEnd = last > 0 ? last - 1 : audio.size() - 1;
    // Estimate where sustained/voiced energy begins. This is only a hint, not
    // an oto.ini replacement or a claim of perfect phoneme recognition.
    a.likelyVowelStart = first;
    const float voicedThreshold = std::max(0.012f, a.peak * 0.12f);
    for (size_t i = first; i < audio.size(); i += window) {
        double e = 0.0; size_t n = 0;
        for (size_t j = i; j < std::min(audio.size(), i + window); ++j) { e += (double)audio[j] * audio[j]; ++n; }
        if (n && std::sqrt(e / n) >= voicedThreshold) { a.likelyVowelStart = i; break; }
    }
    return a;
}

std::vector<float> AutoCutAudio(std::vector<float> audio) {
    // Kept as a compatibility wrapper for the existing loader. Analysis is
    // non-destructive: the complete WAV remains available to the synthesizer.
    return audio;
}

std::vector<float> LoadWAV(const fs::path& path) {
    std::vector<float> audio;
    std::ifstream file(path, std::ios::binary);
    if (!file) return audio;
    char riff[4], wave[4];
    uint32_t riffSize = 0;
    file.read(riff, 4); file.read(reinterpret_cast<char*>(&riffSize), 4); file.read(wave, 4);
    if (!file || std::memcmp(riff, "RIFF", 4) != 0 || std::memcmp(wave, "WAVE", 4) != 0) return audio;

    uint16_t format = 0, channels = 0, bits = 0, blockAlign = 0;
    uint32_t sampleRate = 0;
    std::vector<unsigned char> data;
    while (file && !file.eof()) {
        char chunkId[4]; uint32_t chunkSize = 0;
        file.read(chunkId, 4);
        if (!file) break;
        file.read(reinterpret_cast<char*>(&chunkSize), 4);
        if (!file) break;
        if (std::memcmp(chunkId, "fmt ", 4) == 0) {
            uint32_t fmtSize = chunkSize;
            file.read(reinterpret_cast<char*>(&format), 2);
            file.read(reinterpret_cast<char*>(&channels), 2);
            file.read(reinterpret_cast<char*>(&sampleRate), 4);
            uint32_t byteRate = 0;
            file.read(reinterpret_cast<char*>(&byteRate), 4);
            file.read(reinterpret_cast<char*>(&blockAlign), 2);
            file.read(reinterpret_cast<char*>(&bits), 2);
            if (fmtSize > 16) file.seekg(fmtSize - 16, std::ios::cur);
        } else if (std::memcmp(chunkId, "data", 4) == 0) {
            data.resize(chunkSize);
            if (chunkSize) file.read(reinterpret_cast<char*>(data.data()), chunkSize);
        } else {
            file.seekg(chunkSize, std::ios::cur);
        }
        if (chunkSize & 1) file.seekg(1, std::ios::cur);
    }
    if (data.empty() || channels == 0 || blockAlign == 0 || (format != 1 && format != 3)) return audio;
    if (!((format == 1 && (bits == 8 || bits == 16 || bits == 24 || bits == 32)) ||
          (format == 3 && bits == 32))) return audio;

    size_t frames = data.size() / blockAlign;
    audio.reserve(frames);
    for (size_t frame = 0; frame < frames; ++frame) {
        double mixed = 0.0;
        for (uint16_t ch = 0; ch < channels; ++ch) {
            const unsigned char* p = data.data() + frame * blockAlign + ch * (bits / 8);
            float value = 0.0f;
            if (format == 3 && bits == 32) {
                std::memcpy(&value, p, sizeof(float));
            } else if (bits == 8) {
                value = (static_cast<int>(p[0]) - 128) / 128.0f;
            } else if (bits == 16) {
                int16_t v; std::memcpy(&v, p, 2); value = v / 32768.0f;
            } else if (bits == 24) {
                int32_t v = (int32_t)p[0] | ((int32_t)p[1] << 8) | ((int32_t)p[2] << 16);
                if (v & 0x800000) v |= ~0xFFFFFF;
                value = v / 8388608.0f;
            } else if (bits == 32) {
                int32_t v; std::memcpy(&v, p, 4); value = static_cast<float>(v / 2147483648.0);
            }
            mixed += std::max(-1.0f, std::min(1.0f, value));
        }
        audio.push_back(static_cast<float>(mixed / channels));
    }
    // The engine currently assumes 44.1 kHz. Resample imported audio when needed.
    if (sampleRate != 44100 && sampleRate > 0 && !audio.empty()) {
        size_t outCount = static_cast<size_t>((double)audio.size() * 44100.0 / sampleRate);
        std::vector<float> converted(outCount);
        for (size_t i = 0; i < outCount; ++i) {
            double pos = (double)i * sampleRate / 44100.0;
            size_t a = std::min(static_cast<size_t>(pos), audio.size() - 1);
            size_t b = std::min(a + 1, audio.size() - 1);
            float f = static_cast<float>(pos - a);
            converted[i] = audio[a] * (1.0f - f) + audio[b] * f;
        }
        audio.swap(converted);
    }
    return audio;
}

// Semitone resampling is applied to vowels and consonants alike.
std::vector<float> PitchShift(const std::vector<float>& input, float semitones, int targetLength) {
    // Grain-based overlap/add pitch shifter. It keeps the requested note length
    // while changing the pitch inside short Hann-windowed grains. This is still
    // an experimental lightweight algorithm, but unlike the previous double
    // resampling it does not mathematically cancel its own pitch change.
    std::vector<float> output(std::max(0, targetLength), 0.0f);
    if (input.size() < 2 || targetLength <= 0) return output;

    const double ratio = std::pow(2.0, std::max(-24.0f, std::min(24.0f, semitones)) / 12.0);
    const int grain = std::min<int>(2048, std::max<int>(256, (int)input.size() / 4));
    const int synthesisHop = std::max(1, grain / 4);
    const double analysisHop = synthesisHop;
    std::vector<float> weight(output.size(), 0.0f);

    for (int outStart = 0; outStart < targetLength; outStart += synthesisHop) {
        const double centerIn = (targetLength <= 1) ? 0.0 :
            (double)outStart * (double)(input.size() - 1) / (double)(targetLength - 1);
        for (int j = 0; j < grain; ++j) {
            int outPos = outStart + j - grain / 2;
            if (outPos < 0 || outPos >= targetLength) continue;
            double local = (double)(j - grain / 2) * ratio;
            double srcPos = centerIn + local;
            // Reflect at sample boundaries instead of wrapping to the beginning.
            while (srcPos < 0.0 || srcPos > (double)(input.size() - 1)) {
                if (srcPos < 0.0) srcPos = -srcPos;
                if (srcPos > (double)(input.size() - 1)) srcPos = 2.0 * (input.size() - 1) - srcPos;
            }
            size_t a = (size_t)srcPos;
            size_t b = std::min(a + 1, input.size() - 1);
            float frac = (float)(srcPos - a);
            float sample = input[a] * (1.0f - frac) + input[b] * frac;
            float window = 0.5f - 0.5f * std::cos(2.0f * 3.14159265f * j / std::max(1, grain - 1));
            output[outPos] += sample * window;
            weight[outPos] += window;
        }
    }
    for (int i = 0; i < targetLength; ++i) {
        if (weight[i] > 0.0001f) output[i] /= weight[i];
    }
    const int fade = std::min(220, targetLength / 8);
    for (int i = 0; i < fade; ++i) {
        float g = 0.5f - 0.5f * std::cos(3.14159265f * (float)i / std::max(1, fade));
        output[i] *= g;
        output[targetLength - 1 - i] *= g;
    }
    return output;
}

// Explicit mode: spaces separate phonemes; | marks a new pronunciation group.
// Example: "h e l o | ch a i n". Multi-letter phonemes such as "kh" stay intact.
std::vector<std::string> TokenizeLyric(const std::string& text) {
    std::vector<std::string> tokens;
    if (text.empty()) return tokens;

    // Spaces mean explicit phoneme entry (e.g. "k a N"). Keep each token
    // intact, including multi-character Latin aliases and Unicode aliases.
    if (text.find_first_of(" \t\r\n|") != std::string::npos) {
        std::istringstream stream(text);
        std::string token;
        while (stream >> token) {
            if (token == "|") continue;
            // ASCII-only lowercase: never pass UTF-8 continuation bytes to tolower.
            for (char& ch : token) {
                unsigned char c = static_cast<unsigned char>(ch);
                if (c >= 'A' && c <= 'Z') ch = static_cast<char>(c - 'A' + 'a');
            }
            tokens.push_back(token);
        }
        return tokens;
    }

    // Automatic alias matching: longest UTF-8 byte sequence first, so a
    // voicebank alias such as "きゃ" wins over "き".
    std::vector<std::string> sorted = availablePhonemes;
    std::sort(sorted.begin(), sorted.end(), [](const std::string& a, const std::string& b) {
        return a.size() > b.size();
    });

    size_t position = 0;
    while (position < text.size()) {
        bool matched = false;
        for (const auto& alias : sorted) {
            if (!alias.empty() && text.compare(position, alias.size(), alias) == 0) {
                tokens.push_back(alias);
                position += alias.size();
                matched = true;
                break;
            }
        }
        if (matched) continue;

        // Skip one whole UTF-8 code point when no voicebank alias matches.
        const unsigned char lead = static_cast<unsigned char>(text[position]);
        size_t count = 1;
        if ((lead & 0xE0) == 0xC0) count = 2;
        else if ((lead & 0xF0) == 0xE0) count = 3;
        else if ((lead & 0xF8) == 0xF0) count = 4;
        position += std::min(count, text.size() - position);
    }
    return tokens;
}

// UTAU oto.ini parser. The app accepts pasted UTF-8 text and keeps the original
// file in the voicebank folder. Each line: filename=alias,offset,consonant,cutoff,preutterance,overlap
std::string TrimText(std::string v) {
    auto a=v.find_first_not_of(" \t\r\n"); if(a==std::string::npos) return {};
    auto b=v.find_last_not_of(" \t\r\n"); return v.substr(a,b-a+1);
}
double ParseOtoNumber(const std::string& value) {
    const std::string v = TrimText(value);
    if (v.empty()) return 0.0; // Empty numeric fields in oto.ini mean zero.
    size_t used = 0;
    double result = std::stod(v, &used);
    if (used != v.size() || !std::isfinite(result)) throw std::runtime_error("Invalid oto.ini number");
    return result;
}

void ParseOtoText(const std::string& text, const std::string& relativeFolder = "") {
    std::istringstream in(text); std::string line;
    while(std::getline(in,line)) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        line=TrimText(line);
        if(line.empty() || line[0]=='[' || line[0]==';' || line[0]=='#') continue;
        auto eq=line.find('='); if(eq==std::string::npos) continue;
        std::string wav=TrimText(line.substr(0,eq));
        if (wav.empty()) continue;
        std::string rhs=line.substr(eq+1);
        // Preserve empty comma-separated fields: e.g. alias,,,,100,50.
        std::vector<std::string> f;
        size_t from=0;
        for (;;) {
            size_t comma=rhs.find(',', from);
            f.push_back(TrimText(rhs.substr(from, comma == std::string::npos ? std::string::npos : comma-from)));
            if (comma == std::string::npos) break;
            from=comma+1;
        }
        if (f.size() > 6) f.resize(6);
        if (f.empty()) continue;
        try {
            OtoEntry e; e.wav=wav;
            e.alias=f[0].empty() ? fs::u8path(wav).stem().u8string() : f[0];
            if(e.alias.empty()) continue;
            if(!relativeFolder.empty()) e.wav=(fs::u8path(relativeFolder)/fs::u8path(wav)).lexically_normal().u8string();
            e.offset=f.size()>1?ParseOtoNumber(f[1]):0.0;
            e.consonant=f.size()>2?ParseOtoNumber(f[2]):0.0;
            e.cutoff=f.size()>3?ParseOtoNumber(f[3]):0.0;
            e.preutterance=f.size()>4?ParseOtoNumber(f[4]):0.0;
            e.overlap=f.size()>5?ParseOtoNumber(f[5]):0.0;
            // Negative timings are invalid for these four fields. Overlap may be negative in some banks.
            e.offset=std::max(0.0,e.offset);
            e.consonant=std::max(0.0,e.consonant);
            e.preutterance=std::max(0.0,e.preutterance);
            otoEntries[e.alias]=e;
        } catch(...) { /* Skip malformed entry without losing the rest of the bank. */ }
    }
}
std::string ReadWholeTextFile(const fs::path& p) {
    std::ifstream f(p, std::ios::binary); if(!f) return {};
    std::ostringstream ss; ss<<f.rdbuf(); return DecodeVoicebankText(ss.str());
}
std::string GenerateAutomaticOto(const std::string& folder) {
    std::ostringstream out; out << "; Droplet automatic timing hints. Replace these with a real UTAU oto.ini when available.\n[Auto]\n";
    fs::path root=fs::u8path(folder);
    std::error_code ec;
    for(fs::recursive_directory_iterator it(root, fs::directory_options::skip_permission_denied, ec), last;
        it!=last; it.increment(ec)) {
        if(ec) { ec.clear(); continue; }
        if(!it->is_regular_file()) continue;
        std::string ext=it->path().extension().u8string();
        std::transform(ext.begin(),ext.end(),ext.begin(),[](unsigned char c){return (char)std::tolower(c);});
        if(ext!=".wav") continue;
        auto audio=LoadWAV(it->path()); auto a=AnalyzeSample(audio);
        double msStart=audio.empty()?0.0:1000.0*a.activeStart/44100.0;
        double msEnd=audio.empty()?0.0:1000.0*(audio.size()-1-a.activeEnd)/44100.0;
        double consonant=audio.empty()?0.0:1000.0*a.likelyVowelStart/44100.0;
        std::string wav=it->path().lexically_relative(root).u8string();
        std::string alias=it->path().stem().u8string();
        out << wav << "=" << alias << "," << msStart << "," << consonant << "," << -msEnd << ",0,0\n";
    }
    return out.str();
}
void LoadOtoForSinger(const std::string& folder) {
    otoEntries.clear();
    fs::path root=fs::u8path(folder);
    bool foundAny=false;
    std::error_code ec;
    // Load oto.ini files at the root AND inside subfolders. This covers banks
    // whose recordings are separated into CV/VCV/voice folders.
    for(fs::recursive_directory_iterator it(root, fs::directory_options::skip_permission_denied, ec), last;
        it!=last; it.increment(ec)) {
        if(ec) { ec.clear(); continue; }
        if(!it->is_regular_file() || it->path().filename()!=fs::u8path("oto.ini")) continue;
        fs::path rel=it->path().parent_path().lexically_relative(root);
        std::string relUtf8=rel.empty()?std::string():rel.u8string();
        ParseOtoText(ReadWholeTextFile(it->path()), relUtf8);
        foundAny=true;
    }
    otoWasProvided=foundAny;
    if(!foundAny) {
        std::string content=GenerateAutomaticOto(folder);
        ParseOtoText(content);
        std::ofstream f(root/"oto.ini",std::ios::binary); if(f) f<<content;
    }
}

void RefreshSingerList() {
    SendMessageA(hComboSinger, CB_RESETCONTENT, 0, 0);
    if (fs::exists("singers")) {
        for (const auto& entry : fs::directory_iterator("singers")) {
            if (entry.is_directory()) {
                std::string folderName = entry.path().filename().string();
                SendMessageA(hComboSinger, CB_ADDSTRING, 0, (LPARAM)folderName.c_str());
            }
        }
    }
}

void SaveActiveTrackSingerState();

void LoadVoicebank(const std::string& path) {
    currentSingerPath = path; phonemeAudio.clear(); availablePhonemes.clear(); phonemeBasePitch.clear(); sampleAnalysis.clear();
    RefreshSingerList();

    std::string iniPath = path + "\\info.ini";
    char nameBuf[256]; GetPrivateProfileStringA("Voicebank", "Name", "", nameBuf, 256, iniPath.c_str());

    std::string folderName = fs::path(path).filename().string();
    currentSingerName = strlen(nameBuf) > 0 ? std::string(nameBuf) : folderName;

    int idx = (int)SendMessageA(hComboSinger, CB_FINDSTRINGEXACT, -1, (LPARAM)folderName.c_str());
    if (idx != CB_ERR) SendMessageA(hComboSinger, CB_SETCURSEL, idx, 0);

    std::error_code walkEc;
    for (fs::recursive_directory_iterator it(fs::u8path(path), fs::directory_options::skip_permission_denied, walkEc), last;
         it != last; it.increment(walkEc)) {
        if (walkEc) { walkEc.clear(); continue; }
        if (!it->is_regular_file()) continue;
        std::string ext=it->path().extension().u8string();
        std::transform(ext.begin(),ext.end(),ext.begin(),[](unsigned char c){return (char)std::tolower(c);});
        if (ext != ".wav") continue;
        fs::path relative=it->path().lexically_relative(fs::u8path(path));
        std::string relKey=relative.replace_extension().u8string();
        std::string ph=it->path().stem().u8string();
        auto audio=LoadWAV(it->path());
        if(audio.empty()) continue;
        phonemeAudio[relKey]=audio;
        sampleAnalysis[relKey]=AnalyzeSample(audio);
        phonemeBasePitch[relKey]=DEFAULT_BASE_PITCH;
        // Keep the simple stem alias for ordinary flat banks. Do not overwrite
        // an earlier stem if two subfolders contain the same filename.
        if(!phonemeAudio.count(ph)) {
            phonemeAudio[ph]=audio;
            sampleAnalysis[ph]=sampleAnalysis[relKey];
            std::string ini = path + "\\info.ini";
            std::string key = "Pitch_" + ph;
            phonemeBasePitch[ph] = GetPrivateProfileIntA("Voicebank", key.c_str(), DEFAULT_BASE_PITCH, ini.c_str());
            availablePhonemes.push_back(ph);
        }
    }
    LoadOtoForSinger(path);
    // oto.ini aliases can differ from WAV filenames. Map each alias to its WAV sample.
    for(const auto& kv : otoEntries) {
        const OtoEntry& oe=kv.second;
        fs::path wavPath=fs::path(path)/fs::u8path(oe.wav);
        if(wavPath.extension()!=".wav") wavPath += ".wav";
        std::string relKey=wavPath.lexically_normal().replace_extension().u8string();
        std::string stem=wavPath.stem().u8string();
        auto sample=phonemeAudio.find(relKey);
        if(sample==phonemeAudio.end()) sample=phonemeAudio.find(stem);
        if(sample!=phonemeAudio.end()) {
            phonemeAudio[oe.alias]=sample->second;
            auto analysisIt=sampleAnalysis.find(sample->first);
            if(analysisIt!=sampleAnalysis.end()) sampleAnalysis[oe.alias]=analysisIt->second;
            phonemeBasePitch[oe.alias]=phonemeBasePitch.count(sample->first)?phonemeBasePitch[sample->first]:DEFAULT_BASE_PITCH;
            if(std::find(availablePhonemes.begin(),availablePhonemes.end(),oe.alias)==availablePhonemes.end()) availablePhonemes.push_back(oe.alias);
        }
    }
    // Load the optional 64x64 voicebank icon (24-bit BMP).
    std::fill(std::begin(bitmapPixels),std::end(bitmapPixels),RGB(35,45,60));
    fs::path bmp=fs::path(path)/"voicebank.bmp";
    std::ifstream bf(bmp,std::ios::binary);
    if(bf) {
        BITMAPFILEHEADER fh{}; BITMAPINFOHEADER ih{}; bf.read((char*)&fh,sizeof(fh)); bf.read((char*)&ih,sizeof(ih));
        if(fh.bfType==0x4D42 && ih.biWidth==64 && std::abs(ih.biHeight)==64 && ih.biBitCount==24) {
            bf.seekg(fh.bfOffBits); int pad=(4-(64*3)%4)%4;
            for(int y=63;y>=0;--y) for(int x=0;x<64;++x) { unsigned char bgr[3]; bf.read((char*)bgr,3); bitmapPixels[y*64+x]=RGB(bgr[2],bgr[1],bgr[0]); }
            if(pad) for(int y=0;y<64;++y) bf.seekg(pad,std::ios::cur);
        }
    }
    SaveActiveTrackSingerState();
}

// Resolve UTAU/OpenUtau blank (cutoff) semantics. Positive blank is measured
// backwards from the WAV end; negative blank is measured forward from offset.
size_t GetOtoEndSample(const OtoEntry& oto, size_t totalSamples, size_t startSample) {
    if (totalSamples == 0) return 0;
    double end = static_cast<double>(totalSamples);
    if (oto.cutoff > 0.0) end -= oto.cutoff * 44.1;
    else if (oto.cutoff < 0.0) end = static_cast<double>(startSample) + (-oto.cutoff) * 44.1;
    size_t result = static_cast<size_t>(std::max(0.0, std::min(static_cast<double>(totalSamples), end)));
    return std::max(startSample, result);
}

// Resample an oto entry while keeping its fixed/consonant region at its
// original duration. Only the unfixed vowel/tail is expanded or compressed.
std::vector<float> RenderOtoSample(const std::vector<float>& source, const OtoEntry& oto,
                                   float semitones, int targetLength, int& fixedLengthOut) {
    fixedLengthOut = 0;
    if (source.size() < 2 || targetLength <= 0) return {};
    const size_t begin = std::min(source.size()-1, static_cast<size_t>(std::max(0.0, oto.offset * 44.1)));
    const size_t end = GetOtoEndSample(oto, source.size(), begin);
    if (end <= begin + 1) return {};
    std::vector<float> region(source.begin()+begin, source.begin()+end);
    const size_t fixedSource = std::min(region.size(), static_cast<size_t>(std::max(0.0, oto.consonant * 44.1)));
    if (fixedSource < 2 || targetLength <= 2) return PitchShift(region, semitones, targetLength);

    const int fixedTarget = std::min<int>(targetLength-1, static_cast<int>(fixedSource));
    const int tailTarget = std::max(1, targetLength-fixedTarget);
    std::vector<float> fixed(region.begin(), region.begin()+fixedSource);
    std::vector<float> tail(region.begin()+fixedSource, region.end());
    auto fixedOut = PitchShift(fixed, semitones, fixedTarget);
    auto tailOut = tail.size()>1 ? PitchShift(tail, semitones, tailTarget) : std::vector<float>(tailTarget, tail.empty()?0.0f:tail.front());
    fixedLengthOut = fixedTarget;
    fixedOut.insert(fixedOut.end(), tailOut.begin(), tailOut.end());
    if ((int)fixedOut.size() > targetLength) fixedOut.resize(targetLength);
    return fixedOut;
}

void SaveActiveTrackSingerState() {
    if (projectTracks.empty()) return;
    Track& t = ActiveTrack();
    t.singerPath = currentSingerPath;
    t.singerName = currentSingerName;
    t.audio = phonemeAudio;
    t.oto = otoEntries;
    t.basePitches = phonemeBasePitch;
    t.analysis = sampleAnalysis;
}

void RestoreActiveTrackSingerState() {
    Track& t = ActiveTrack();
    currentSingerPath = t.singerPath;
    currentSingerName = t.singerName;
    phonemeAudio = t.audio;
    otoEntries = t.oto;
    phonemeBasePitch = t.basePitches;
    sampleAnalysis = t.analysis;
    availablePhonemes.clear();
    for (const auto& item : phonemeAudio) availablePhonemes.push_back(item.first);
    if (hComboSinger) {
        int idx = (int)SendMessageA(hComboSinger, CB_FINDSTRINGEXACT, -1,
            (LPARAM)fs::path(currentSingerPath).filename().string().c_str());
        if (idx != CB_ERR) SendMessageA(hComboSinger, CB_SETCURSEL, idx, 0);
        else SendMessageA(hComboSinger, CB_SETCURSEL, (WPARAM)-1, 0);
    }
}

void RefreshTrackList() {
    if (!hComboTrack) return;
    SendMessageA(hComboTrack, CB_RESETCONTENT, 0, 0);
    for (const auto& t : projectTracks)
        SendMessageA(hComboTrack, CB_ADDSTRING, 0, (LPARAM)t.name.c_str());
    if (!projectTracks.empty()) SendMessageA(hComboTrack, CB_SETCURSEL, activeTrackIndex, 0);
}

void SynthesizeAndPlay(HWND hwnd) {
    bool anyNotes = false, anySinger = false;
    int maxTime = 0, minTime = 999999;
    for (const auto& track : projectTracks) {
        if (!track.notes.empty()) anyNotes = true;
        if (!track.audio.empty()) anySinger = true;
        for (const auto& note : track.notes) {
            maxTime = std::max(maxTime, note.time + note.length);
            minTime = std::min(minTime, note.time);
        }
    }
    if (!anyNotes || !anySinger) {
        MessageBoxA(hwnd, "Add notes and assign a voicebank to at least one track.", "Droplet", MB_OK | MB_ICONINFORMATION);
        return;
    }
    PlaySoundA(NULL, NULL, 0);
    std::vector<float> masterBuffer((size_t)std::max(44100, maxTime * 441 + 44100), 0.0f);

    // Render each track with its own voicebank data into the same master buffer.
    for (const auto& track : projectTracks) {
        if (track.notes.empty() || track.audio.empty()) continue;
        const auto& trackAudio = track.audio;
        const auto& trackOto = track.oto;
        const auto& trackPitches = track.basePitches;
        const auto& trackAnalysis = track.analysis;
        for (const auto& note : track.notes) {
            auto tokens = TokenizeLyric(note.lyric);
            if (tokens.empty() || note.length <= 0) continue;
            int noteSamples = note.length * 441;
            std::vector<float> weights(tokens.size(), 1.0f);
            float weightSum = 0.0f;
            for (size_t t = 0; t < tokens.size(); ++t) {
                auto it = trackAudio.find(tokens[t]);
                if (it != trackAudio.end() && !it->second.empty()) {
                    auto ai = trackAnalysis.find(tokens[t]);
                    if (ai != trackAnalysis.end()) {
                        float voicedRatio = (float)(it->second.size() - std::min(ai->second.likelyVowelStart, it->second.size())) / (float)it->second.size();
                        weights[t] = 0.75f + std::min(0.7f, voicedRatio);
                    }
                }
                weightSum += weights[t];
            }
            int cursor = note.time * 441;
            int assigned = 0;
            for (size_t t = 0; t < tokens.size(); ++t) {
                int slot = (t + 1 == tokens.size()) ? noteSamples - assigned : (int)std::round(noteSamples * weights[t] / weightSum);
                slot = std::max(1, std::min(slot, noteSamples - assigned));
                assigned += slot;
                auto found = trackAudio.find(tokens[t]);
                if (found == trackAudio.end() || found->second.size() < 2) { cursor += slot; continue; }
                const auto& sample = found->second;
                auto oi = trackOto.find(tokens[t]);
                const bool hasOto = oi != trackOto.end() && !oi->second.wav.empty();
                OtoEntry defaultOto; const OtoEntry& o = hasOto ? oi->second : defaultOto;
                int rootPitch = trackPitches.count(tokens[t]) ? trackPitches.at(tokens[t]) : DEFAULT_BASE_PITCH;
                float semitoneOffset = (float)(note.pitch - rootPitch) + (note.pitchBend - 1.0f) * 12.0f;
                int fixedLength = 0;
                auto processed = hasOto ? RenderOtoSample(sample, o, semitoneOffset, slot, fixedLength)
                                        : PitchShift(sample, semitoneOffset, slot);
                if (processed.empty()) { cursor += slot; continue; }
                const int preutter = hasOto ? std::max(0, (int)std::lround(o.preutterance * 44.1)) : 0;
                const int overlap = hasOto ? std::max(0, (int)std::lround(o.overlap * 44.1)) : 0;
                const int sampleStart = std::max(0, cursor - preutter);
                const int crossfade = hasOto ? std::max(0, preutter - overlap) : 0;
                const int fadeIn = std::min((int)processed.size(), std::max(176, crossfade));
                const int fadeOut = std::min((int)processed.size()/2, 352);
                for (int i = 0; i < (int)processed.size() && sampleStart + i < (int)masterBuffer.size(); ++i) {
                    float env = 1.0f;
                    if (i < fadeIn) env = 0.5f - 0.5f * std::cos(3.14159265f * (float)i / std::max(1,fadeIn));
                    if (i >= (int)processed.size() - fadeOut && fadeOut > 0) {
                        float out = 0.5f - 0.5f * std::cos(3.14159265f * (float)((int)processed.size()-1-i) / fadeOut);
                        env = std::min(env, out);
                    }
                    if (fixedLength > 0 && i < fixedLength) env = std::max(env, 0.88f);
                    masterBuffer[(size_t)sampleStart + (size_t)i] += processed[i] * env * 0.82f;
                }
                cursor += slot;
            }
        }
    }
    for (float& v : masterBuffer) v = std::tanh(v * 1.15f) / std::tanh(1.15f);
    WriteWAV("droplet_render.wav", masterBuffer);
    PlaySoundA("droplet_render.wav", NULL, SND_FILENAME | SND_ASYNC | SND_NODEFAULT);
    playheadStartX = minTime - 60;
    isPlaying = true; playStartTime = GetTickCount();
    totalPlayTimeMs = (maxTime - minTime + 60) * 10;
    SetTimer(hwnd, 1, 16, NULL);
}


// ---------------- Project import ----------------
// Droplet's timeline uses pixels as its internal time unit: one beat is 50 px.
// UTAU/VSQ tick-based formats conventionally use 480 ticks per quarter note.
static int ImportTicksToTimeline(long long ticks) {
    long long v = (ticks * 50 + 240) / 480;
    return (int)std::max<long long>(0, std::min<long long>(v, INT_MAX / 4));
}
static std::string TrimImportText(std::string v) {
    size_t a=v.find_first_not_of(" \t\r\n\"'");
    if(a==std::string::npos) return {};
    size_t b=v.find_last_not_of(" \t\r\n\"'");
    return v.substr(a,b-a+1);
}
static bool ParseLongImport(const std::string& s, long long& out) {
    try { size_t n=0; out=std::stoll(TrimImportText(s),&n); return n>0; } catch(...) { return false; }
}
static std::string ValueAfterEquals(const std::string& line) {
    size_t p=line.find('='); return p==std::string::npos?std::string():TrimImportText(line.substr(p+1));
}
static bool ImportUSTText(const std::string& text, std::vector<Note>& out) {
    std::istringstream in(text); std::string line, section;
    long long cursor=0, length=120; int pitch=60; std::string lyric="あ"; bool got=false;
    auto flush=[&]() { if(!got || section=="[#SETTING]" || section=="[#VERSION]") return;
        if(section.rfind("[#",0)==0 && section!="[#TRACKEND]") {
            Note n{}; n.time=ImportTicksToTimeline(cursor); n.length=std::max(10,ImportTicksToTimeline(length));
            n.pitch=std::max(0,std::min(127,pitch)); n.lyric=lyric.empty()?"a":lyric; n.pitchBend=1.0f; out.push_back(n);
            cursor+=length;
        }
    };
    while(std::getline(in,line)) {
        std::string t=TrimImportText(line);
        if(t.size()>2 && t.front()=='[' && t.back()==']') {
            flush(); section=t; length=120; pitch=60; lyric="a"; got=false; continue;
        }
        if(section.empty()) continue;
        if(t.rfind("Length=",0)==0) { long long x; if(ParseLongImport(ValueAfterEquals(t),x)) length=std::max(1LL,x); got=true; }
        else if(t.rfind("NoteNum=",0)==0) { long long x; if(ParseLongImport(ValueAfterEquals(t),x)) pitch=(int)x; got=true; }
        else if(t.rfind("Lyric=",0)==0) { lyric=ValueAfterEquals(t); got=true; }
        else if(t.rfind("[",0)==0 && section=="[#TRACKEND]") break;
    }
    flush();
    return !out.empty();
}
static std::string XmlTagValue(const std::string& block,const std::string& tag) {
    std::string a="<"+tag+">", b="</"+tag+">"; size_t p=block.find(a);
    if(p==std::string::npos) return {}; p+=a.size(); size_t q=block.find(b,p);
    return q==std::string::npos?std::string():TrimImportText(block.substr(p,q-p));
}
static bool ImportUSTXText(const std::string& text,std::vector<Note>& out) {
    // OpenUtau's .ustx is YAML. Read the common note fields while ignoring
    // unrelated track/voicebank metadata. A note begins with "- position:".
    std::istringstream in(text); std::string line; bool inNotes=false, have=false;
    long long position=0,duration=120; int tone=60; std::string lyric="a";
    auto flush=[&]() { if(!have) return; Note n{}; n.time=ImportTicksToTimeline(position); n.length=std::max(10,ImportTicksToTimeline(duration)); n.pitch=std::max(0,std::min(127,tone)); n.lyric=lyric.empty()?"a":lyric; n.pitchBend=1.0f; out.push_back(n); have=false; };
    while(std::getline(in,line)) {
        std::string t=TrimImportText(line);
        if(t=="notes:" || t=="notes: []") { flush(); inNotes=true; continue; }
        if(!inNotes) continue;
        if(t.find(":")!=std::string::npos && t.rfind("- position:",0)==0) {
            flush(); long long v=0; if(ParseLongImport(t.substr(t.find(':')+1),v)) position=v; duration=120; tone=60; lyric="a"; have=true; continue;
        }
        if(!have) continue;
        size_t c=t.find(':'); if(c==std::string::npos) continue;
        std::string key=TrimImportText(t.substr(0,c)), value=TrimImportText(t.substr(c+1)); long long v=0;
        if(key=="position" && ParseLongImport(value,v)) position=v;
        else if(key=="duration" && ParseLongImport(value,v)) duration=v;
        else if((key=="tone" || key=="key") && ParseLongImport(value,v)) tone=(int)v;
        else if(key=="lyric") lyric=value;
        // A new top-level YAML section ends the note list.
        if(!line.empty() && line[0]!=' ' && line[0]!='-' && key!="notes") { flush(); inNotes=false; }
    }
    flush(); return !out.empty();
}
static std::string JsonStringAt(const std::string& s,size_t p) {
    size_t q=s.find('"',p); if(q==std::string::npos) return {}; std::string out;
    for(++q;q<s.size();++q) { char c=s[q]; if(c=='"') break; if(c=='\\' && q+1<s.size()) { char e=s[++q]; if(e=='n') out+=' '; else if(e=='t') out+=' '; else out+=e; } else out+=c; }
    return out;
}
static bool JsonNumberAfter(const std::string& s,size_t p,long long& v) {
    while(p<s.size() && (s[p]==' '||s[p]=='\t'||s[p]==':'||s[p]=='"')) ++p;
    size_t e=p; if(e<s.size()&&(s[e]=='-'||s[e]=='+')) ++e; while(e<s.size()&&std::isdigit((unsigned char)s[e])) ++e;
    return e>p && ParseLongImport(s.substr(p,e-p),v);
}
static bool ImportSVPJson(const std::string& text,std::vector<Note>& out) {
    size_t p=0;
    while((p=text.find("\"onset\"",p))!=std::string::npos) {
        long long onset=0,duration=0,pitch=60; size_t d=text.find("\"duration\"",p), k=text.find("\"key\"",p);
        size_t alt=text.find("\"pitch\"",p); if(alt!=std::string::npos && (k==std::string::npos||alt<k)) k=alt;
        size_t boundary=text.find("}",p); if(boundary==std::string::npos) break;
        if(d<boundary && k<boundary && JsonNumberAfter(text,text.find(':',p)+1,onset) && JsonNumberAfter(text,text.find(':',d)+1,duration) && JsonNumberAfter(text,text.find(':',k)+1,pitch) && duration>0) {
            size_t l=text.find("\"lyrics\"",p); if(l==std::string::npos||l>boundary) l=text.find("\"lyric\"",p);
            std::string lyric="a"; if(l!=std::string::npos&&l<boundary) { size_t colon=text.find(':',l); lyric=JsonStringAt(text,colon+1); if(lyric.empty()) lyric="a"; }
            Note n{}; n.time=ImportTicksToTimeline(onset); n.length=std::max(10,ImportTicksToTimeline(duration)); n.pitch=(int)std::max(0LL,std::min(127LL,pitch)); n.lyric=lyric; n.pitchBend=1.0f; out.push_back(n);
        }
        p+=7;
    }
    return !out.empty();
}
static bool ImportVSQXText(const std::string& text,std::vector<Note>& out) {
    size_t pos=0;
    while((pos=text.find("<note>",pos))!=std::string::npos) {
        size_t end=text.find("</note>",pos); if(end==std::string::npos) break;
        std::string block=text.substr(pos,end-pos);
        long long start=0,dur=0,pitch=60;
        bool a=ParseLongImport(XmlTagValue(block,"posTick"),start);
        bool b=ParseLongImport(XmlTagValue(block,"durTick"),dur);
        bool c=ParseLongImport(XmlTagValue(block,"noteNum"),pitch);
        std::string lyric=XmlTagValue(block,"lyric");
        if(a&&b&&c&&dur>0) { Note n{}; n.time=ImportTicksToTimeline(start); n.length=std::max(10,ImportTicksToTimeline(dur)); n.pitch=(int)std::max(0LL,std::min(127LL,pitch)); n.lyric=lyric.empty()?"a":lyric; n.pitchBend=1.0f; out.push_back(n); }
        pos=end+7;
    }
    return !out.empty();
}
static bool ReadVarLen(const std::vector<unsigned char>& d,size_t& p,unsigned long& value) {
    value=0; for(int i=0;i<4 && p<d.size();++i) { unsigned char c=d[p++]; value=(value<<7)|(c&0x7f); if(!(c&0x80)) return true; } return false;
}
static bool ImportMidiBytes(const std::vector<unsigned char>& d,std::vector<Note>& out) {
    if(d.size()<14 || std::string((const char*)d.data(),4)!="MThd") return false;
    auto be16=[&](size_t p)->unsigned { return (d[p]<<8)|d[p+1]; };
    auto be32=[&](size_t p)->unsigned long { return ((unsigned long)d[p]<<24)|((unsigned long)d[p+1]<<16)|((unsigned long)d[p+2]<<8)|d[p+3]; };
    unsigned tracks=be16(10), division=be16(12); if(!division || (division&0x8000)) return false;
    size_t p=14; struct On { unsigned long tick; int vel; };
    std::map<int,std::vector<On>> active; std::vector<std::pair<unsigned long,Note>> notes;
    for(unsigned tr=0;tr<tracks && p+8<=d.size();++tr) {
        if(std::string((const char*)&d[p],4)!="MTrk") return false;
        unsigned long sz=be32(p+4); p+=8; size_t end=std::min(d.size(),p+(size_t)sz); unsigned long tick=0; unsigned char running=0;
        while(p<end) {
            unsigned long delta=0; if(!ReadVarLen(d,p,delta)) break; tick+=delta;
            if(p>=end) break; unsigned char st=d[p]; if(st&0x80) { ++p; if(st<0xf0) running=st; } else st=running;
            if(st==0xff) { if(p>=end) break; unsigned char type=d[p++]; unsigned long n=0; if(!ReadVarLen(d,p,n)||p+n>end) break; p+=(size_t)n; (void)type; continue; }
            if(st==0xf0 || st==0xf7) { unsigned long n=0; if(!ReadVarLen(d,p,n)||p+n>end) break; p+=(size_t)n; continue; }
            unsigned char hi=st&0xf0; if(hi==0xc0 || hi==0xd0) { if(p<end) ++p; continue; }
            if(p+1>=end) break; int key=d[p++], vel=d[p++]; int id=(st&0x0f)*128+key;
            if(hi==0x90 && vel>0) active[id].push_back({tick,vel});
            else if(hi==0x80 || (hi==0x90 && vel==0)) {
                auto it=active.find(id); if(it!=active.end()&&!it->second.empty()) { On on=it->second.front(); it->second.erase(it->second.begin()); if(tick>on.tick) { Note n{}; n.time=(int)((on.tick*50)/division); n.length=std::max(10,(int)(((tick-on.tick)*50)/division)); n.pitch=key; n.lyric="a"; n.pitchBend=1.0f; notes.push_back({on.tick,n}); } }
            }
        }
        p=end;
    }
    std::sort(notes.begin(),notes.end(),[](const auto&a,const auto&b){return a.first<b.first;});
    for(auto& x:notes) out.push_back(std::move(x.second));
    return !out.empty();
}
static bool ImportProjectFile(HWND hwnd,const std::string& path) {
    std::string ext=fs::path(path).extension().string(); std::transform(ext.begin(),ext.end(),ext.begin(),[](unsigned char c){return (char)std::tolower(c);});
    std::vector<Note> imported; bool ok=false; std::string error;
    if(ext==".ust" || ext==".ustx" || ext==".vsqx") {
        std::ifstream f(fs::u8path(path),std::ios::binary); if(!f) { MessageBoxA(hwnd,"Could not read the selected project.","Droplet Import",MB_OK|MB_ICONERROR); return false; }
        std::string data((std::istreambuf_iterator<char>(f)),{}); data=DecodeVoicebankText(data);
        if(ext==".ust") ok=ImportUSTText(data,imported);
        else if(ext==".vsqx") ok=ImportVSQXText(data,imported);
        else ok=ImportUSTXText(data,imported);
    } else if(ext==".mid" || ext==".midi" || ext==".vsq") {
        std::ifstream f(fs::u8path(path),std::ios::binary); std::vector<unsigned char> data((std::istreambuf_iterator<char>(f)),{}); ok=ImportMidiBytes(data,imported);
        if(ok) for(auto& n:imported) n.lyric="a"; // MIDI carries note events, not reliable singer lyrics.
    } else if(ext==".svp") {
        std::ifstream f(fs::u8path(path),std::ios::binary); std::string data((std::istreambuf_iterator<char>(f)),{}); ok=ImportSVPJson(data,imported);
        if(!ok) error="Could not find supported note events in this SVP file. Complex Synthesizer V automation may not be retained.";
    } else if(ext==".vpr") error="VPR is a compressed Vocaloid project container. Its decompression and native parser are not included yet.";
    else error="This file extension is not supported.";
    if(!ok) { if(error.empty()) error="The file was not recognized or contained no supported note events."; MessageBoxA(hwnd,error.c_str(),"Droplet Import",MB_OK|MB_ICONWARNING); return false; }
    SaveActiveTrackSingerState();
    Track& t=ActiveTrack(); t.notes=std::move(imported); selectedNote=t.notes.empty()?-1:0;
    UpdateTimelineScroll(hwnd); InvalidateRect(hwnd,NULL,TRUE);
    char msg[256]; sprintf_s(msg,"Imported %zu notes into %s.",(size_t)t.notes.size(),t.name.c_str()); MessageBoxA(hwnd,msg,"Droplet Import",MB_OK|MB_ICONINFORMATION);
    return true;
}

void DrawNote(HDC hdc, int idx) {
    const auto& note = ActiveTrack().notes[idx];
    int drawX = PR_X + note.time - timelineScrollX;
    int drawY = PR_Y + (pitchViewTop - note.pitch) * PITCH_ROW_H;
    HBRUSH noteBrush = CreateSolidBrush(idx == selectedNote ? RGB(40, 190, 190) : RGB(45, 105, 145));
    HPEN notePen = CreatePen(PS_SOLID, 1, RGB(0, 0, 0));
    SelectObject(hdc, noteBrush); SelectObject(hdc, notePen);
    Rectangle(hdc, drawX, drawY, drawX + note.length, drawY + PITCH_ROW_H);
    std::wstring displayLyric = UTF8ToWide(note.lyric);
    TextOutW(hdc, drawX + 4, drawY - 1, displayLyric.c_str(), static_cast<int>(displayLyric.length()));
    if (note.pitchBend != 1.0f) {
        MoveToEx(hdc, drawX, drawY + PITCH_ROW_H / 2, NULL);
        LineTo(hdc, drawX + note.length, drawY + PITCH_ROW_H / 2 + (int)((note.pitchBend - 1.0f) * 20));
    }
    DeleteObject(noteBrush); DeleteObject(notePen);
}

// --- Setup Window Procedure ---
LRESULT CALLBACK SetupWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
        case WM_CREATE:
            CreateWindowA("STATIC", "Singer Name:", WS_CHILD | WS_VISIBLE, 10, 10, 100, 20, hwnd, NULL, NULL, NULL);
            hSetupName = CreateWindowExA(WS_EX_CLIENTEDGE, "EDIT", "MySinger", WS_CHILD | WS_VISIBLE | ES_AUTOHSCROLL, 10, 30, 250, 25, hwnd, NULL, NULL, NULL);
            CreateWindowA("STATIC", "Phonemes to record:", WS_CHILD | WS_VISIBLE, 10, 60, 250, 20, hwnd, NULL, NULL, NULL);
            hSetupPhonemes = CreateWindowExA(WS_EX_CLIENTEDGE, "EDIT", "a,e,i,o,u,p,n,h,l", WS_CHILD | WS_VISIBLE | ES_AUTOHSCROLL, 10, 80, 250, 25, hwnd, NULL, NULL, NULL);
            CreateWindowA("BUTTON", "Start Studio", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 10, 120, 250, 30, hwnd, (HMENU)601, NULL, NULL);
            break;
        case WM_COMMAND:
            if (LOWORD(wParam) == 601) {
                char nameBuf[256], phBuf[1024];
                GetWindowTextA(hSetupName, nameBuf, 256);
                GetWindowTextA(hSetupPhonemes, phBuf, 1024);
                newSingerName = nameBuf;
                recordedBasePitches.clear();
                customPhonemes.clear();
                std::string phStr = phBuf;
                size_t pos = 0;
                while ((pos = phStr.find(",")) != std::string::npos) {
                    std::string token = phStr.substr(0, pos);
                    token.erase(0, token.find_first_not_of(" \t"));
                    token.erase(token.find_last_not_of(" \t") + 1);
                    if (!token.empty()) customPhonemes.push_back(token);
                    phStr.erase(0, pos + 1);
                }
                phStr.erase(0, phStr.find_first_not_of(" \t"));
                phStr.erase(phStr.find_last_not_of(" \t") + 1);
                if (!phStr.empty()) customPhonemes.push_back(phStr);

                if (customPhonemes.empty()) { MessageBoxA(hwnd, "Specify at least one phoneme!", "Error", MB_OK); return 0; }

                fs::create_directories("singers/" + newSingerName);
                currentRecIdx = 0;

                SetWindowTextA(hRecLblName, ("Singer: " + newSingerName).c_str());
                SetWindowTextUTF8(hRecLblPhoneme, "Target: " + customPhonemes[currentRecIdx]);
                ShowWindow(hwnd, SW_HIDE);
                ShowWindow(hRecWindow, SW_SHOW);
            }
            break;
        default: return DefWindowProc(hwnd, msg, wParam, lParam);
    }
    return 0;
}

LRESULT CALLBACK WaveformWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    if (msg == WM_PAINT) {
        PAINTSTRUCT ps; HDC hdc = BeginPaint(hwnd, &ps);
        RECT rect; GetClientRect(hwnd, &rect);
        HBRUSH bg = CreateSolidBrush(RGB(14, 20, 31)); FillRect(hdc, &rect, bg); DeleteObject(bg);
        if (!currentRecBuffer.empty()) {
            HPEN wavePen = CreatePen(PS_SOLID, 1, RGB(40, 210, 190));
            HGDIOBJ oldPen = SelectObject(hdc, wavePen);
            int width = std::max(1, static_cast<int>(rect.right));
            size_t step = std::max<size_t>(1, currentRecBuffer.size() / width);
            for (int x = 0; x < width; ++x) {
                size_t from = (size_t)x * step;
                if (from >= currentRecBuffer.size()) break;
                float peak = 0.0f;
                for (size_t j = 0; j < step && from + j < currentRecBuffer.size(); ++j)
                    peak = std::max(peak, std::abs(currentRecBuffer[from + j]));
                int h = (int)(peak * rect.bottom * 0.45f);
                MoveToEx(hdc, x, rect.bottom / 2 - h, NULL);
                LineTo(hdc, x, rect.bottom / 2 + h);
            }
            HPEN cutPen = CreatePen(PS_SOLID, 2, RGB(255, 115, 100));
            SelectObject(hdc, cutPen);
            int startX = (int)((double)cutStartSample * width / currentRecBuffer.size());
            int endX = (int)((double)cutEndSample * width / currentRecBuffer.size());
            MoveToEx(hdc, startX, 0, NULL); LineTo(hdc, startX, rect.bottom);
            MoveToEx(hdc, endX, 0, NULL); LineTo(hdc, endX, rect.bottom);
            SelectObject(hdc, oldPen); DeleteObject(wavePen); DeleteObject(cutPen);
        }
        EndPaint(hwnd, &ps); return 0;
    }
    return DefWindowProc(hwnd, msg, wParam, lParam);
}

// --- Record Window Procedure ---
LRESULT CALLBACK RecWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
        case WM_CREATE:
            hRecLblName = CreateWindowA("STATIC", "Singer: ...", WS_CHILD | WS_VISIBLE, 10, 10, 300, 20, hwnd, NULL, NULL, NULL);
            hRecLblPhoneme = CreateWindowA("STATIC", "Target: ...", WS_CHILD | WS_VISIBLE, 10, 30, 300, 30, hwnd, NULL, NULL, NULL);
            CreateWindowA("STATIC", "Sample base pitch (MIDI):", WS_CHILD | WS_VISIBLE, 10, 52, 150, 20, hwnd, NULL, NULL, NULL);
            hRecPitchEdit = CreateWindowExA(WS_EX_CLIENTEDGE, "EDIT", "60", WS_CHILD | WS_VISIBLE | ES_NUMBER, 165, 49, 55, 24, hwnd, NULL, NULL, NULL);

            hBtnRecStart = CreateWindowA("BUTTON", "Record", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 10, 82, 80, 30, hwnd, (HMENU)501, NULL, NULL);
            hBtnRecLoad = CreateWindowA("BUTTON", "Load WAV", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 100, 82, 80, 30, hwnd, (HMENU)508, NULL, NULL);
            hBtnRecStop = CreateWindowA("BUTTON", "Stop", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 190, 82, 80, 30, hwnd, (HMENU)502, NULL, NULL);

            hRecWaveform = CreateWindowExA(WS_EX_CLIENTEDGE, "DropletWaveform", "", WS_CHILD | WS_VISIBLE, 10, 122, 400, 100, hwnd, (HMENU)504, GetModuleHandle(NULL), NULL);

            CreateWindowA("STATIC", "Start Cut:", WS_CHILD | WS_VISIBLE, 10, 232, 60, 20, hwnd, NULL, NULL, NULL);
            hSliderStart = CreateWindowA("SCROLLBAR", "", WS_CHILD | WS_VISIBLE | SBS_HORZ, 70, 232, 340, 20, hwnd, (HMENU)505, NULL, NULL);

            CreateWindowA("STATIC", "End Cut:", WS_CHILD | WS_VISIBLE, 10, 262, 60, 20, hwnd, NULL, NULL, NULL);
            hSliderEnd = CreateWindowA("SCROLLBAR", "", WS_CHILD | WS_VISIBLE | SBS_HORZ, 70, 262, 340, 20, hwnd, (HMENU)506, NULL, NULL);

            hBtnRecPreview = CreateWindowA("BUTTON", "Preview Cut", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 10, 302, 100, 30, hwnd, (HMENU)507, NULL, NULL);
            hBtnRecNext = CreateWindowA("BUTTON", "Save & Next", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON, 120, 302, 100, 30, hwnd, (HMENU)503, NULL, NULL);
            hRecStatus = CreateWindowA("STATIC", "Ready", WS_CHILD | WS_VISIBLE, 10, 342, 300, 20, hwnd, NULL, NULL, NULL);
            break;
        case WM_HSCROLL:
            cutStartSample = SendMessage(hSliderStart, SBM_GETPOS, 0, 0);
            cutEndSample = SendMessage(hSliderEnd, SBM_GETPOS, 0, 0);
            if (cutStartSample > cutEndSample) cutStartSample = cutEndSample;
            InvalidateRect(hRecWaveform, NULL, TRUE);
            break;
        case WM_COMMAND:
            if (LOWORD(wParam) == 501) { // Start Record
                if (isRecordingMic) break;
                WAVEFORMATEX wfx = { WAVE_FORMAT_PCM, 1, 44100, 88200, 2, 16, 0 };
                if (waveInOpen(&hWaveIn, WAVE_MAPPER, &wfx, 0, 0, CALLBACK_NULL) == MMSYSERR_NOERROR) {
                    micBuffer.resize(maxRecSamples);
                    waveHeader.lpData = (LPSTR)micBuffer.data();
                    waveHeader.dwBufferLength = micBuffer.size() * sizeof(short);
                    waveInPrepareHeader(hWaveIn, &waveHeader, sizeof(WAVEHDR));
                    waveInAddBuffer(hWaveIn, &waveHeader, sizeof(WAVEHDR));
                    waveInStart(hWaveIn);
                    isRecordingMic = true;
                    SetWindowTextA(hRecStatus, "Recording...");
                } else {
                    MessageBoxA(hwnd, "Could not access microphone!", "Error", MB_OK | MB_ICONERROR);
                }
            }
            else if (LOWORD(wParam) == 502) { // Stop Record
                if (!isRecordingMic) break;
                waveInStop(hWaveIn); waveInReset(hWaveIn);
                waveInUnprepareHeader(hWaveIn, &waveHeader, sizeof(WAVEHDR)); waveInClose(hWaveIn);
                isRecordingMic = false;

                int samples = waveHeader.dwBytesRecorded / sizeof(short);
                currentRecBuffer.resize(samples);
                for (int i = 0; i < samples; i++) currentRecBuffer[i] = micBuffer[i] / 32768.0f;

                SendMessage(hSliderStart, SBM_SETRANGE, (WPARAM)0, (LPARAM)samples);
                SendMessage(hSliderEnd, SBM_SETRANGE, (WPARAM)0, (LPARAM)samples);
                SendMessage(hSliderStart, SBM_SETPOS, (WPARAM)0, (LPARAM)TRUE);
                SendMessage(hSliderEnd, SBM_SETPOS, (WPARAM)samples, (LPARAM)TRUE);
                cutStartSample = 0;
                cutEndSample = samples;

                SetWindowTextA(hRecStatus, "Recorded! Adjust sliders to cut.");
                InvalidateRect(hRecWaveform, NULL, TRUE);
            }
            else if (LOWORD(wParam) == 508) { // Load WAV
                OPENFILENAMEA ofn;
                char szFile[260] = {0};
                ZeroMemory(&ofn, sizeof(ofn));
                ofn.lStructSize = sizeof(ofn);
                ofn.hwndOwner = hwnd;
                ofn.lpstrFile = szFile;
                ofn.nMaxFile = sizeof(szFile);
                ofn.lpstrFilter = "WAV Files (*.wav)\0*.wav\0All Files (*.*)\0*.*\0";
                ofn.nFilterIndex = 1;
                ofn.Flags = OFN_PATHMUSTEXIST | OFN_FILEMUSTEXIST;

                if (GetOpenFileNameA(&ofn) == TRUE) {
                    currentRecBuffer = LoadWAV(ofn.lpstrFile);
                    if (!currentRecBuffer.empty()) {
                        int samples = currentRecBuffer.size();
                        SendMessage(hSliderStart, SBM_SETRANGE, (WPARAM)0, (LPARAM)samples);
                        SendMessage(hSliderEnd, SBM_SETRANGE, (WPARAM)0, (LPARAM)samples);
                        SendMessage(hSliderStart, SBM_SETPOS, (WPARAM)0, (LPARAM)TRUE);
                        SendMessage(hSliderEnd, SBM_SETPOS, (WPARAM)samples, (LPARAM)TRUE);
                        cutStartSample = 0;
                        cutEndSample = samples;
                        SetWindowTextA(hRecStatus, "WAV Loaded! Adjust sliders to cut.");
                        InvalidateRect(hRecWaveform, NULL, TRUE);
                    } else {
                        MessageBoxA(hwnd, "Failed to load WAV.", "Error", MB_OK | MB_ICONERROR);
                    }
                }
            }
            else if (LOWORD(wParam) == 503) { // Save & Next
                if (currentRecBuffer.empty()) break;
                std::vector<float> sliced(currentRecBuffer.begin() + cutStartSample, currentRecBuffer.begin() + cutEndSample);
                int fadeSamples = 441;
                for (int i = 0; i < fadeSamples && i < sliced.size(); i++) {
                    sliced[i] *= (float)i / fadeSamples;
                    sliced[sliced.size() - 1 - i] *= (float)i / fadeSamples;
                }
                WriteWAV("singers/" + newSingerName + "/" + customPhonemes[currentRecIdx] + ".wav", sliced);
                char pitchBuf[32] = "60";
                if (hRecPitchEdit) GetWindowTextA(hRecPitchEdit, pitchBuf, sizeof(pitchBuf));
                int basePitch = std::max(0, std::min(127, atoi(pitchBuf)));
                recordedBasePitches[customPhonemes[currentRecIdx]] = basePitch;

                currentRecIdx++;
                if (currentRecIdx >= customPhonemes.size()) {
                    std::ofstream ini("singers/" + newSingerName + "/info.ini");
                    ini << "[Voicebank]\nName=" << newSingerName << "\nPhonemes=";
                    for (size_t i = 0; i < customPhonemes.size(); i++) ini << customPhonemes[i] << (i < customPhonemes.size() - 1 ? "," : "");
                    ini << "\n";
                    for (const auto& item : recordedBasePitches) ini << "Pitch_" << item.first << "=" << item.second << "\n";
                    ini.close();
                    DestroyWindow(hwnd);
                    LoadVoicebank("singers/" + newSingerName);
                    MessageBoxA(hMainWindow, "Singer created successfully!", "Droplet", MB_OK);
                } else {
                    SetWindowTextUTF8(hRecLblPhoneme, "Target: " + customPhonemes[currentRecIdx]);
                    SetWindowTextA(hRecStatus, "Ready");
                    currentRecBuffer.clear();
                    InvalidateRect(hRecWaveform, NULL, TRUE);
                }
            }
            else if (LOWORD(wParam) == 507) { // Preview
                if (currentRecBuffer.empty()) break;
                std::vector<float> sliced(currentRecBuffer.begin() + cutStartSample, currentRecBuffer.begin() + cutEndSample);
                WriteWAV("preview.wav", sliced);
                PlaySoundA("preview.wav", NULL, SND_FILENAME | SND_ASYNC | SND_NODEFAULT);
            }
            break;
        case WM_PAINT: {
            PAINTSTRUCT ps; BeginPaint(hwnd, &ps); EndPaint(hwnd, &ps);
            break;
        }
        case WM_DESTROY:
            if (isRecordingMic) {
                waveInStop(hWaveIn); waveInReset(hWaveIn);
                waveInUnprepareHeader(hWaveIn, &waveHeader, sizeof(WAVEHDR)); waveInClose(hWaveIn);
            }
            break;
        default: return DefWindowProc(hwnd, msg, wParam, lParam);
    }
    return 0;
}

void OpenSetupWindow() {
    WNDCLASSA wcSetup = {0};
    wcSetup.lpfnWndProc = SetupWndProc; wcSetup.hInstance = GetModuleHandle(NULL);
    wcSetup.hbrBackground = (HBRUSH)(COLOR_BTNFACE + 1);
    wcSetup.lpszClassName = "SetupClass"; RegisterClassA(&wcSetup);

    WNDCLASSA wcRec = {0};
    wcRec.lpfnWndProc = RecWndProc; wcRec.hInstance = GetModuleHandle(NULL);
    wcRec.hbrBackground = (HBRUSH)(COLOR_BTNFACE + 1);
    wcRec.lpszClassName = "RecClass"; RegisterClassA(&wcRec);
    WNDCLASSA wcWave = {0};
    wcWave.lpfnWndProc = WaveformWndProc; wcWave.hInstance = GetModuleHandle(NULL);
    wcWave.hbrBackground = (HBRUSH)GetStockObject(BLACK_BRUSH);
    wcWave.lpszClassName = "DropletWaveform"; RegisterClassA(&wcWave);

    if (!hSetupWindow) {
        hSetupWindow = CreateWindowA("SetupClass", "Create New Singer", WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU, 300, 300, 280, 200, NULL, NULL, GetModuleHandle(NULL), NULL);
        hRecWindow = CreateWindowA("RecClass", "Recording Studio", WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU, 300, 300, 440, 430, NULL, NULL, GetModuleHandle(NULL), NULL);
    }
    ShowWindow(hSetupWindow, SW_SHOW);
}

int PitchToY(int pitch) { return (pitchViewTop - pitch) * PITCH_ROW_H; }

void UpdateTimelineScroll(HWND hwnd) {
    RECT client{};
    GetClientRect(hwnd, &client);

    PR_W = std::max(240, (int)client.right - PR_X - 42);
    PR_H = std::max(160, (int)client.bottom - PR_Y - 28);

    // Timeline is virtual: no giant bitmap or array is allocated for empty
    // measures. Its scrollable range grows whenever the user approaches the end.
    long long furthestNote = 0;
    for (const auto& track : projectTracks) {
        for (const auto& note : track.notes) {
            long long end = (long long)note.time + (long long)note.length;
            furthestNote = std::max(furthestNote, end);
        }
    }

    const long long viewport = std::max(1, PR_W);
    const long long wanted = std::max(
        furthestNote + viewport * 2,
        (long long)timelineScrollX + viewport * 3
    );
    timelineContentWidth = (int)std::min(
        std::max(viewport, wanted),
        (long long)INT_MAX - 1
    );

    const int maxScroll = std::max(0, timelineContentWidth - PR_W);
    timelineScrollX = std::max(0, std::min(timelineScrollX, maxScroll));

    SCROLLINFO si{};
    si.cbSize = sizeof(si);
    si.fMask = SIF_RANGE | SIF_PAGE | SIF_POS;
    si.nMin = 0;
    si.nMax = timelineContentWidth - 1;
    si.nPage = (UINT)PR_W;
    si.nPos = timelineScrollX;
    SetScrollInfo(hwnd, SB_HORZ, &si, TRUE);

    if (hPitchScroll) {
        SetWindowPos(hPitchScroll, NULL, PR_X + PR_W + 5, PR_Y, 18, PR_H,
                     SWP_NOZORDER | SWP_NOACTIVATE);
    }
}

int YToPitch(int y) { return std::max(0, std::min(127, pitchViewTop - (y / PITCH_ROW_H))); }

// --- Main Window Procedure ---
void SaveVoicebankBitmap();
// 64x64 pixel-art editor. Left mouse paints with current teal color; right mouse erases.
LRESULT CALLBACK BitmapWndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    if(msg==WM_LBUTTONDOWN || msg==WM_MOUSEMOVE && (wp&MK_LBUTTON) || msg==WM_RBUTTONDOWN || msg==WM_MOUSEMOVE && (wp&MK_RBUTTON)) {
        int x=LOWORD(lp)/bitmapScale, y=HIWORD(lp)/bitmapScale;
        if(x>=0&&x<64&&y>=0&&y<64) { bitmapPixels[y*64+x]=(wp&MK_RBUTTON)?RGB(35,45,60):bitmapDrawColor; InvalidateRect(hwnd,NULL,FALSE); }
        return 0;
    }
    if(msg==WM_PAINT) { PAINTSTRUCT ps; HDC dc=BeginPaint(hwnd,&ps); for(int y=0;y<64;++y) for(int x=0;x<64;++x) { HBRUSH b=CreateSolidBrush(bitmapPixels[y*64+x]); RECT r{x*bitmapScale,y*bitmapScale,(x+1)*bitmapScale,(y+1)*bitmapScale}; FillRect(dc,&r,b); DeleteObject(b); } EndPaint(hwnd,&ps); return 0; }
    if(msg==WM_DESTROY) { SaveVoicebankBitmap(); hBitmapWindow=NULL; if(hMainWindow) InvalidateRect(hMainWindow,NULL,TRUE); return 0; }
    return DefWindowProc(hwnd,msg,wp,lp);
}
void SaveVoicebankBitmap() {
    if(currentSingerPath.empty()) return;
    std::ofstream f(fs::path(currentSingerPath)/"voicebank.bmp",std::ios::binary); if(!f) return;
    BITMAPFILEHEADER fh{}; BITMAPINFOHEADER ih{}; int row=64*3, pad=(4-row%4)%4;
    fh.bfType=0x4D42; fh.bfOffBits=sizeof(fh)+sizeof(ih); fh.bfSize=fh.bfOffBits+(row+pad)*64;
    ih.biSize=sizeof(ih); ih.biWidth=64; ih.biHeight=64; ih.biPlanes=1; ih.biBitCount=24; ih.biCompression=BI_RGB; ih.biSizeImage=(row+pad)*64;
    f.write((char*)&fh,sizeof(fh)); f.write((char*)&ih,sizeof(ih));
    for(int y=63;y>=0;--y) { for(int x=0;x<64;++x) { COLORREF c=bitmapPixels[y*64+x]; unsigned char bgr[3]={(unsigned char)GetBValue(c),(unsigned char)GetGValue(c),(unsigned char)GetRValue(c)}; f.write((char*)bgr,3); } for(int i=0;i<pad;++i) f.put(0); }
}
LRESULT CALLBACK SingerSettingsProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch(msg) {
    case WM_CREATE:
        CreateWindowA("STATIC", "Paste a standard UTAU oto.ini below. Leave it empty to regenerate automatic timing hints.",WS_CHILD|WS_VISIBLE,10,8,570,34,hwnd,NULL,NULL,NULL);
        hOtoEdit=CreateWindowExW(WS_EX_CLIENTEDGE,L"EDIT",L"",WS_CHILD|WS_VISIBLE|ES_MULTILINE|ES_AUTOVSCROLL|WS_VSCROLL|ES_WANTRETURN,10,45,570,300,hwnd,(HMENU)701,NULL,NULL);
        SendMessageW(hOtoEdit,EM_SETLIMITTEXT,1024*1024,0);
        if(!currentSingerPath.empty()) { std::string v=ReadWholeTextFile(fs::path(currentSingerPath)/"oto.ini"); SetWindowTextUTF8(hOtoEdit,v); }
        CreateWindowA("BUTTON","Save oto.ini",WS_CHILD|WS_VISIBLE,10,355,110,30,hwnd,(HMENU)702,NULL,NULL);
        CreateWindowA("BUTTON","Draw 64x64 Icon",WS_CHILD|WS_VISIBLE,130,355,130,30,hwnd,(HMENU)703,NULL,NULL);
        CreateWindowA("STATIC","Empty oto.ini = automatic timing. Original text is preserved when pasted.",WS_CHILD|WS_VISIBLE,275,360,300,24,hwnd,NULL,NULL,NULL);
        return 0;
    case WM_COMMAND:
        if(LOWORD(wp)==702) {
            if(currentSingerPath.empty()) { MessageBoxA(hwnd,"Load a voicebank first.","Droplet",MB_OK); return 0; }
            std::string v=GetWindowTextUTF8(hOtoEdit); bool empty=TrimText(v).empty();
            if(empty) { v=GenerateAutomaticOto(currentSingerPath); SetWindowTextUTF8(hOtoEdit,v); }
            std::ofstream f(fs::path(currentSingerPath)/"oto.ini",std::ios::binary); f.write(v.data(),v.size()); f.close();
            otoWasProvided=!empty;
            LoadVoicebank(currentSingerPath); // rebuild alias map using the newly saved oto.ini
            MessageBoxA(hwnd,empty?"Automatic oto.ini generated and saved.":"Pasted oto.ini saved and loaded.","Droplet",MB_OK);
            return 0;
        }
        if(LOWORD(wp)==703) {
            if(!hBitmapWindow) { WNDCLASSA wc{}; wc.lpfnWndProc=BitmapWndProc; wc.hInstance=GetModuleHandle(NULL); wc.lpszClassName="DropletBitmapEditor"; RegisterClassA(&wc);
                hBitmapWindow=CreateWindowA("DropletBitmapEditor","Voicebank Icon - 64x64",WS_OVERLAPPED|WS_CAPTION|WS_SYSMENU,300,200,64*bitmapScale+16,64*bitmapScale+39,hwnd,NULL,GetModuleHandle(NULL),NULL); ShowWindow(hBitmapWindow,SW_SHOW); }
            return 0;
        }
        break;
    case WM_CLOSE: DestroyWindow(hwnd); hSingerSettings=NULL; return 0;
    }
    return DefWindowProc(hwnd,msg,wp,lp);
}
void OpenSingerSettings(HWND parent) {
    if(currentSingerPath.empty()) { MessageBoxA(parent,"Load a voicebank first.","Droplet",MB_OK|MB_ICONINFORMATION); return; }
    if(hSingerSettings) { SetForegroundWindow(hSingerSettings); return; }
    WNDCLASSA wc{}; wc.lpfnWndProc=SingerSettingsProc; wc.hInstance=GetModuleHandle(NULL); wc.lpszClassName="DropletSingerSettings"; RegisterClassA(&wc);
    hSingerSettings=CreateWindowA("DropletSingerSettings","Voicebank Settings",WS_OVERLAPPED|WS_CAPTION|WS_SYSMENU|WS_THICKFRAME,250,180,610,435,parent,NULL,GetModuleHandle(NULL),NULL);
    ShowWindow(hSingerSettings,SW_SHOW);
}

LRESULT CALLBACK WndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    if (msg == WM_ERASEBKGND) return 1; // background is painted in one buffered pass
    switch (msg) {
        case WM_CREATE: {
            // Droplet's dark studio header. Controls remain native Win32 so the
            // project stays dependency-free and easy to build in CLion.
            CreateWindowA("STATIC", "DROPLET  /  VOCAL SYNTH STUDIO", WS_CHILD | WS_VISIBLE,
                          12, 0, 500, 22, hwnd, NULL, NULL, NULL);
            // Row 1: singer and phoneme/block entry.
            CreateWindowA("STATIC", "Singer", WS_CHILD | WS_VISIBLE, 12, 12, 55, 20, hwnd, NULL, NULL, NULL);
            hComboSinger = CreateWindowA("COMBOBOX", "", WS_CHILD | WS_VISIBLE | CBS_DROPDOWNLIST | WS_VSCROLL,
                                         12, 34, 145, 220, hwnd, (HMENU)301, NULL, NULL);

            CreateWindowA("STATIC", "Phonemes (spaces separate sounds; | separates groups)", WS_CHILD | WS_VISIBLE,
                          175, 12, 410, 20, hwnd, NULL, NULL, NULL);
            hEditLyric = CreateWindowExW(WS_EX_CLIENTEDGE, L"EDIT", L"h e l o | ch a i n",
                          WS_CHILD | WS_VISIBLE | ES_MULTILINE | ES_AUTOVSCROLL | WS_VSCROLL | ES_WANTRETURN,
                          175, 30, 390, 46, hwnd, (HMENU)201, NULL, NULL);
            SendMessageW(hEditLyric, EM_SETLIMITTEXT, 32767, 0);
            hBtnAdd = CreateWindowA("BUTTON", "Add Block", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                    580, 34, 105, 27, hwnd, (HMENU)202, NULL, NULL);
            CreateWindowA("BUTTON", "Import", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                          695, 34, 105, 27, hwnd, (HMENU)215, NULL, NULL);
            hBtnApplyLyric = CreateWindowA("BUTTON", "Apply to Selected", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                           810, 34, 135, 27, hwnd, (HMENU)212, NULL, NULL);
            hBtnSingerSettings = CreateWindowA("BUTTON", "Voicebank Settings", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                           955, 34, 145, 27, hwnd, (HMENU)213, NULL, NULL);

            // Row 2: editing tools and project/voicebank actions. No controls overlap.
            CreateWindowA("STATIC", "Tools", WS_CHILD | WS_VISIBLE, 12, 82, 42, 20, hwnd, NULL, NULL, NULL);
            CreateWindowA("BUTTON", "Select / Move", WS_CHILD | WS_VISIBLE | BS_AUTORADIOBUTTON | BS_PUSHLIKE,
                          58, 78, 105, 29, hwnd, (HMENU)400, NULL, NULL);
            CreateWindowA("BUTTON", "Draw", WS_CHILD | WS_VISIBLE | BS_AUTORADIOBUTTON | BS_PUSHLIKE,
                          169, 78, 65, 29, hwnd, (HMENU)401, NULL, NULL);
            CreateWindowA("BUTTON", "Erase", WS_CHILD | WS_VISIBLE | BS_AUTORADIOBUTTON | BS_PUSHLIKE,
                          240, 78, 65, 29, hwnd, (HMENU)402, NULL, NULL);
            CreateWindowA("BUTTON", "Bend", WS_CHILD | WS_VISIBLE | BS_AUTORADIOBUTTON | BS_PUSHLIKE,
                          311, 78, 65, 29, hwnd, (HMENU)403, NULL, NULL);
            SendMessage(GetDlgItem(hwnd, 401), BM_SETCHECK, BST_CHECKED, 0);

            CreateWindowA("STATIC", "Pitch bend", WS_CHILD | WS_VISIBLE, 395, 75, 90, 20, hwnd, NULL, NULL, NULL);
            hPitchBend = CreateWindowA("SCROLLBAR", "", WS_CHILD | WS_VISIBLE | SBS_HORZ,
                                       395, 96, 125, 18, hwnd, (HMENU)203, NULL, NULL);
            SendMessage(hPitchBend, SBM_SETRANGE, (WPARAM)90, (LPARAM)110);
            SendMessage(hPitchBend, SBM_SETPOS, (WPARAM)100, (LPARAM)TRUE);

            hBtnPlay = CreateWindowA("BUTTON", "Render && Play", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                     535, 82, 112, 30, hwnd, (HMENU)204, NULL, NULL);
            hBtnImportZip = CreateWindowA("BUTTON", "Import ZIP", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                          660, 82, 100, 30, hwnd, (HMENU)207, NULL, NULL);
            hBtnExportZip = CreateWindowA("BUTTON", "Export ZIP", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                          770, 82, 100, 30, hwnd, (HMENU)209, NULL, NULL);
            hBtnLoadFolder = CreateWindowA("BUTTON", "Load Folder", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                           880, 82, 105, 30, hwnd, (HMENU)208, NULL, NULL);
            hBtnMakeSinger = CreateWindowA("BUTTON", "Make Singer", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                           995, 82, 110, 30, hwnd, (HMENU)206, NULL, NULL);
            // The old combo remains hidden as an internal compatibility control;
            // users select tracks directly from the visible track inspector.
            hComboTrack = CreateWindowA("COMBOBOX", "", WS_CHILD | CBS_DROPDOWNLIST | WS_VSCROLL,
                                        0, 0, 0, 0, hwnd, (HMENU)302, NULL, NULL);
            hBtnAddTrack = CreateWindowA("BUTTON", "+ Add Track", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                         12, 121, 105, 27, hwnd, (HMENU)303, NULL, NULL);
            CreateWindowA("STATIC", "Select a track on the left · each track keeps its own singer and notes",
                          WS_CHILD | WS_VISIBLE, 130, 124, 620, 20, hwnd, NULL, NULL, NULL);
            Track firstTrack; firstTrack.name = "Track 1"; projectTracks.push_back(std::move(firstTrack));
            RefreshTrackList();

            CreateWindowA("STATIC", "Pitch (MIDI 0-127; scroll piano roll)", WS_CHILD | WS_VISIBLE,
                          1120, 75, 220, 20, hwnd, NULL, NULL, NULL);
            hEditNotePitch = CreateWindowExA(WS_EX_CLIENTEDGE, "EDIT", "48", WS_CHILD | WS_VISIBLE | ES_NUMBER,
                                              1120, 96, 55, 25, hwnd, (HMENU)210, NULL, NULL);
            hBtnApplyPitch = CreateWindowA("BUTTON", "Apply", WS_CHILD | WS_VISIBLE | BS_PUSHBUTTON,
                                           1185, 94, 85, 28, hwnd, (HMENU)211, NULL, NULL);
            hPitchScroll = CreateWindowA("SCROLLBAR", "", WS_CHILD | WS_VISIBLE | SBS_VERT,
                                         PR_X+PR_W+4, PR_Y, 18, PR_H, hwnd, (HMENU)214, NULL, NULL);
            SetScrollRange(hPitchScroll, SB_CTL, 0, 127-24, FALSE);
            SetScrollPos(hPitchScroll, SB_CTL, 127-pitchViewTop, TRUE);
            UpdateTimelineScroll(hwnd);
            break;
        }
        case WM_SIZE: {
            UpdateTimelineScroll(hwnd);
            InvalidateRect(hwnd, NULL, TRUE);
            break;
        }
        case WM_HSCROLL: {
            SCROLLINFO si{};
            si.cbSize = sizeof(si);
            si.fMask = SIF_ALL;
            GetScrollInfo(hwnd, SB_HORZ, &si);
            int pos = si.nPos;
            switch (LOWORD(wParam)) {
                case SB_LINELEFT: pos -= 80; break;
                case SB_LINERIGHT: pos += 80; break;
                case SB_PAGELEFT: pos -= (int)si.nPage; break;
                case SB_PAGERIGHT: pos += (int)si.nPage; break;
                case SB_THUMBPOSITION:
                case SB_THUMBTRACK: pos = si.nTrackPos; break;
                case SB_LEFT: pos = 0; break;
                case SB_RIGHT: pos = std::max(0, timelineContentWidth - PR_W); break;
                default: break;
            }
            timelineScrollX = std::max(0, std::min(pos, std::max(0, timelineContentWidth - PR_W)));
            UpdateTimelineScroll(hwnd); // extends the virtual song as the user scrolls
            InvalidateRect(hwnd, NULL, FALSE);
            break;
        }
        case WM_TIMER: {
            if (isPlaying) {
                DWORD elapsed = GetTickCount() - playStartTime;
                playheadX = playheadStartX + (int)(elapsed / 10);
                if (elapsed > totalPlayTimeMs) { isPlaying = false; playheadX = -1; KillTimer(hwnd, 1); }
                RECT dirty={PR_X,PR_Y,PR_X+PR_W,PR_Y+PR_H};
                InvalidateRect(hwnd, &dirty, FALSE);
            }
            break;
        }
        case WM_COMMAND: {
            int wmId = LOWORD(wParam);
            int wmEvent = HIWORD(wParam);

            if (wmId == 302 && wmEvent == CBN_SELCHANGE) {
                int next = (int)SendMessageA(hComboTrack, CB_GETCURSEL, 0, 0);
                if (next != CB_ERR && next != activeTrackIndex) {
                    SaveActiveTrackSingerState();
                    activeTrackIndex = next;
                    selectedNote = -1; isDragging = false; isResizing = false;
                    RestoreActiveTrackSingerState();
                    InvalidateRect(hwnd, NULL, TRUE);
                }
                break;
            }
            if (wmId == 303) {
                SaveActiveTrackSingerState();
                Track t; t.name = "Track " + std::to_string(projectTracks.size() + 1);
                projectTracks.push_back(std::move(t));
                activeTrackIndex = (int)projectTracks.size() - 1;
                RefreshTrackList(); RestoreActiveTrackSingerState();
                trackListScroll = std::max(0, (int)projectTracks.size() - 1);
                selectedNote = -1; UpdateTimelineScroll(hwnd); InvalidateRect(hwnd, NULL, TRUE);
                break;
            }

            if (wmId == 301 && wmEvent == CBN_SELCHANGE) {
                int idx = (int)SendMessageA(hComboSinger, CB_GETCURSEL, 0, 0);
                if (idx != CB_ERR) {
                    char buf[256];
                    SendMessageA(hComboSinger, CB_GETLBTEXT, idx, (LPARAM)buf);
                    std::string path = "singers/" + std::string(buf);
                    LoadVoicebank(path);
                }
                break;
            }

            if (wmId == 215) {
                OPENFILENAMEA ofn{}; char fileName[MAX_PATH] = {0};
                ofn.lStructSize=sizeof(ofn); ofn.hwndOwner=hwnd; ofn.lpstrFile=fileName; ofn.nMaxFile=MAX_PATH;
                ofn.lpstrFilter="Droplet-supported project files\0*.ust;*.ustx;*.vsq;*.vsqx;*.svp;*.vpr;*.mid;*.midi\0UTAU Sequence (*.ust)\0*.ust\0OpenUtau Sequence (*.ustx)\0*.ustx\0Vocaloid VSQ/VSQX (*.vsq;*.vsqx)\0*.vsq;*.vsqx\0Synthesizer V (*.svp)\0*.svp\0Vocaloid VPR (*.vpr)\0*.vpr\0MIDI (*.mid;*.midi)\0*.mid;*.midi\0All files (*.*)\0*.*\0";
                ofn.Flags=OFN_FILEMUSTEXIST|OFN_PATHMUSTEXIST;
                if(GetOpenFileNameA(&ofn)==TRUE) ImportProjectFile(hwnd,fileName);
                break;
            }
            if (wmId == 202) {
                std::string buf = GetWindowTextUTF8(hEditLyric);
                int pos = (int)SendMessage(hPitchBend, SBM_GETPOS, 0, 0);
                Note newNote;
                newNote.time = ActiveTrack().notes.empty() ? 0 : ActiveTrack().notes.back().time + ActiveTrack().notes.back().length + 20;
                newNote.pitch = DEFAULT_NOTE_PITCH; newNote.length = 240; newNote.lyric = buf; newNote.pitchBend = pos / 100.0f;
                ActiveTrack().notes.push_back(newNote); selectedNote = (int)ActiveTrack().notes.size() - 1;
                UpdateTimelineScroll(hwnd);
                SetWindowTextA(hEditNotePitch, "48");
                InvalidateRect(hwnd, NULL, TRUE);
            }
            else if (wmId == 204) { SynthesizeAndPlay(hwnd); }
            else if (wmId == 213) { OpenSingerSettings(hwnd); }
            else if (wmId == 212) {
                if (selectedNote >= 0 && selectedNote < (int)ActiveTrack().notes.size()) {
                    ActiveTrack().notes[selectedNote].lyric = GetWindowTextUTF8(hEditLyric);
                    InvalidateRect(hwnd, NULL, TRUE);
                } else MessageBoxA(hwnd, "Select a block in the piano roll first.", "Droplet", MB_OK | MB_ICONINFORMATION);
            }
            else if (wmId == 211) {
                if (selectedNote >= 0 && selectedNote < (int)ActiveTrack().notes.size()) {
                    char pitchText[32] = "60"; GetWindowTextA(hEditNotePitch, pitchText, sizeof(pitchText));
                    ActiveTrack().notes[selectedNote].pitch = std::max(0, std::min(127, atoi(pitchText)));
                    InvalidateRect(hwnd, NULL, TRUE);
                } else MessageBoxA(hwnd, "Select a note in the piano roll first.", "Droplet", MB_OK | MB_ICONINFORMATION);
            }
            else if (wmId == 209) { // Export ZIP
                if (currentSingerPath.empty() || currentSingerName == "No Singer Loaded") {
                    MessageBoxA(hwnd, "No singer loaded to export!", "Error", MB_OK | MB_ICONERROR);
                    break;
                }
                OPENFILENAMEA ofn; char szFile[260] = {0};
                ZeroMemory(&ofn, sizeof(ofn)); ofn.lStructSize = sizeof(ofn); ofn.hwndOwner = hwnd;
                ofn.lpstrFile = szFile; ofn.nMaxFile = sizeof(szFile);
                ofn.lpstrFilter = "ZIP Files (*.zip)\0*.zip\0";
                ofn.Flags = OFN_PATHMUSTEXIST | OFN_OVERWRITEPROMPT;

                std::string defaultName = currentSingerName + ".zip";
                strncpy(szFile, defaultName.c_str(), sizeof(szFile) - 1);
                szFile[sizeof(szFile) - 1] = '\0';

                if (GetSaveFileNameA(&ofn) == TRUE) {
                    std::string zipPath = ofn.lpstrFile;
                    std::string psCommand = "powershell.exe -Command \"Compress-Archive -Path '" + currentSingerPath + "\\*' -DestinationPath '" + zipPath + "' -Force\"";
                    WinExec(psCommand.c_str(), SW_HIDE);
                    Sleep(500);
                    MessageBoxA(hwnd, "Voicebank exported successfully!", "Droplet", MB_OK);
                }
            }
            else if (wmId == 207) { // Import ZIP
                OPENFILENAMEA ofn; char szFile[260] = {0};
                ZeroMemory(&ofn, sizeof(ofn)); ofn.lStructSize = sizeof(ofn); ofn.hwndOwner = hwnd;
                ofn.lpstrFile = szFile; ofn.nMaxFile = sizeof(szFile);
                ofn.lpstrFilter = "ZIP Files (*.zip)\0*.zip\0All Files (*.*)\0*.*\0";
                ofn.Flags = OFN_PATHMUSTEXIST | OFN_FILEMUSTEXIST;
                if (GetOpenFileNameA(&ofn) == TRUE) {
                    std::string zipPath = ofn.lpstrFile;
                    std::string folderName = fs::path(zipPath).stem().string();
                    std::string targetDir = "singers/" + folderName;
                    fs::create_directories(targetDir);
                    std::string psCommand = "powershell.exe -Command \"Expand-Archive -Path '" + zipPath + "' -DestinationPath '" + targetDir + "' -Force\"";
                    WinExec(psCommand.c_str(), SW_HIDE);
                    Sleep(1000);
                    LoadVoicebank(targetDir);
                    MessageBoxA(hwnd, "Imported and Loaded!", "Droplet", MB_OK);
                }
            }
            else if (wmId == 208) { // Load Folder
                BROWSEINFOA bi = {0};
                bi.lpszTitle = "Select a folder containing WAV files";
                bi.ulFlags = BIF_RETURNONLYFSDIRS | BIF_NEWDIALOGSTYLE;
                LPITEMIDLIST pidl = SHBrowseForFolderA(&bi);
                if (pidl != 0) {
                    char path[MAX_PATH];
                    SHGetPathFromIDListA(pidl, path);
                    CoTaskMemFree(pidl);

                    std::string sourceDir = path;
                    std::string folderName = fs::path(sourceDir).filename().string();
                    if (folderName.empty()) folderName = "ImportedSinger";
                    std::string targetDir = "singers/" + folderName;
                    fs::create_directories(targetDir);

                    std::vector<std::string> phs;
                    for (const auto& entry : fs::directory_iterator(sourceDir)) {
                        if (entry.path().extension() == ".wav") {
                            std::string ph = entry.path().stem().u8string();
                            fs::copy_file(entry.path(), fs::path(targetDir) / entry.path().filename(), fs::copy_options::overwrite_existing);
                            phs.push_back(ph);
                        }
                    }
                    if (!phs.empty()) {
                        std::ofstream ini(targetDir + "/info.ini");
                        ini << "[Voicebank]\nName=" << folderName << "\nPhonemes=";
                        for (size_t i = 0; i < phs.size(); i++) ini << phs[i] << (i < phs.size() - 1 ? "," : "");
                        ini.close();
                        LoadVoicebank(targetDir);
                        MessageBoxA(hwnd, "Folder Loaded!", "Droplet", MB_OK);
                    } else {
                        MessageBoxA(hwnd, "No WAV files found in that folder.", "Error", MB_OK | MB_ICONERROR);
                    }
                }
            }
            else if (wmId == 206) { OpenSetupWindow(); }
            else if (wmId >= 400 && wmId <= 403) { currentTool = (Tool)(wmId - 400); }
            break;
        }
        case WM_SETCURSOR: { // NEW: Cursor change for resizing
            if (LOWORD(lParam) == HTCLIENT) {
                POINT pt;
                GetCursorPos(&pt);
                ScreenToClient(hwnd, &pt);
                int noteX = pt.x - PR_X + timelineScrollX;
                int noteY = pt.y - PR_Y;
                if (pt.x >= PR_X && pt.x < PR_X + PR_W && noteY >= 0 && noteY < PR_H) {
                    for (int i = ActiveTrack().notes.size() - 1; i >= 0; i--) {
                        const auto& n = ActiveTrack().notes[i];
                        if (noteY >= PitchToY(n.pitch) && noteY <= PitchToY(n.pitch) + PITCH_ROW_H) {
                            // If hovering over the right edge of a block
                            if (noteX >= n.time + n.length - 10 && noteX <= n.time + n.length + 5) {
                                SetCursor(LoadCursor(NULL, IDC_SIZEWE));
                                return TRUE;
                            }
                        }
                    }
                }
                SetCursor(LoadCursor(NULL, IDC_ARROW));
                return TRUE;
            }
            break;
        }
        case WM_MOUSEWHEEL: {
            int delta = GET_WHEEL_DELTA_WPARAM(wParam);
            POINT mouse{};
            GetCursorPos(&mouse);
            ScreenToClient(hwnd, &mouse);

            if (mouse.x >= TRACK_PANEL_X && mouse.x < TRACK_PANEL_X + TRACK_PANEL_W) {
                int visibleRows = std::max(1, PR_H / TRACK_ROW_H);
                int maxScroll = std::max(0, (int)projectTracks.size() - visibleRows);
                trackListScroll += (delta > 0 ? -1 : 1);
                trackListScroll = std::max(0, std::min(trackListScroll, maxScroll));
            } else if (GetKeyState(VK_SHIFT) & 0x8000) {
                timelineScrollX = std::max(0, timelineScrollX + (delta > 0 ? -120 : 120));
                UpdateTimelineScroll(hwnd);
            } else {
                int pos = GetScrollPos(hPitchScroll, SB_CTL) + (delta > 0 ? -3 : 3);
                pos = std::max(0, std::min(103, pos));
                SetScrollPos(hPitchScroll, SB_CTL, pos, TRUE);
                pitchViewTop = 127 - pos;
            }
            InvalidateRect(hwnd, NULL, TRUE);
            break;
        }
        case WM_VSCROLL: {
            if((HWND)lParam==hPitchScroll) {
                int pos=GetScrollPos(hPitchScroll,SB_CTL);
                switch(LOWORD(wParam)) { case SB_LINEUP: pos-=1; break; case SB_LINEDOWN: pos+=1; break;
                    case SB_PAGEUP: pos-=12; break; case SB_PAGEDOWN: pos+=12; break;
                    case SB_THUMBPOSITION: case SB_THUMBTRACK: pos=HIWORD(wParam); break; }
                pos=std::max(0,std::min(103,pos)); SetScrollPos(hPitchScroll,SB_CTL,pos,TRUE);
                pitchViewTop=127-pos; InvalidateRect(hwnd,NULL,TRUE);
            }
            break;
        }
        case WM_LBUTTONDOWN: {
            int x = LOWORD(lParam); int y = HIWORD(lParam);

            // Click a track row to switch the active singer/project lane.
            if (x >= TRACK_PANEL_X && x < TRACK_PANEL_X + TRACK_PANEL_W &&
                y >= PR_Y && y < PR_Y + PR_H) {
                int row = (y - PR_Y) / TRACK_ROW_H;
                int index = trackListScroll + row;
                if (index >= 0 && index < (int)projectTracks.size() &&
                    index != activeTrackIndex) {
                    SaveActiveTrackSingerState();
                    activeTrackIndex = index;
                    selectedNote = -1;
                    isDragging = false;
                    isResizing = false;
                    RestoreActiveTrackSingerState();
                    RefreshTrackList();
                    InvalidateRect(hwnd, NULL, TRUE);
                }
                break;
            }

            int noteX = x - PR_X + timelineScrollX; int noteY = y - PR_Y;
            if (x >= PR_X && x < PR_X + PR_W && noteY >= 0 && noteY < PR_H) {
                int clickedIdx = -1;
                bool clickedEdge = false;

                for (int i = ActiveTrack().notes.size() - 1; i >= 0; i--) {
                    const auto& n = ActiveTrack().notes[i];
                    if (noteX >= n.time && noteX <= n.time + n.length && noteY >= PitchToY(n.pitch) && noteY <= PitchToY(n.pitch) + PITCH_ROW_H) {
                        clickedIdx = i;
                        // Check if clicking the right edge to resize
                        if (noteX >= n.time + n.length - 10) clickedEdge = true;
                        break;
                    }
                }

                if (clickedEdge && clickedIdx != -1) {
                    selectedNote = clickedIdx;
                    isResizing = true;
                    isDragging = false;
                }
                else if (currentTool == TOOL_DRAW) {
                    std::string buf = GetWindowTextUTF8(hEditLyric);
                    int pos = (int)SendMessage(hPitchBend, SBM_GETPOS, 0, 0);
                    Note newNote;
                    newNote.time = noteX / 20 * 20; newNote.pitch = YToPitch(noteY);
                    newNote.length = 240; newNote.lyric = buf; newNote.pitchBend = pos / 100.0f;
                    ActiveTrack().notes.push_back(newNote); selectedNote = ActiveTrack().notes.size() - 1;
                    UpdateTimelineScroll(hwnd);
                }
                else if (currentTool == TOOL_ERASE && clickedIdx != -1) { ActiveTrack().notes.erase(ActiveTrack().notes.begin() + clickedIdx); selectedNote = -1;
                    UpdateTimelineScroll(hwnd); }
                else if (currentTool == TOOL_SELECT && clickedIdx != -1) {
                    selectedNote = clickedIdx; isDragging = true; isResizing = false;
                    dragOffsetX = noteX - ActiveTrack().notes[clickedIdx].time;
                    dragOffsetY = noteY - PitchToY(ActiveTrack().notes[clickedIdx].pitch);
                    SetWindowTextUTF8(hEditLyric, ActiveTrack().notes[clickedIdx].lyric);
                    SetWindowTextA(hEditNotePitch, std::to_string(ActiveTrack().notes[clickedIdx].pitch).c_str());
                }
                else if (currentTool == TOOL_BEND && clickedIdx != -1) {
                    selectedNote = clickedIdx;
                    float bendY = (noteY - (PitchToY(ActiveTrack().notes[clickedIdx].pitch) + PITCH_ROW_H / 2));
                    ActiveTrack().notes[clickedIdx].pitchBend = std::max(0.5f, std::min(1.5f, 1.0f + (bendY / 25.0f)));
                }
                InvalidateRect(hwnd, NULL, TRUE);
            }
            break;
        }
        case WM_MOUSEMOVE: {
            int x = LOWORD(lParam); int y = HIWORD(lParam);
            if (isResizing && selectedNote != -1) {
                int newLength = (x - PR_X + timelineScrollX - ActiveTrack().notes[selectedNote].time) / 20 * 20;
                if (newLength < 20) newLength = 20; // Minimum block size
                ActiveTrack().notes[selectedNote].length = newLength;
                UpdateTimelineScroll(hwnd);
                InvalidateRect(hwnd, NULL, TRUE);
            }
            else if (isDragging && selectedNote != -1) {
                ActiveTrack().notes[selectedNote].time = (x - PR_X + timelineScrollX - dragOffsetX) / 20 * 20;
                ActiveTrack().notes[selectedNote].pitch = YToPitch(y - PR_Y - dragOffsetY);
                if (ActiveTrack().notes[selectedNote].time < 0) ActiveTrack().notes[selectedNote].time = 0;
                ActiveTrack().notes[selectedNote].pitch = std::max(0, std::min(127, ActiveTrack().notes[selectedNote].pitch));
                UpdateTimelineScroll(hwnd);
                InvalidateRect(hwnd, NULL, TRUE);
            }
            break;
        }
        case WM_LBUTTONUP: { isDragging = false; isResizing = false; break; }
        case WM_PAINT: {
            PAINTSTRUCT ps;
            HDC paintDC = BeginPaint(hwnd, &ps);
            RECT client{};
            GetClientRect(hwnd, &client);
            int width = std::max(1, (int)client.right);
            int height = std::max(1, (int)client.bottom);

            // Keep geometry in sync with window resizing.
            PR_W = std::max(240, width - PR_X - 42);
            PR_H = std::max(160, height - PR_Y - 28);

            HDC hdc = CreateCompatibleDC(paintDC);
            HBITMAP back = CreateCompatibleBitmap(paintDC, width, height);
            HGDIOBJ oldBitmap = SelectObject(hdc, back);

            HBRUSH wholeBg = CreateSolidBrush(RGB(14, 19, 30));
            FillRect(hdc, &client, wholeBg);
            DeleteObject(wholeBg);
            SetBkMode(hdc, TRANSPARENT);

            // Top title strip.
            SetTextColor(hdc, RGB(90, 220, 207));
            TextOutA(hdc, 12, 2, "DROPLET  /  VOCAL SYNTH STUDIO", 30);
            SetTextColor(hdc, RGB(145, 165, 185));
            TextOutA(hdc, 12, 148, "TRACKS", 6);
            TextOutA(hdc, PR_X, 148, "PIANO ROLL", 10);

            // Track inspector on the left.
            RECT trackArea = {
                TRACK_PANEL_X, PR_Y,
                TRACK_PANEL_X + TRACK_PANEL_W, PR_Y + PR_H
            };
            HBRUSH trackBg = CreateSolidBrush(RGB(20, 29, 43));
            FillRect(hdc, &trackArea, trackBg);
            DeleteObject(trackBg);

            int visibleRows = std::max(1, PR_H / TRACK_ROW_H);
            int maxTrackScroll = std::max(0, (int)projectTracks.size() - visibleRows);
            trackListScroll = std::max(0, std::min(trackListScroll, maxTrackScroll));

            for (int row = 0; row < visibleRows + 1; ++row) {
                int index = trackListScroll + row;
                if (index >= (int)projectTracks.size()) break;
                int y = PR_Y + row * TRACK_ROW_H;
                RECT r = {
                    TRACK_PANEL_X + 5, y + 4,
                    TRACK_PANEL_X + TRACK_PANEL_W - 5, y + TRACK_ROW_H - 4
                };
                bool active = index == activeTrackIndex;
                HBRUSH rowBrush = CreateSolidBrush(
                    active ? RGB(35, 75, 91) : RGB(29, 40, 56));
                FillRect(hdc, &r, rowBrush);
                DeleteObject(rowBrush);

                // A narrow accent strip makes the selected lane obvious.
                if (active) {
                    RECT accent = { r.left, r.top, r.left + 4, r.bottom };
                    HBRUSH accentBrush = CreateSolidBrush(RGB(55, 205, 190));
                    FillRect(hdc, &accent, accentBrush);
                    DeleteObject(accentBrush);
                }

                const Track& track = projectTracks[(size_t)index];
                SetTextColor(hdc, active ? RGB(120, 240, 225) : RGB(220, 230, 240));
                std::string trackTitle = track.name.empty()
                    ? "Track " + std::to_string(index + 1) : track.name;
                TextOutA(hdc, r.left + 11, r.top + 8,
                         trackTitle.c_str(), (int)trackTitle.size());

                SetTextColor(hdc, RGB(155, 177, 198));
                std::string singer = track.singerName.empty() ||
                    track.singerName == "No Singer Loaded"
                    ? "No singer assigned" : track.singerName;
                if (singer.size() > 19) singer = singer.substr(0, 18) + "...";
                TextOutA(hdc, r.left + 11, r.top + 31,
                         singer.c_str(), (int)singer.size());
            }

            // Piano keyboard strip.
            const int keyboardX = PR_X - KEYBOARD_W - 3;
            const char* pitchNames[12] = {
                "C", "C#", "D", "D#", "E", "F",
                "F#", "G", "G#", "A", "A#", "B"
            };
            for (int row = 0; row < PR_H / PITCH_ROW_H + 1; ++row) {
                int pitch = pitchViewTop - row;
                if (pitch < 0 || pitch > 127) continue;
                int y = PR_Y + row * PITCH_ROW_H;
                int pitchClass = pitch % 12;
                bool black = pitchClass == 1 || pitchClass == 3 ||
                             pitchClass == 6 || pitchClass == 8 || pitchClass == 10;
                RECT key = { keyboardX, y, PR_X - 3, y + PITCH_ROW_H };
                HBRUSH keyBrush = CreateSolidBrush(
                    black ? RGB(45, 54, 69) : RGB(196, 207, 218));
                FillRect(hdc, &key, keyBrush);
                DeleteObject(keyBrush);
                if (pitchClass == 0) {
                    char label[16];
                    sprintf_s(label, "%s%d", pitchNames[pitchClass], pitch / 12 - 1);
                    SetTextColor(hdc, RGB(27, 38, 52));
                    TextOutA(hdc, key.left + 3, y + 1, label, (int)strlen(label));
                }
            }

            // Timeline ruler with measure numbers.
            RECT ruler = { PR_X, PR_Y - 25, PR_X + PR_W, PR_Y };
            HBRUSH rulerBrush = CreateSolidBrush(RGB(27, 39, 55));
            FillRect(hdc, &ruler, rulerBrush);
            DeleteObject(rulerBrush);
            const int beatWidth = 50;
            const int barWidth = 200;
            int firstBar = timelineScrollX / barWidth;
            int lastBar = (timelineScrollX + PR_W) / barWidth + 1;
            SetTextColor(hdc, RGB(196, 215, 230));
            for (int bar = firstBar; bar <= lastBar; ++bar) {
                int x = PR_X + bar * barWidth - timelineScrollX;
                char label[24];
                sprintf_s(label, "%d", bar + 1);
                TextOutA(hdc, x + 5, PR_Y - 21, label, (int)strlen(label));
            }

            // Piano-roll background and clipped grid.
            RECT piano = { PR_X, PR_Y, PR_X + PR_W, PR_Y + PR_H };
            HBRUSH pianoBrush = CreateSolidBrush(RGB(17, 26, 40));
            FillRect(hdc, &piano, pianoBrush);
            DeleteObject(pianoBrush);

            HRGN clip = CreateRectRgn(PR_X, PR_Y, PR_X + PR_W, PR_Y + PR_H);
            SelectClipRgn(hdc, clip);

            int firstGridX = PR_X - (timelineScrollX % 20);
            for (int x = firstGridX; x < PR_X + PR_W; x += 20) {
                int projectX = timelineScrollX + x - PR_X;
                COLORREF color = (projectX % barWidth == 0)
                    ? RGB(80, 108, 132)
                    : (projectX % beatWidth == 0)
                        ? RGB(52, 76, 99) : RGB(34, 49, 67);
                HPEN pen = CreatePen(PS_SOLID, 1, color);
                HGDIOBJ oldPen = SelectObject(hdc, pen);
                MoveToEx(hdc, x, PR_Y, NULL);
                LineTo(hdc, x, PR_Y + PR_H);
                SelectObject(hdc, oldPen);
                DeleteObject(pen);
            }
            HPEN rowPen = CreatePen(PS_SOLID, 1, RGB(37, 51, 68));
            HGDIOBJ oldRowPen = SelectObject(hdc, rowPen);
            for (int y = PR_Y; y <= PR_Y + PR_H; y += PITCH_ROW_H) {
                MoveToEx(hdc, PR_X, y, NULL);
                LineTo(hdc, PR_X + PR_W, y);
            }
            SelectObject(hdc, oldRowPen);
            DeleteObject(rowPen);

            // Notes for the selected track. Other tracks remain independently
            // stored and can be selected in the left track inspector.
            SetTextColor(hdc, RGB(235, 245, 255));
            for (int i = 0; i < (int)ActiveTrack().notes.size(); ++i)
                DrawNote(hdc, i);

            // Playhead.
            int visiblePlayheadX = PR_X + playheadX - timelineScrollX;
            if (isPlaying && visiblePlayheadX >= PR_X &&
                visiblePlayheadX <= PR_X + PR_W) {
                HPEN playheadPen = CreatePen(PS_SOLID, 2, RGB(255, 91, 119));
                HGDIOBJ oldPen = SelectObject(hdc, playheadPen);
                MoveToEx(hdc, visiblePlayheadX, PR_Y, NULL);
                LineTo(hdc, visiblePlayheadX, PR_Y + PR_H);
                SelectObject(hdc, oldPen);
                DeleteObject(playheadPen);
            }

            SelectClipRgn(hdc, NULL);
            DeleteObject(clip);

            // Small timeline status footer.
            SetTextColor(hdc, RGB(125, 150, 174));
            char status[128];
            sprintf_s(status, "Timeline position: %d px  |  %d tracks",
                      timelineScrollX, (int)projectTracks.size());
            TextOutA(hdc, PR_X, PR_Y + PR_H + 5, status, (int)strlen(status));

            BitBlt(paintDC, 0, 0, width, height, hdc, 0, 0, SRCCOPY);
            SelectObject(hdc, oldBitmap);
            DeleteObject(back);
            DeleteDC(hdc);
            EndPaint(hwnd, &ps);
            return 0;
        }
        case WM_DESTROY: PostQuitMessage(0); break;
        default: return DefWindowProc(hwnd, msg, wParam, lParam);
    }
    return 0;
}

int WINAPI WinMain(HINSTANCE hInstance, HINSTANCE, LPSTR, int nCmdShow) {
    WNDCLASSA wc = {0};
    wc.lpfnWndProc = WndProc; wc.hInstance = hInstance;
    wc.hbrBackground = CreateSolidBrush(RGB(14, 19, 30));
    wc.lpszClassName = "DropletClass"; RegisterClassA(&wc);

    hMainWindow = CreateWindowA("DropletClass", "Droplet | Vocal Synth Studio - Experimental Build", WS_OVERLAPPEDWINDOW | WS_HSCROLL,
                                CW_USEDEFAULT, CW_USEDEFAULT, 1460, 720, NULL, NULL, hInstance, NULL);
    ShowWindow(hMainWindow, nCmdShow); UpdateWindow(hMainWindow);

    fs::create_directories("singers");
    std::fill(std::begin(bitmapPixels),std::end(bitmapPixels),RGB(35,45,60));

    RefreshSingerList();

    if (fs::exists("singers")) {
        for (const auto& entry : fs::directory_iterator("singers")) {
            if (entry.is_directory()) { LoadVoicebank(entry.path().string()); break; }
        }
    }

    MSG msg;
    while (GetMessage(&msg, NULL, 0, 0)) { TranslateMessage(&msg); DispatchMessage(&msg); }
    return msg.wParam;
}
