cmake_minimum_required(VERSION 3.20)
project(Droplet1 LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_executable(Droplet1 WIN32 main.cpp)

target_link_libraries(Droplet1 PRIVATE
        winmm
        comdlg32
        shell32
        ole32
)
