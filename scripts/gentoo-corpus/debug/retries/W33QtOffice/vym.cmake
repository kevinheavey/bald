# The glob includes a comment-only file. Keep its macro DWARF on GCC 16
# while retaining the final -g and the pilot flags on every other source.
file(SHA256 "${CMAKE_CURRENT_SOURCE_DIR}/src/version.cpp" version_sha)
if(NOT version_sha STREQUAL "66242f9a22ee07aaa420d41578a5c971cf8d77ef2e09c03ffb7e6e33de284e52")
    message(FATAL_ERROR "Unexpected VYM version.cpp")
endif()
set_property(SOURCE src/version.cpp APPEND PROPERTY COMPILE_OPTIONS -g3 -g)
