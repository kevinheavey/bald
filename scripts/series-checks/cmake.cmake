# Check script for bench-incremental-series.py's CMake series. It is run
# with `cmake -P`; message(STATUS) writes to stdout. It exercises the
# language: strings, regular expressions, lists, math, JSON, generator-free
# functions and file operations, so that a broken link of cmake shows here.
cmake_policy(VERSION 3.20)

function(fib n out)
  if(n LESS 2)
    set(${out} ${n} PARENT_SCOPE)
    return()
  endif()
  math(EXPR a "${n} - 1")
  math(EXPR b "${n} - 2")
  fib(${a} x)
  fib(${b} y)
  math(EXPR r "${x} + ${y}")
  set(${out} ${r} PARENT_SCOPE)
endfunction()

set(values)
foreach(i RANGE 15)
  fib(${i} f)
  list(APPEND values ${f})
endforeach()
message(STATUS "fib: ${values}")

list(REVERSE values)
list(REMOVE_DUPLICATES values)
list(SORT values COMPARE NATURAL)
list(TRANSFORM values PREPEND "v")
list(JOIN values "," joined)
message(STATUS "list: ${joined}")

string(REGEX MATCHALL "[a-z]+[0-9]+" words "alpha1 beta22 gamma333 delta")
string(REGEX REPLACE "([a-z]+)([0-9]+)" "\\2-\\1" swapped "${words}")
string(TOUPPER "${swapped}" upper)
string(SHA256 digest "${upper}")
string(MD5 md5 "${upper}")
message(STATUS "strings: ${swapped} ${upper} ${digest} ${md5}")

math(EXPR hex "(255 << 4) ^ 0x1234" OUTPUT_FORMAT HEXADECIMAL)
message(STATUS "math: ${hex}")

set(json [=[{"name": "bald", "tags": ["linker", "fast"], "nested": {"n": 3}}]=])
string(JSON n GET "${json}" nested n)
string(JSON tags LENGTH "${json}" tags)
string(JSON json SET "${json}" nested m 4)
message(STATUS "json: ${n} ${tags} ${json}")

string(UUID uuid NAMESPACE 6ba7b810-9dad-11d1-80b4-00c04fd430c8 NAME bald TYPE SHA1)
message(STATUS "uuid: ${uuid}")

cmake_path(SET p "/a/b/../c/file.tar.gz")
cmake_path(NORMAL_PATH p OUTPUT_VARIABLE normal)
cmake_path(GET p EXTENSION ext)
message(STATUS "path: ${normal} ${ext}")

if("1.2.10" VERSION_GREATER "1.2.9" AND "abc" STRLESS "abd")
  message(STATUS "compare: ok")
endif()
