# MinGW-w64 compiler test inputs

The Rust test runner in `../../native.rs` builds the sources here and links them with Bald. They come from MinGW-w64 revision [6bbf64ca2c67](https://github.com/mingw-w64/mingw-w64/tree/6bbf64ca2c67b4571e8bd46024f6cdfe2f9c4875/mingw-w64-crt/testcases). The compiler cases keep the C and C++ expressions whose type rules, header compatibility, iostream support, or exception handling they exercise.
