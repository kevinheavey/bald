//! Independent decoders for the dyld tables in a linked Mach-O image, so
//! tests can check them without relying on `llvm-objdump`'s text: every
//! chained fixup with its signing fields, and every `__unwind_info` entry.
pub mod chained;
pub mod unwind;
