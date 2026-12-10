//! Ports of RAD Debugger's linker tests to Bald's Rust integration suite.
//! Upstream: https://github.com/EpicGamesExt/raddebugger/blob/5b0d5f67a46af5fffa52322e95a116dabf393103/src/linker/tests/linker_tests.c
//! Copyright (c) Epic Games Tools. See LICENSE in this directory.

mod coff;
mod comdat;
mod icf;
mod image;
mod imports;
mod inputs;
mod pdb;
mod sections;
mod weak;
