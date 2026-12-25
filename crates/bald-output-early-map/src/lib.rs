//! Map an output file early (`linux` says how Linux does it). Windows: map an output file in pieces as a lower bound on its size rises,
//! and fault each piece in on helper threads, so the writer that fills the
//! whole file at the end finds most of its pages resident.
//!
//! A fresh file page costs a fault on its first write, and a process faults
//! file pages in at most about 8.8 GiB/s however many threads write (Clang's
//! 784 MiB PDB took 110 ms to copy into its mapping, its last phase). Most
//! of a PDB's size is known well before it is written, so its file is
//! mapped early, with helpers faulting pages in while the link builds the
//! rest. The mapping stays contiguous: address space is reserved as a
//! placeholder, and each piece's view replaces the placeholder right after
//! the last (Windows 10 1803 and later), at a 64 KiB-aligned file offset.
//! The final piece is mapped exactly, so the file keeps its exact size.
//!
//! Helpers write zeros, which a fresh file holds anyway, and are stopped and
//! joined before the writer starts: they never write over its bytes.

#[cfg(target_os = "linux")]
pub mod linux;
#[cfg(windows)]
pub mod map;
pub mod pdb;
#[cfg(target_os = "linux")]
pub mod stream;
