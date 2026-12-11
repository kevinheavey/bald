//! MinGW-w64 setjmp, setjmpex, and SEH longjmp fixtures.
#![no_std]

mod runtime;

use core::arch::global_asm;
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};
use runtime::{Handle, check};

#[repr(C, align(16))]
struct JumpBuffer([u8; 256]);

static mut BUFFER: JumpBuffer = JumpBuffer([0; 256]);
static OUTER: AtomicU32 = AtomicU32::new(0);
static TARGET: AtomicU32 = AtomicU32::new(0);
static INNER: AtomicU32 = AtomicU32::new(0);

#[repr(C)]
struct ExceptionRecord {
    code: u32,
    flags: u32,
}

extern "C" fn outer(record: *const ExceptionRecord, _: Handle, _: Handle, _: Handle) -> i32 {
    if unsafe { (*record).flags } & 2 != 0 {
        OUTER.fetch_add(1, Relaxed);
    }
    1 // ExceptionContinueSearch
}

extern "C" fn target(record: *const ExceptionRecord, _: Handle, _: Handle, _: Handle) -> i32 {
    if unsafe { (*record).flags } & (2 | 0x20) == (2 | 0x20) {
        TARGET.fetch_add(1, Relaxed);
    }
    1
}

extern "C" fn inner(record: *const ExceptionRecord, _: Handle, _: Handle, _: Handle) -> i32 {
    if unsafe { (*record).flags } & 2 != 0 {
        INNER.fetch_add(1, Relaxed);
    }
    1
}

unsafe extern "C" {
    #[cfg_attr(extended, link_name = "_setjmpex")]
    #[cfg_attr(not(extended), link_name = "_setjmp")]
    fn checkpoint();
    fn longjmp();
    fn jump_outer(value: i32) -> i32;
    fn signal(number: i32, handler: unsafe extern "C" fn(i32)) -> usize;
    fn signal_handler(number: i32);
}

// setjmp returns twice, which ordinary Rust calls cannot express. The
// assembly frames own the continuation, all live registers, and their SEH
// unwind information. No longjmp crosses a Rust frame in these fixtures.
global_asm!(
    ".text",
    ".globl jump_outer",
    ".seh_proc jump_outer",
    "jump_outer:",
    "sub rsp, 40",
    ".seh_stackalloc 40",
    ".seh_endprologue",
    ".seh_handler {outer}, @unwind",
    "call jump_target",
    "add rsp, 40",
    "ret",
    ".seh_endproc",

    ".seh_proc jump_target",
    "jump_target:",
    "push rbp",
    ".seh_pushreg rbp",
    "sub rsp, 48",
    ".seh_stackalloc 48",
    "lea rbp, [rsp + 48]",
    ".seh_setframe rbp, 48",
    ".seh_endprologue",
    ".seh_handler {target}, @unwind",
    "mov [rsp + 32], ecx",
    "lea rcx, [rip + {buffer}]",
    ".if {no_unwind}",
    "xor edx, edx",
    ".else",
    "mov rdx, rsp",
    ".endif",
    "call {checkpoint}",
    "test eax, eax",
    "jne 2f",
    ".if {signal_test}",
    "xor eax, eax",
    "mov eax, [rax]",
    ".else",
    "mov ecx, [rsp + 32]",
    "call jump_inner",
    ".endif",
    "xor eax, eax",
    "2:",
    "add rsp, 48",
    "pop rbp",
    "ret",
    ".seh_endproc",

    ".seh_proc jump_inner",
    "jump_inner:",
    "sub rsp, 40",
    ".seh_stackalloc 40",
    ".seh_endprologue",
    ".seh_handler {inner}, @unwind",
    "mov edx, ecx",
    "lea rcx, [rip + {buffer}]",
    "call {longjmp}",
    "ud2",
    ".seh_endproc",

    ".globl signal_handler",
    "signal_handler:",
    "lea rcx, [rip + {buffer}]",
    "mov edx, 1",
    "jmp {longjmp}",

    checkpoint = sym checkpoint,
    longjmp = sym longjmp,
    buffer = sym BUFFER,
    outer = sym outer,
    target = sym target,
    inner = sym inner,
    no_unwind = const cfg!(no_unwind) as u32,
    signal_test = const cfg!(signal_test) as u32,
);

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    if cfg!(signal_test) {
        let number = 11;
        for _ in 0..2 {
            check(unsafe { signal(number, signal_handler) } != usize::MAX);
            check(unsafe { jump_outer(1) } == 1);
        }
    } else if cfg!(count_unwind) {
        check(unsafe { jump_outer(1) } == 1);
        check(OUTER.load(Relaxed) == 0);
        let expected = u32::from(!cfg!(no_unwind));
        check(TARGET.load(Relaxed) == expected && INNER.load(Relaxed) == expected);
    } else {
        for value in -300..=300 {
            check(unsafe { jump_outer(value) } == if value == 0 { 1 } else { value });
        }
    }
    0
}
