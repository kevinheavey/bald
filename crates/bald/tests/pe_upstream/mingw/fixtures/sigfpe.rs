//! MinGW-w64 SIGFPE recovery and x64 floating-point exception matrix.
#![no_std]

mod runtime;

use core::arch::global_asm;
use core::ptr::null_mut;
use runtime::{Handle, check};

type Operation = unsafe extern "C" fn();
type Handler = unsafe extern "C" fn(i32);

#[repr(C, align(16))]
struct JumpBuffer([u8; 256]);

#[repr(C)]
struct Env([u32; 2]);

static mut BUFFER: JumpBuffer = JumpBuffer([0; 256]);
static mut EXCEPTION: i32 = 0;
const ALL: i32 = 0x1f;
const INVALID: i32 = 0x10;
const DIVIDE: i32 = 0x08;
const OVERFLOW: i32 = 0x04;
const UNDERFLOW: i32 = 0x02;
const INEXACT: i32 = 0x01;

unsafe extern "C" {
    fn _setjmp();
    fn longjmp();
    fn raise(number: i32) -> i32;
    fn signal(number: i32, handler: Handler) -> usize;
    fn __fpecode() -> *const i32;
    fn fegetenv(env: *mut Env) -> i32;
    fn fesetenv(env: *const Env) -> i32;
    fn feenableexcept(mask: i32) -> i32;
    fn fedisableexcept(mask: i32) -> i32;
    fn feclearexcept(mask: i32) -> i32;
    fn _beginthreadex(
        security: Handle,
        stack: u32,
        entry: extern "system" fn(Handle) -> u32,
        arg: Handle,
        flags: u32,
        id: *mut u32,
    ) -> usize;
    fn _beginthread(entry: extern "C" fn(Handle), stack: u32, arg: Handle) -> usize;
    fn checkpoint(op: Operation) -> i32;
    fn handle_signal(number: i32);
    fn explicit();
    fn scalar_divide();
    fn scalar_invalid();
    fn scalar_overflow();
    fn scalar_underflow();
    fn scalar_inexact();
    fn vector_divide();
    fn vector_invalid();
    fn vector_overflow();
    fn vector_underflow();
    fn vector_inexact();
    fn wide_divide();
    fn wide_invalid();
    fn wide_overflow();
    fn wide_underflow();
    fn wide_inexact();
    fn wide_stack();
}

unsafe extern "system" {
    fn ExitThread(code: u32) -> !;
}

// The assembly owns the returns-twice call and the instruction that faults.
// The signal handler transfers control back without unwinding any Rust frame.
global_asm!(
    r#"
    .text
    .globl checkpoint
    .seh_proc checkpoint
checkpoint:
    sub rsp, 40
    .seh_stackalloc 40
    .seh_endprologue
    mov qword ptr [rsp + 32], rcx
    lea rcx, [rip + {buffer}]
    xor edx, edx
    call {_setjmp}
    test eax, eax
    jne 2f
    call qword ptr [rsp + 32]
    xor eax, eax
2:
    add rsp, 40
    ret
    .seh_endproc

    .globl handle_signal
handle_signal:
    mov dword ptr [rip + {exception}], edx
    fninit
    lea rcx, [rip + {buffer}]
    mov edx, 1
    jmp {longjmp}

    .globl explicit
explicit:
    mov ecx, 8
    jmp {raise}

    .macro operation name, op, left, right
    .globl \name
\name:
    movaps xmm0, xmmword ptr [rip + \left]
    movaps xmm1, xmmword ptr [rip + \right]
    \op xmm0, xmm1
    ret
    .endm

    operation scalar_divide, divss, one, zero
    operation scalar_invalid, divss, zero, zero
    operation scalar_overflow, mulss, maximum, two
    operation scalar_underflow, mulss, minimum, minimum
    operation scalar_inexact, divss, one, three
    operation vector_divide, divps, one, zero
    operation vector_invalid, divps, zero, zero
    operation vector_overflow, mulps, maximum, two
    operation vector_underflow, mulps, minimum, minimum
    operation vector_inexact, divps, one, three

    .macro wide_operation name, op, left, right
    .globl \name
\name:
    fld tbyte ptr [rip + \left]
    fld tbyte ptr [rip + \right]
    \op st(1), st(0)
    fwait
    fstp st(0)
    ret
    .endm

    wide_operation wide_divide, fdivp, wide_one, wide_zero
    wide_operation wide_invalid, fdivp, wide_zero, wide_zero
    wide_operation wide_overflow, fmulp, wide_max, wide_two
    wide_operation wide_underflow, fmulp, wide_min, wide_min
    wide_operation wide_inexact, fdivp, wide_one, wide_three

    .globl wide_stack
wide_stack:
    .rept 10
    fld1
    .endr
    fwait
    fninit
    ret

    .section .rdata,"dr"
    .p2align 4
zero:    .long 0, 0, 0, 0
one:     .long 0x3f800000, 0x3f800000, 0x3f800000, 0x3f800000
two:     .long 0x40000000, 0x40000000, 0x40000000, 0x40000000
three:   .long 0x40400000, 0x40400000, 0x40400000, 0x40400000
minimum: .long 0x00800000, 0x00800000, 0x00800000, 0x00800000
maximum: .long 0x7f7fffff, 0x7f7fffff, 0x7f7fffff, 0x7f7fffff
wide_zero:  .quad 0; .short 0
wide_one:   .quad 0x8000000000000000; .short 0x3fff
wide_two:   .quad 0x8000000000000000; .short 0x4000
wide_three: .quad 0xc000000000000000; .short 0x4000
wide_max:   .quad 0xffffffffffffffff; .short 0x7ffe
wide_min:   .quad 0x8000000000000000; .short 1
    "#,
    buffer = sym BUFFER,
    exception = sym EXCEPTION,
    _setjmp = sym _setjmp,
    longjmp = sym longjmp,
    raise = sym raise,
);

fn recover(operation: Operation, mask: i32, expected: i32, vector: bool) {
    unsafe {
        let mut saved = Env([0; 2]);
        check(fegetenv(&mut saved) == 0);
        check(fedisableexcept(ALL) != -1 && feclearexcept(ALL) == 0);
        check(feenableexcept(mask) != -1);
        check(signal(8, handle_signal) != usize::MAX);
        EXCEPTION = 0;
        let result = checkpoint(operation);
        let signal_code = EXCEPTION;
        let crt_code = *__fpecode();
        check(fedisableexcept(ALL) != -1 && feclearexcept(ALL) == 0);
        check(fesetenv(&saved) == 0);
        check(result == 1);
        if cfg!(native_runtime) {
            check(signal_code == crt_code);
            check(signal_code == expected || vector && matches!(signal_code, 0x8d | 0x8e));
        }
    }
}

extern "system" fn test(_: Handle) -> u32 {
    for _ in 0..2 {
        recover(explicit, 0, 0x8c, false); // _FPE_EXPLICITGEN
    }
    if cfg!(native_runtime) {
        let cases: &[(Operation, Operation, Operation, i32, i32)] = &[
            (scalar_divide, vector_divide, wide_divide, DIVIDE, 0x83),
            (scalar_invalid, vector_invalid, wide_invalid, INVALID, 0x81),
            (scalar_overflow, vector_overflow, wide_overflow, OVERFLOW, 0x84),
            (scalar_underflow, vector_underflow, wide_underflow, UNDERFLOW, 0x85),
            (scalar_inexact, vector_inexact, wide_inexact, INEXACT, 0x86),
        ];
        for &(scalar, vector, wide, mask, code) in cases {
            for _ in 0..2 {
                recover(scalar, mask, code, false);
                recover(vector, mask, code, true);
                recover(wide, mask, code, false);
            }
        }
        for _ in 0..2 {
            recover(wide_stack, INVALID, 0x8a, false);
        }
    }
    0
}

extern "C" fn begin(arg: Handle) {
    unsafe { ExitThread(test(arg)) };
}

fn join(handle: Handle) {
    check(!handle.is_null() && handle as isize != -1);
    check(unsafe { runtime::WaitForSingleObject(handle, runtime::INFINITE) } == 0);
    let mut code = 1;
    check(unsafe { runtime::GetExitCodeThread(handle, &mut code) } != 0 && code == 0);
    check(unsafe { runtime::CloseHandle(handle) } != 0);
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    check(test(null_mut()) == 0);
    join(unsafe { _beginthreadex(null_mut(), 0, test, null_mut(), 0, null_mut()) } as Handle);
    join(unsafe { _beginthread(begin, 0, null_mut()) } as Handle);
    0
}
