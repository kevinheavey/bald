module
public import ElfReplaceReloc.Types
@[expose] public section
open Aeneas Aeneas.Std Result bald_elf_replace_reloc

/-! Model u64::wrapping_add_signed as addition modulo 2^64.
The SIZE writer proof checks its value against the signed and unsigned
field equations. The other unsupported services below fail the Aeneas
computation, even if Rust would later handle an Err. -/

def core.num.U64.wrapping_add_signed (x : Std.U64) (y : Std.I64) : Result Std.U64 :=
  ok (core.num.U64.wrapping_add x (IScalar.hcast .U64 y))

def core.slice.Slice.starts_with {T : Type _} (_ : core.cmp.PartialEq T T)
    (_ _ : Slice T) : Result Bool := fail .panic

def alloc.fmt.format (_ : core.fmt.Arguments) : Result String := fail .panic

def bald_x86_got_relax.Immediate.rewrite (_ : bald_x86_got_relax.Immediate)
    (_ : Slice Std.U8) (_ : Std.Usize) : Result (Std.U32 × Slice Std.U8) := fail .panic

def relaxed (_ : Std.U32) (_ : Slice Std.U8) (_ : Std.U64 × Std.I64)
    (_ : Std.I64) (_ : Target) (_ : Bool) (_ : Context) : Result Relaxed := fail .panic
