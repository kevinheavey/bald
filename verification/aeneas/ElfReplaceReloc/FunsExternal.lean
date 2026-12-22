module
public import ElfReplaceReloc.Types
@[expose] public section
open Aeneas Aeneas.Std Result bald_elf_replace_reloc

/-! These unsupported services fail the Aeneas computation, even if
Rust would later handle an Err. -/

def bald_x86_got_relax.Immediate.rewrite (_ : bald_x86_got_relax.Immediate)
    (_ : Slice Std.U8) (_ : Std.Usize) : Result (Std.U32 × Slice Std.U8) := fail .panic

def relaxed (_ : Std.U32) (_ : Slice Std.U8) (_ : Std.U64 × Std.I64)
    (_ : Std.I64) (_ : Target) (_ : Bool) (_ : Context) : Result Relaxed := fail .panic
