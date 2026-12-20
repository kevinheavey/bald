import Control_bald_elf_arch_dynamic
import Control_bald_elf_types
import Scalar

/-! Expressions in successful x86-64 writes. Inputs at a cut are bit
patterns for resolved values, indices and section addresses. Nonwrapping
arithmetic is conditional on success. Narrow displacement casts keep the
low 32 bits. The file offset newtype has the arithmetic of its u64 field.
This projection never attempts to evaluate unrelated memory or calls. -/
open Aeneas.Control.Data Control_bald_elf_types Control_bald_elf_arch_dynamic
open Observe Observe.Math
namespace ElfExpr

def constant (t : Table) (ty : Scalar) : Option Nat := do
  let .use (.int u (.ofNat n)) ← at? t 0 "_0" | none
  guard (ty == u)
  return n

/-- Follow the projection in the getter, the field in the x86-64
initializer and the referenced constant in bald-elf-types. -/
def code (getter : Table) (field : String) (index : Nat) (name : String)
    (source : Table) : Option Nat := do
  guard (writes getter [
    (0, "_2", .call "bald_elf_arch_dynamic::dynamic" [.move "_3" .other]),
    (1, "_0", .use (.copy ("(*_2)." ++ field) .u32))])
  let args ← fieldArgs data_fn_x86 0 "_0" "bald_elf_arch_dynamic::Dynamic"
  guard (args[index]? == some (.read ("bald_elf_types::R_X86_64_" ++ name) .u32))
  constant source .u32

def relocation : String → Option Nat
  | "bald_elf_arch_dynamic::r_glob_dat" => code data_fn_globCode "glob_dat" 1 "GLOB_DAT" data_fn_globNum
  | "bald_elf_arch_dynamic::r_jump_slot" => code data_fn_jumpCode "jump_slot" 2 "JUMP_SLOT" data_fn_jumpNum
  | "bald_elf_arch_dynamic::r_copy" => code data_fn_copyCode "copy" 4 "COPY" data_fn_copyNum
  | "bald_elf_arch_dynamic::r_irelative" => code data_fn_irCode "irelative" 5 "IRELATIVE" data_fn_irNum
  | "bald_elf_arch_dynamic::r_tpoff64" => code data_fn_tpCode "tpoff" 6 "TPOFF64" data_fn_tpNum
  | "bald_elf_arch_dynamic::r_tlsdesc" => code data_fn_descCode "tlsdesc" 7 "TLSDESC" data_fn_descNum
  | "bald_elf_arch_dynamic::r_dtpmod" => code data_fn_modCode "dtpmod" 8 "DTPMOD64" data_fn_modNum
  | "bald_elf_arch_dynamic::r_dtpoff" => code data_fn_dtpCode "dtpoff" 9 "DTPOFF64" data_fn_dtpNum
  | "bald_elf_types::{bald_elf_types::Arch}::reloc_entry_size" => some 24
  | "bald_elf_types::{bald_elf_types::Arch}::word_size"
  | "bald_elf_types::{bald_elf_types::Arch}::got_entry_size" => some 8
  | _ => none

def operand (e : Env) (a : Arg) : Option Nat := (arg e a).map Prod.snd

def evaluate (e : Env) : Rhs → Option Nat
  | .use a => operand e a
  | .cast .usize (.move p .u64) => e.lookup p
  | .cast .i64 a => operand e a
  | .cast .u32 (.move p .i64) | .cast .u32 (.move p .u64) => (e.lookup p).map (· % 2^32)
  | .cast .u32 (.move p .usize) => e.lookup p -- representable PLT ordinal
  | .binary (.shl .panic) a (.int .i32 (.ofNat n)) => (operand e a).map (· <<< n)
  | .binary (.sub .panic) a b => do return (← operand e a) + 2^64 - (← operand e b)
  | .binary (.add .panic) a b => do return (← operand e a) + (← operand e b)
  | .call "core::num::{u64}::wrapping_add" [a,b]
  | .call "core::num::{i64}::wrapping_add" [a,b] =>
    do return ((← operand e a) + (← operand e b)) % 2^64
  | .call "core::num::{u64}::wrapping_sub" [a,b]
  | .call "core::num::{i64}::wrapping_sub" [a,b] =>
    do return ((← operand e a) + 2^64 - (← operand e b)) % 2^64
  | .call "core::num::{i64}::wrapping_mul" [a,b] =>
    do return ((← operand e a) * (← operand e b)) % 2^64
  | .call "bald_address_domains::{impl core::ops::arith::Add<u64, bald_address_domains::FileOffset> for bald_address_domains::FileOffset}::add" [a,b] =>
    do return (← operand e a) + (← operand e b)
  | .call "bald_address_domains::{bald_address_domains::FileOffset}::get" [a]
  | .call "core::convert::num::{impl core::convert::From<u32> for u64}::from" [a] => operand e a
  | .call name [_] => relocation name
  | rhs => value e rhs

abbrev Trace := List (Nat × List Nat)
def reg (i : Nat) := "_" ++ toString i

def traceWith (eval : Env → Rhs → Option Nat) (t : Table) (e : Env) (path : Trace) : Option Env := do
  let mut state := e
  for (pc, locals) in path do
    for i in locals do
      let p := reg i
      let n ← eval state (← at? t pc p)
      state := (p,n) :: state
  return state

def trace := traceWith evaluate

def record (t : Table) (pc i : Nat) (e : Env) : Option (List Nat) := do
  let args ← fieldArgs t pc (reg i) "bald_elf_abi::Rela"
  let [a,b,c] := args | none
  return [← operand e a, ← operand e b, ← operand e c]

def fields (t : Table) (e : Env) (path : Trace) (pc i : Nat) : Option (List Nat) := do
  record t pc i (← trace t e path)

end ElfExpr
