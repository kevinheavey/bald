import ByteCases
import DynMergeRust
import Control_bald_elf_types
import Control_bald_layout_script_order

/-! Read the name buckets, equality tests and prefix guards from the
compiled ranker. Drive the actual successors with the result of each
comparison. The external equality and prefix calls have slice semantics. -/
open Observe Observe.Bytes Aeneas.Control Aeneas.Control.Data
open Relr.Dynamic.Merge Control_bald_layout_script_order Control_bald_elf_types

namespace RankChecks

def flag (t : Table) : Option Nat := do
  let .binary (.shl .panic) (.int .u64 1) (.int .i32 (.ofNat n)) ← at? t 0 "_0" | none
  guard (n < 64)
  return 1 <<< n

def masks : Option Observe.Math.Env := do
  let .use (.int .u32 (.ofNat n)) ← at? data_fn_shtNoBits 0 "_0" | none
  return [("bald_elf_types::SHF_ALLOC", ← flag data_fn_shfAlloc),
          ("bald_elf_types::SHF_WRITE", ← flag data_fn_shfWrite),
          ("bald_elf_types::SHF_EXECINSTR", ← flag data_fn_execFlag),
          ("bald_elf_types::SHF_TLS", ← flag data_fn_shfTls),
          ("bald_elf_types::SHT_NOBITS",n)]

def operand (e : Observe.Math.Env) (a : Arg) : Option Nat := do
  return (← Observe.Math.arg e a).2

def testValue (t : Table) (input : Bytes) (pc : Nat) (e : Observe.Math.Env) :
    Rhs → Option Nat
  | .binary .eq a b => do return ((← operand e a) == (← operand e b)).toNat
  | .binary .ne a b => do return ((← operand e a) != (← operand e b)).toNat
  | .use (.copy src .bool) => e.lookup src
  | .call "core::intrinsics::compare_bytes" [_,_,n] => do
    mismatch input (← arrayAt t pc) (← operand e n)
  | .call "core::slice::{[T]}::starts_with" [_,_] => do
    return ((← arrayAt t pc).isPrefixOf input).toNat
  | .call f [_,_] => do
    guard (pc == 207 && f.endsWith "::eq")
    return (input == (← arrayAt data_fn_rankBase 0)).toNat
  | v => Observe.Math.value e v

def block (t : Table) (input : Bytes) (pc : Nat) (env : Observe.Math.Env) :
    Option Observe.Math.Env := do
  let mut e := env
  for w in ← t.row? pc do
    match w.value with
    | .construct "()<bool, bool>" none [a,b] =>
      e := (w.place ++ ".0", ← operand e a) :: (w.place ++ ".1", ← operand e b) :: e
    | .use (.copy _ .other) | .use (.read _ .other) | .other _ | .array _ => pure ()
    | rhs => e := (w.place,← testValue t input pc e rhs) :: e
  return e

def evaluate (p : Program) (t : Table) (input : Bytes) (flags kind : Nat) : Option Nat := do
  let env := ("_1.metadata",input.length) :: ("_2",flags) :: ("_3",kind) :: (← masks)
  follow p env (block t input) (fun pc e test => do
    let .value op := test | none
    let n ← e.lookup (← project op)
    let some b ← p[pc]? | none
    let .switch _ arms _ := b.exit | none
    if arms.any (·.1 == "0i32") then return s!"{n}i32"
    guard (n ≤ 1)
    return Observe.bit (n == 1)) (fun e => e.lookup "_0")

def names : List Bytes :=
  let rules := Rust.roRows ++ Rust.rxRows ++ Rust.zeroRows ++ Rust.rwRows
  let patterns := literals fn_rank data_fn_rank ++ literals fn_rankBase data_fn_rankBase ++
    rules.map Prod.fst
  ((List.range 24).map (fun n => List.replicate n 255) ++ patterns.flatMap variants).eraseDups

def flags (i : Nat) :=
  (i &&& 7) + (if i.testBit 3 then 1024 else 0) + (if i.testBit 4 then 0x10000000 else 0)

def verify : IO Unit := do
  for i in [:32] do
    let f := flags i
    for k in [1,8] do
      for n in names do
        let expected := Rust.rank n f k
        let actual := evaluate fn_rank data_fn_rank n f k
        unless actual == some expected do
          throw (IO.userError s!"rank {n} flags {f} type {k} expected {expected}, got {repr actual}")
  let accepted := fun n f t => evaluate fn_rank t (str n) f 1 == some (Rust.rank (str n) f 1)
  rejectChanges data_fn_rank (accepted ".text" 6)
    [(119,"_0",.use (.int .u32 26)),(117,"_465",asArray (str ".test"))]
  rejectChanges data_fn_rank (accepted ".data" 3)
    [(105,"_0",.use (.int .u32 37)),(103,"_506",asArray (str ".datu"))]
  IO.println s!"Section rank, {names.length} byte strings across 64 flag and type combinations"

end RankChecks

def main := RankChecks.verify
