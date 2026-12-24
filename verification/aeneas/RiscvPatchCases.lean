import ElfReplaceRelocRiscv64

/-! Jumps and stubs at the ends of their reach, and entries that differ from a linkage entry in one field. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reloc_riscv64
namespace RiscvPatchCases

/-- The first two words, or nothing if the target is refused. -/
def code (r : Result (core.result.Result (alloc.vec.Vec Std.U8) String)) : Option (Nat × Nat) :=
  match r.match with
  | .ok (.Ok v) =>
    let word (i : Nat) := (List.range 4).foldr (fun k n => ((v.val[i+k]?).map (·.val)).getD 0 + 256 * n) 0
    some (word 0,word 4)
  | _ => none

def slot (words : List Nat) : Option Nat :=
  let bytes := words.flatMap fun w => (List.range 4).map fun k => (⟨BitVec.ofNat 8 (w / 256^k)⟩ : Std.U8)
  if h : bytes.length = (16#usize : Std.Usize).val then
    match (code.entry_slot (Array.make 16#usize bytes h) 0x1000#u64).match with
    | .ok (some s) => some s.val
    | _ => none
  else none

def ThunkLink := code (code.thunk 0x1000#u64 0x2000#u64)
def ThunkReach := code (code.thunk 0#u64 0x180000#u64)
def ThunkHalf := code (code.thunk 0x1000#u64 0x1002#u64)
def StubEdge := code (code.stub 0#u64 0x7ffff800#u64)
def EntryOffset := slot [0xe17,0xe3e03,0x8e0367,0x13]
def EntrySign := slot [0x1e17,0xff8e3e03,0xe0367,0x13]

end RiscvPatchCases
