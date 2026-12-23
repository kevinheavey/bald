import ElfReplaceRelocAarch64

/-! Branches after a landing pad and at the end of their reach, and stubs for slots late in a page. -/
open Aeneas Aeneas.Std Result bald_elf_replace_reloc_aarch64
namespace ArmPatchCases

/-- The instruction words, or nothing if the target is refused. -/
def code (r : Result (core.result.Result (alloc.vec.Vec Std.U8) String)) : List Nat :=
  match r.match with
  | .ok (.Ok v) => (List.range (v.val.length / 4)).map fun i =>
      (List.range 4).foldr (fun k n => ((v.val[4*i+k]?).map (·.val)).getD 0 + 256 * n) 0
  | _ => []

def BranchFrom := code (code.thunk true 0x1000#u64 0x2000#u64)
def BranchReach := code (code.thunk false 0#u64 0x8000000#u64)
def SlotAdd := code (code.stub 0x1000#u64 0x3018#u64)
def SlotAlign := code (code.stub 0x1000#u64 0x3004#u64)
def StubPages := code (code.stub 0#u64 0x100000000#u64)

end ArmPatchCases
