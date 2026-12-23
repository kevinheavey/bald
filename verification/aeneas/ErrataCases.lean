import Aarch64Errata

/-! Small code ranges with Cortex-A53 erratum sequences, and their stubs. -/
open Aeneas Aeneas.Std Result bald_aarch64_errata
namespace ErrataCases

/-- A closure that keeps what it is given. -/
def keep (T : Type) : core.ops.function.FnMut (List T) T Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut l x := ok ((),l ++ [x])

def bytes (words : List Nat) : List Std.U8 :=
  words.flatMap fun w => [w,w / 256,w / 65536,w / 16777216].map fun b => ⟨BitVec.ofNat 8 b⟩

theorem size (words : List Nat) : (bytes words).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons w t ih => simp only [bytes,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil] at ih ⊢; omega

def code (words : List Nat) (small : words.length ≤ 2000 := by decide +kernel) : Slice Std.U8 := .from (bytes words) (by rw [size]; scalar_tac)

def visited (words : List Nat) (small : words.length ≤ 2000 := by decide +kernel) : Option (List (Nat × Nat)) :=
  match (visit_843419 (keep _) (code words small) 4088#u64 0#usize 9999#usize []).match with
  | .ok l => some (l.map fun x => (x.1.val,x.2.val))
  | _ => none

/-- Two sequences of three instructions, the second one a page after the first. -/
def ErrataPage := visited ([0xd503201f,0x90000000,0xf9400021,0xf9400002] ++ List.replicate 1020 0xd503201f ++ [0x90000000,0xf9400021,0xf9400002])

/-- A sequence of four instructions that ends the code. -/
def ErrataEnd := visited [0x90000000,0xf9400021,0xd503201f,0xf9400002]

/-- A load before a multiply that does not use it. -/
def ErrataFilter : Option (List Nat) :=
  match (visit_835769 (keep _) (code [0xd503201f,0xf9400041,0x9b051883]) 0#usize 12#usize []).match with
  | .ok l => some (l.map (·.val))
  | _ => none

def patch : bald_aarch64_errata_types.Patch := ⟨4096#u64,4104#u64,false,.Moved,0#u32⟩

def ErrataBack : Option (List Nat) :=
  match (write (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (code [0xf9400002,0,0,0]) 0#usize 8#usize patch).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

/-- The ADRP is for a page 480 pages after its own, which an ADR cannot reach. -/
def ErrataAdr : Option Bool :=
  match (adr_fix (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (code [0x90000f00,0xf9400021,0xf9400002]) 8#usize 4096#u64).match with
  | .ok (fixed,_) => some fixed
  | _ => none

end ErrataCases
