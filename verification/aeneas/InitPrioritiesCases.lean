import LayoutScriptInputOrder

/-! Priorities as GCC and Clang write them, and names without one. -/
open Aeneas Aeneas.Std Result bald_layout_script_input_order
namespace InitPrioritiesCases

def read (s : String) : Option Nat :=
  let bytes : List Std.U8 := s.toUTF8.toList.map fun b => ⟨BitVec.ofNat 8 b.toNat⟩
  if h : bytes.length ≤ Usize.max then
    match (init_priority_of (.from bytes h)).match with
    | .ok r => r.map UScalar.val
    | _ => none
  else none

def InitDigits := [read ".init_array.00101",read ".init_array.101",read ".init_array.1a",read ".init_array."]
def InitLegacy := [read ".ctors.65434",read ".dtors.00001",read ".init_array.7"]

def text (s : String) : Slice Std.U8 :=
  .from ((s.toUTF8.toList.take 100).map fun b => ⟨BitVec.ofNat 8 b.toNat⟩) (by have := List.length_take_le 100 s.toUTF8.toList; simp; scalar_tac)
def less (kind : bald_script_sort_kind.SortKind) (a b : String × Std.U64) : Option Ordering :=
  match (compare_sections kind (text a.1,a.2) (text b.1,b.2)).match with | .ok o => some o | _ => none

/-- Two names and alignments. The second one is shorter, larger and stricter. -/
def pair (kind : bald_script_sort_kind.SortKind) := less kind (".b10",4#u64) (".b2",8#u64)
def SortNames := [pair .ByName,pair .ByNameReverse]
def SortAligned := [pair .ByAlignment,pair .ByAlignmentThenName]
def SortBoth := [pair .ByNameThenAlignment,pair .ByNameReverseThenAlignment]
def SortLld := [pair (.Lld .Reverse (some .Name)),pair (.Lld .Priority (some .Name))]
end InitPrioritiesCases
