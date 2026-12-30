import ResponseBytes

/-! A byte order mark is no part of the first argument, whichever way the rest of the file is read. -/
open Aeneas Aeneas.Std Result bald_response_bytes
namespace CliResponse.Extracted
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

def mark8 : List Std.U8 := [239#u8,187#u8,191#u8]
def marks16 : List (List Std.U8) := [[255#u8,254#u8],[254#u8,255#u8]]

private theorem begins (bytes : alloc.vec.Vec Std.U8) (n : Std.Usize) (mark : List Std.U8) (h : mark.length = n.val) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 (alloc.vec.Vec.deref bytes) (Array.to_slice (Array.make n mark h)) =
      ok (decide (mark <+: bytes.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  rw [List.isPrefixOf_iff_prefix,decide_eq_true_eq]
  exact ⟨fun h => (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq)).eq_iff.mp (by
    simpa [Array.to_slice,alloc.vec.Vec.deref] using List.prefix_iff_eq_take.mp h) |> fun (h : mark = bytes.val.take mark.length) => h ▸ List.take_prefix ..,
    fun h => by simpa [Array.to_slice,alloc.vec.Vec.deref] using h.map UScalar.val⟩

/-- A file without a mark goes to `utf8` as it is, one with a UTF-8 mark goes there without the mark. -/
theorem mark_is_dropped (bytes : alloc.vec.Vec Std.U8) (gnu infer : Bool) (wide : ∀ mark ∈ marks16, ¬ mark <+: bytes.val) :
    (¬ mark8 <+: bytes.val → bald_response_bytes.read bytes gnu infer = utf8 bytes gnu infer) ∧
    ∀ rest : alloc.vec.Vec Std.U8, bytes.val = mark8 ++ rest.val → bald_response_bytes.read bytes gnu infer = utf8 rest gnu infer := by
  have a : ¬ [255#u8,254#u8] <+: bytes.val := wide _ (by simp [marks16])
  have b : ¬ [254#u8,255#u8] <+: bytes.val := wide _ (by simp [marks16])
  have all : bald_response_bytes.read bytes gnu infer = (do
      let kept ← if decide (mark8 <+: bytes.val) then (do let (x,_) ← alloc.vec.Vec.split_off core.clone.CloneGlobal bytes 3#usize; ok x) else ok bytes
      utf8 kept gnu infer) := by
    simp only [bald_response_bytes.read,lift,bind_ok,begins,a,b,decide_false,Bool.false_eq_true,ite_false]
    rfl
  refine ⟨fun none_ => by rw [all]; simp [none_],fun rest is => ?_⟩
  have yes : mark8 <+: bytes.val := is ▸ List.prefix_append ..
  have long : (3#usize : Std.Usize).val ≤ bytes.val.length := by rw [is]; simp [mark8]
  obtain ⟨x,y,cut,xv⟩ : ∃ x y, alloc.vec.Vec.split_off core.clone.CloneGlobal bytes 3#usize = ok (x,y) ∧ x.val = rest.val := by
    unfold alloc.vec.Vec.split_off
    rw [ite_eq_left long]
    exact ⟨_,_,rfl,by simp [is,mark8]⟩
  obtain rfl : x = rest := by cases x; cases rest; exact congrArg _ (Slice.ext _ _ xv)
  simp only [all,yes,decide_true,ite_true,cut,bind_ok,uncurry]

/-- A mark, then `-o`. -/
theorem mark_example (gnu infer : Bool) : ∃ bytes rest : alloc.vec.Vec Std.U8, bytes.val = mark8 ++ rest.val ∧ rest.val = [45#u8,111#u8] ∧
    bald_response_bytes.read (σ := σ) bytes gnu infer = utf8 rest gnu infer := by
  let bytes : alloc.vec.Vec Std.U8 := .from (mark8 ++ [45#u8,111#u8]) (by simp [mark8]; scalar_tac)
  let rest : alloc.vec.Vec Std.U8 := .from [45#u8,111#u8] (by simp; scalar_tac)
  have is : bytes.val = mark8 ++ rest.val := by simp [bytes,rest]
  refine ⟨bytes,rest,is,by simp [rest],(mark_is_dropped bytes gnu infer ?_).2 rest is⟩
  intro mark m
  simp only [marks16,List.mem_cons,List.not_mem_nil,or_false] at m
  rw [is]
  rcases m with rfl | rfl <;> simp [mark8,List.cons_prefix_cons]

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms mark_is_dropped
#print axioms mark_example
