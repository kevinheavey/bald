import TailPack

/-! The names `lib` and `ib` of a string table, which share their bytes, for which the assumptions of the packer hold. -/
open Aeneas Aeneas.Std Result bald_coff_tail_merge
open TailOrder TailPack
namespace TailExample

/-- `ib` is at 0 and `lib` at 2. -/
def input : Slice Std.U8 := .from [105#u8,98#u8,108#u8,105#u8,98#u8] (by simp; scalar_tac)
def ib : Slice Std.U8 := .from [105#u8,98#u8] (by simp; scalar_tac)
def lib : Slice Std.U8 := .from [108#u8,105#u8,98#u8] (by simp; scalar_tac)

/-- **The longer name comes first, and the shorter one is found inside it.** -/
theorem merged : ∃ a b, name_key ib 0#usize 0#usize = ok a ∧ name_key lib 2#usize 1#usize = ok b ∧ compare input b a = ok .lt ∧
    ∀ names : alloc.vec.Vec Entry, names.val = [b,a] → ∃ s o, pack input names = ok (s,o) ∧ s.val = [0#u8,0#u8,0#u8,0#u8,108#u8,105#u8,98#u8,0#u8] ∧
      Found input.val s.val o.val a := by
  obtain ⟨a,made_a,valid_a,text_a,id_a⟩ := keyed input.val ib 0#usize 0#usize (by simp [input,ib]) (by simp [input,ib]) (by simp [input])
  obtain ⟨b,made_b,valid_b,text_b,id_b⟩ := keyed input.val lib 2#usize 1#usize (by simp [input,lib]) (by simp [input,lib]) (by simp [input])
  refine ⟨a,b,made_a,made_b,?_,fun names is => ?_⟩
  · rw [compared input b a valid_b valid_a (by rw [text_b]; simp [Name,lib]) (by rw [text_a]; simp [Name,ib]),text_a,text_b]
    with_unfolding_all rfl
  · have ia : ident a = 0 := by simp [ident,id_a]
    have ib_ : ident b = 1 := by simp [ident,id_b]
    obtain ⟨s,o,run,bytes_,_,found⟩ := packed input names (by rw [is]; intro e h; simp at h; rcases h with rfl | rfl; exacts [valid_b.1,valid_a.1])
      (by rw [is]; intro e h; simp at h; rcases h with rfl | rfl <;> simp [ia,ib_]) (by rw [is]; simp [ia,ib_])
      (by rw [is]; simp [text_a,text_b,need,ib,lib]) (by rw [is]; simp [text_a,text_b,need,ib,lib]; scalar_tac)
    refine ⟨s,o,run,bytes_.trans ?_,found a (by rw [is]; simp)⟩
    rw [is]; simp only [List.map,text_a,text_b]
    with_unfolding_all rfl

/-- What the packer keeps for the two names. -/
theorem kept : emit [] [lib.val,ib.val] = (stored [[]] [lib.val,ib.val]).flatMap (· ++ [0#u8]) :=
  shared _ (by simp [lib,ib]; with_unfolding_all decide)

#print axioms merged
#print axioms kept
end TailExample
