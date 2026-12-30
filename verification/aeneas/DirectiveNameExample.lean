import DirectiveNames

/-! The names `merge`, `x` and `EXPORT`, one by one, for which the assumptions of `DirectiveNames.lookup_exact` hold. -/
open Aeneas Aeneas.Std Result bald_coff_directive_option
open ByteText (text)
namespace DirectiveNameExample

def merge : Slice Std.U8 := .from [109#u8,101#u8,114#u8,103#u8,101#u8] (by scalar_tac)
def other : Slice Std.U8 := .from [120#u8] (by scalar_tac)
def «export» : Slice Std.U8 := .from [69#u8,88#u8,80#u8,79#u8,82#u8,84#u8] (by scalar_tac)

/-- Names one by one. -/
def names : core.iter.traits.collect.IntoIterator (List (Slice Std.U8)) (Slice Std.U8) (List (Slice Std.U8)) where
  iteratorInst := { next := fun l => match l with | [] => ok (none,[]) | x::l => ok (some x,l), size_hint := fun _ => ok (0#usize,none) }
  into_iter := ok

theorem listed : ∀ l : List (Slice Std.U8), names.iteratorInst.Yields l l
  | [] => .nil rfl
  | _ :: l => .cons rfl (listed l)

/-- **The search finds the export**, which is the third name. -/
theorem third : ∃ table it xs, DirectiveKinds.of names [merge,other,«export»] = ok table ∧ DirectiveKinds.positions table 2#u32 = ok it ∧
    (core.iter.traits.iterator.IteratorFilterMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8))
      DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption).Yields it xs ∧
    xs.map (fun x => x.1.val) = [2] := by
  obtain ⟨table,made,find⟩ := DirectiveNames.lookup_exact (inst := names) (names := [merge,other,«export»]) rfl (listed _) ⟨_,rfl⟩ (by simp; scalar_tac)
  obtain ⟨it,xs,run,yields,are⟩ := find 2#u32
  refine ⟨table,it,xs,made,run,yields,?_⟩
  have places := congrArg (List.map Prod.fst) are
  rw [List.map_map] at places
  refine Eq.trans places ?_
  decide +kernel
#print axioms third
end DirectiveNameExample
