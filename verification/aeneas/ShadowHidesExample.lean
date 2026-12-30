import ShadowHides
import ShadowHidesCases
import Evaluate

/-! `hides_exact` for the group in `ShadowHidesCases`: the member at the end of the group wants name 1 of the archive at its start. GNU ld comes to the
library first. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_shadows ShadowHidesCases
namespace ShadowHides
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem usual (f : Std.Usize) : Usual shadows order f := ⟨⟨by simp [scan,order,words]⟩,rfl,rfl,by simp [shadows]⟩

theorem small : order.rank.val.length = 6 := by simp [order,words]
theorem target : (asks 2#u32 false).target = ok 1#usize := by
  obtain ⟨y,sub,wrap,ey⟩ := Straight.minus32 2#u32 1#u32 (by decide)
  have ey : y = 1#u32 := UScalar.eq_of_val_eq ey
  subst ey
  refine (Straight.pass (x := (⟨⟨2#u32,by scalar_tac⟩⟩ : bald_resolve_lazy_providers.MemberIndex)) rfl _).trans ?_
  refine (Straight.pass (x := 2#u32) rfl _).trans ?_
  exact (Straight.pass (x := 1#u32) (by first | exact sub | exact congrArg ok wrap) _).trans (congrArg ok (UScalar.eq_of_val_eq (by rw [Std.U32.cast_Usize_val_eq]; rfl)))
theorem key : (asks 2#u32 false).entry.key = ok 1#usize := by
  unfold bald_resolve_lazy_table.EntryRef.key bald_resolve_lazy_buffers.NameOrdinal.key
  refine (Straight.pass (x := 4#usize) rfl _).trans ?_
  have wide : 2 < UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have shift : (⟨(4#usize : Std.Usize).bv >>> 2⟩ : Std.Usize) = 1#usize := UScalar.eq_of_val_eq (by
    change ((4#usize : Std.Usize).bv >>> 2).toNat = 1
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    show (4#usize : Std.Usize).val / 2 ^ 2 = 1
    simp)
  rw [← shift]
  first
  | exact Straight.shr 4#usize 2#i32 ⟨by decide,wide⟩
  | refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
    exact congrArg (4#usize : Std.Usize).bv.ushiftRight (Nat.mod_eq_of_lt wide)
/-- The library comes before the member at input 1 in the scan from input 3. -/
theorem comes_first : ReadFirst order 4 1 3 :=
  .inr (.inr ((ScanReach.less_before _ _ _ _ (by show _ < order.rank.val.length; rw [small]; decide) (by show _ < order.rank.val.length; rw [small]; decide)).mp
    (.inl (by simp [ScanReach.group,ScanReach.Ahead,ScanReach.rankOf,ScanReach.startOf,scan,order,words]))))

theorem hidden_first : shadows.hides (asks 2#u32 false) 3#usize order true = ok true := by
  obtain ⟨b,run,is⟩ := hides_exact (usual 3#usize) (q := asks 2#u32 false) rfl target key (fun p h => by cases h) rfl
    (fun g h => by cases Option.some.inj (show some 4#usize = some g from h); rw [small]; decide) (by rw [small]; decide) (by rw [small]; decide) true
  rw [run,is.mpr (.inl ⟨4#usize,rfl,comes_first⟩)]

/-- `grouped` looks at the input before the library's. -/
theorem back_one : UScalar.sub (4#usize) (1#usize) = ok 3#usize := by
  obtain ⟨z,run,_,e⟩ := Straight.minusSize 4#usize 1#usize (by decide)
  exact (show UScalar.sub _ _ = ok z from run).trans (congrArg ok (UScalar.eq_of_val_eq e))
run_def in_group : order.grouped 4#usize using back_one
/-- **A library for `--as-needed` counts too**, if the scan comes to it while the name is open. -/
theorem hidden_needed : lazily.hides (asks 2#u32 false) 3#usize order true = ok true := by
  classical
  have one : ∀ p, held lazily.needed 1#usize = some p → p = ⟨words [4#usize],none⟩ := fun p h => (Option.some.inj (show some _ = some p from h)).symm
  have usual : Usual lazily order 3#usize := ⟨⟨by simp [scan,order,words]⟩,rfl,rfl,by simp [lazily,shadows]⟩
  obtain ⟨b,run,is⟩ := hides_exact usual (q := asks 2#u32 false) rfl target key (fun p h => by
      obtain rfl := one p h
      refine ⟨rfl,by simp [lazily,shadows],fun l ml => ?_⟩
      obtain rfl : l = 4#usize := by simpa [words] using ml
      exact ⟨by rw [small]; decide,_,in_group_run⟩) rfl
    (fun g h => by cases h) (by rw [small]; decide) (by rw [small]; decide) true
  rw [run,is.mpr (.inr ⟨rfl,_,4#usize,rfl,?_,comes_first⟩)]
  exact List.find?_eq_some_iff_append.mpr ⟨decide_eq_true (.inr (.inl (by decide))),[],[],rfl,nofun⟩
#print axioms hidden_first
#print axioms hidden_needed
end ShadowHides
