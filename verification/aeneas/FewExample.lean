import SortFew
import SortScatter

/-! Four numbers, two of them equal, sorted by keys and scattered into three buckets by a machine with four threads. -/
open Aeneas Aeneas.Std Result bald_bucket_sort bald_par PartialLoop
namespace FewExample

/-- Numbers have an order that Rust's operators agree with. -/
theorem laws : SortFew.Laws core.cmp.OrdU64 fun x y => decide (x.val < y.val) where
  order := by
    refine ⟨fun a b => ?_,fun a b h => ?_,fun a b c h k => ?_⟩
    · simp [core.cmp.impls.PartialOrdU64.lt]
    · simp at h ⊢; omega
    · simp at h k ⊢; omega
  total a b h k := UScalar.eq_of_val_eq (by simp at h k; omega)
  eq a b := ⟨decide (a = b),by simp,by simp⟩
  ne a b := ⟨!decide (a.val = b.val),by simp,by simp [UScalar.eq_equiv]⟩
  cmp a b := ⟨compare a.val b.val,rfl,by simp [Nat.compare_eq_lt]⟩

def key : core.ops.function.Fn Unit Std.U64 Std.U64 := ⟨⟨⟨fun _ x => ok x⟩,fun f x => ok (x,f)⟩,fun _ x => ok x⟩
def values : Slice Std.U64 := .from [7#u64,3#u64,7#u64,9#u64] (by simp; scalar_tac)

theorem sorted (par : Par) : Gives (few.sort_by_few (BuiltinCopy Std.U64) (BuiltinCopy Std.U64) core.cmp.OrdU64 key par values ()) fun r =>
    ∀ v, r = some v → sort.stable (sort.keyed core.cmp.OrdU64 key ()) values = ok v.slice :=
  SortFew.sort_by_few_stable laws _ _ (fun _ => rfl) key par values () id (fun _ _ => rfl) (by simp [values]; scalar_tac)

def bucket : BucketId Std.Usize := ⟨BuiltinCopy _,⟨fun x => ok x⟩⟩

/-- Below 4, below 8, or neither. -/
def part (x : Std.U64) : Std.Usize := if x.val < 4 then 0#usize else if x.val < 8 then 1#usize else 2#usize
def third : core.ops.function.Fn Unit (Std.Usize × Std.U64) Std.Usize := ⟨⟨⟨fun _ x => ok (part x.2)⟩,fun f x => ok (part x.2,f)⟩,fun _ x => ok (part x.2)⟩

theorem scattered (par : Par) : letI : Foreign Unit := ⟨ok 4#usize⟩
    ∃ v starts, scatter (BuiltinCopy Std.U64) bucket third par values 3#usize () = ok (v,starts) ∧ starts.val.map (·.val) = [0,1,3,4] := by
  let _ : Foreign Unit := ⟨ok 4#usize⟩
  obtain ⟨v,starts,run,_,is⟩ := SortScatter.scatter_ok (inst := bucket) (index := id) (fun _ => rfl) (BuiltinCopy Std.U64) (fn := third) (f := ()) (of := part) par values (fun _ _ _ => rfl) 3#usize
    (by scalar_tac) (by simp [values,part]) (threads := 4#usize) rfl (by simp) (by scalar_tac)
  exact ⟨v,starts,run,is.trans (by simp [values,part]; decide)⟩

#print axioms sorted
#print axioms scattered
end FewExample
