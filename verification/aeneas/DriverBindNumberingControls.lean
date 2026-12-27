import DriverBindNumberingFresh

open Aeneas Aeneas.Std Result
open bald_resolve_names
namespace DriverBindNumbering

private def noOcc : Occurrences :=
  ⟨Slice.from [] (by simp),Slice.from [] (by simp),Slice.from [] (by simp)⟩

private def capacityByShard : Std.Array Std.Usize 16#usize :=
  Array.make 16#usize ((List.range 16).map index) (by simp)

private def phase : Phase1 := ⟨noOcc,some capacityByShard,none⟩

/-- The empty file slice still runs all 16 instances of number_names. -/
theorem empty_files :
    ∃ rows, numbered 1 () (Slice.from ([] : List Unit) (by simp)) phase (fun _ => false) = some rows ∧
      rows.length = 16 ∧ ∀ i < 16, ∃ cap n t w, capacityByShard.val[i]? = some cap ∧
        number.number_names (callbacks (symbols phase i false)) shardNames initial
          (with_capacity_in cap ()) (Slice.from ([] : List Unit) (by simp)).len 0#u32 = ok (n,w,t) ∧
        rows[i]? = some ((0#u32,n,t),w) := by
  refine fresh () (Slice.from ([] : List Unit) (by simp)) noOcc capacityByShard
    (fun _ => true) (fun _ => true) (fun _ => some ()) (fun _ => true) (fun _ => false) ?_
  intro i _ cap _
  refine ⟨0#u32,initial,with_capacity_in cap (),?_,by decide⟩
  have len : (Slice.from ([] : List Unit) (by simp)).len = 0#usize :=
    UScalar.eq_of_val_eq (by simp)
  rw [len]
  have stop := LoopRounds.noNumber 0#usize 0#usize (by decide)
  rw [number.number_names,number.number_names_loop0]
  apply LoopRounds.last
  change number.number_names_loop0.body _ _ _ ⟨0#usize,0#usize⟩ _ _ _ = _
  simp [number.number_names_loop0.body,stop]

private def hits : Result (Std.U32 × Std.U32 × Std.U32 × Std.U32) := do
  let (a,t,n) ← shardNames.find_or_add (with_capacity_in 3#usize ()) 12#u64 2#u32 0#u32 0#u32
  let (b,t,n) ← shardNames.find_or_add t 12#u64 3#u32 0#u32 n
  let (c,_,n) ← shardNames.find_or_add t 12#u64 2#u32 0#u32 n
  ok (a,b,c,n)

/-- A second length is a miss even under the same confirmation hash.
Repeating the original does not consume a third number. -/
theorem entries : hits = ok (0#u32,1#u32,0#u32,2#u32) := by
  have sum (a b c : Std.U32) (h : a.val + b.val = c.val) : add32 a b = ok c := by
    obtain ⟨z,run,hz⟩ := plus a b (by rw [h]; exact c.bv.isLt)
    rw [run,UScalar.eq_of_val_eq (hz.trans h)]
  simp [hits,shardNames,with_capacity_in,Function.update,
    sum 0#u32 0#u32 0#u32 rfl,sum 0#u32 1#u32 1#u32 rfl,sum 1#u32 1#u32 2#u32 rfl]

theorem rejects :
    schedule 2 none = none ∧ schedule 1 (some ()) = none ∧
    reserve phase 3 = some 3#usize ∧ reserve phase 16 = none ∧
    reserve {phase with distinct := none} 3 = some 0#usize ∧
    bald_resolve_shards.bald_resolve_shard_state.numbers_fit 0#u32 268435457#u32 = ok false := by
  rw [SeenKeys.fit_exact]
  refine ⟨rfl,rfl,?_,?_,rfl,rfl⟩ <;> simp [reserve,phase,capacityByShard,Array.make,index]
  exact UScalar.eq_of_val_eq (shard_index (s := 3) (by decide))

#print axioms empty_files
#print axioms entries
#print axioms rejects
end DriverBindNumbering
