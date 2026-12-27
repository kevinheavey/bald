import DriverBindNumbering

/-! Construct the serial result from the successful child operations.
Take the reached per-file products and the actual estimate returned by
map_or_else. No distributional claim about the cardinality sketches. -/
open Aeneas Aeneas.Std Result
namespace DriverBindNumbering

variable {H A : Type}

private theorem collect {X Y : Type} (f : X → Option Y) (xs : List X)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,head⟩ := each x (by simp)
    obtain ⟨ys,tail⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp [List.mapM_cons,head,tail]⟩

/-- With no lazy table, neither a partition predicate nor its ranges
can supply a key. The wrapped and unkeyed slices are retained verbatim. -/
theorem fresh (storage : H) (files : Slice A) (occ : Occurrences)
    (d : Std.Array Std.Usize 16#usize) (keep useKeys : Unit → Bool)
    (ranges : Unit → Option Unit) (valid : Unit → Bool) (ahead : Nat → Bool)
    (calls : ∀ s < 16, ∀ cap, d.val[s]? = some cap → ∃ n w t,
      bald_resolve_names.number.number_names
        (callbacks (symbols ⟨occ,some d,none⟩ s (ahead s))) shardNames initial
        (with_capacity_in cap storage) files.len 0#u32 = ok (n,w,t) ∧ n.val ≤ 2^28) :
    let p := phase1_success occ d none keep useKeys ranges valid
    ∃ rows, numbered 1 storage files p ahead = some rows ∧ rows.length = 16 ∧
      ∀ s < 16, ∃ cap n t w, d.val[s]? = some cap ∧
        bald_resolve_names.number.number_names (callbacks (symbols p s (ahead s))) shardNames
          initial (with_capacity_in cap storage) files.len 0#u32 = ok (n,w,t) ∧
        rows[s]? = some ((0#u32,n,t),w) := by
  let p := phase1_success occ d none keep useKeys ranges valid
  obtain ⟨tasks,plan,len,each⟩ := jobs
  have keyless : p.keyed = none := rfl
  have present : p.distinct = some d := rfl
  have build : ∀ x ∈ tasks, ∃ y, number_shard storage files p ahead x = some y := by
    intro x hx
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp hx
    have lt : i < 16 := (List.getElem?_eq_some_iff.mp at_).choose.trans_eq len
    rw [each i lt] at at_
    cases Option.some.inj at_
    obtain ⟨cap,amount,get⟩ := capacity d p present lt
    obtain ⟨n,w,t,call,fit⟩ := calls i lt cap get
    change bald_resolve_names.number.number_names (callbacks (symbols p i (ahead i))) shardNames
      initial (with_capacity_in cap storage) files.len 0#u32 = ok (n,w,t) at call
    exact ⟨((0#u32,n,t),w),by simp [number_shard,amount,returned,call,SeenKeys.fit_exact]; exact fit⟩
  obtain ⟨rows,run⟩ := collect _ _ build
  have assembled : numbered 1 storage files p ahead = some rows := by
    unfold numbered
    rw [keyless,plan]
    exact run
  obtain ⟨size,at_⟩ := ordered storage files p ahead keyless assembled
  refine ⟨rows,assembled,size,fun s hs => ?_⟩
  obtain ⟨cap,n,t,w,get,call,_,index⟩ := at_ s hs
  exact ⟨cap,n,t,w,get,call,index⟩

#print axioms fresh
end DriverBindNumbering
