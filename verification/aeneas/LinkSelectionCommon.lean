import Select
import LinkNativeAlign
import LinkReferenceFold

/-! Replay the shard's COMMON update on every surviving tentative
definition. The bounds and alignments come from the input ELF rows,
including symbols in extracted members. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkPlan LinkObjects LinkResolve
namespace LinkReference.Selection

private theorem exactPower {a : Nat} (dvd : a ∣ maxAlignment) : UScalar.ceilPow2 a = a := by
  obtain ⟨k,rfl⟩ := alignment_power (n := 46) dvd
  cases k with
  | zero => rfl
  | succ k =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have big : 1 < 2^(k+1) := by rw [Nat.pow_succ]; omega
    have eq : (2^(k+1) - 1).log2 = k := by
      rw [Nat.log2_eq_iff (by omega),Nat.pow_succ]
      omega
    rw [UScalar.ceilPow2,ite_eq_right (by omega),eq]

variable {r : Request} {j : Job} {k : Nat} {d : Defn}

private theorem maximum (x y : Std.U64) :
    (core.cmp.impls.OrdU64.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU64.max
  split <;> scalar_tac

-- The fallback is evaluated even when the checked power exists. The shift
-- count 63 is in range for both the checked and wrapping u64 operations.
private theorem rounding (x : Std.U64) :
    bald_resolve_binding.bald_arithmetic.Pow2Alignment.round_up_saturating x =
      ok (core.option.Option.unwrap_or (core.num.U64.checked_next_power_of_two x)
        9223372036854775808#u64) := by
  have shift : (1#u64 <<< 63#i32 = ok 9223372036854775808#u64) ∧
      Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 63#i32) = 9223372036854775808#u64 :=
    ⟨rfl,rfl⟩
  simp only [bald_resolve_binding.bald_arithmetic.Pow2Alignment.round_up_saturating,
    shift,lift,bind_ok]

-- One past the largest representable power of two must saturate.
example : bald_resolve_binding.bald_arithmetic.Pow2Alignment.round_up_saturating
    9223372036854775809#u64 = ok 9223372036854775808#u64 := by
  rw [rounding]
  rfl

theorem round (x : Std.U64) (dvd : x.val ∣ maxAlignment) :
    bald_resolve_binding.bald_arithmetic.Pow2Alignment.round_up_saturating x = ok x := by
  have checked : core.num.U64.checked_next_power_of_two x = some x := by
    have fit : UScalar.check_bounds .U64 x.val :=
      (UScalar.check_bounds_eq_inBounds _ _).mpr (by scalar_tac)
    rw [core.num.U64.checked_next_power_of_two,UScalar.checked_next_power_of_two,
      exactPower dvd,UScalar.tryMkOpt,dite_eq_left fit]
    exact congrArg some (UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _))
  rw [rounding,checked]
  rfl

abbrev Totals := Std.U64 × Std.U64

def merge (p : Totals) (d : Defn) : Result Totals :=
  bald_resolve_binding.merge_common p (scalar d.size) (scalar d.value)

theorem merge_bounded (bound : d.size < 2^64) (dvd : d.value ∣ maxAlignment) (p : Totals) :
    ∃ q, merge p d = ok q ∧ q.1.val = max p.1.val d.size ∧ q.2.val = max p.2.val d.value := by
  have size := Native.scalar_ok bound
  have value := Native.scalar_ok
    ((Nat.le_of_dvd (by decide : 0 < maxAlignment) dvd).trans_lt (by decide))
  obtain ⟨a,b⟩ := p
  have align := round (scalar d.value) (value.symm ▸ dvd)
  simp only [merge,bald_resolve_binding.merge_common,align,bald_resolve_binding.bald_arithmetic.Pow2Alignment.get,
    lift,bind_ok]
  exact ⟨_,rfl,by rw [maximum,size],by rw [maximum,value]⟩

theorem merge_ok (ready : prepare r = .ok j)
    (m : d ∈ requests (unmasked j.source.input) k) (p : Totals) :
    ∃ q, merge p d = ok q ∧ q.1.val = max p.1.val d.size ∧ q.2.val = max p.2.val d.value := by
  obtain ⟨bound,dvd,_⟩ := Selector.representable ready m
  exact merge_bounded bound dvd p

/-- Sizes and alignments may come from different contributors.
The accumulator always contains both maxima for the processed prefix. -/
theorem maxima (ready : prepare r = .ok j)
    (ds : List Defn) (valid : ds ⊆ requests (unmasked j.source.input) k) (p : Totals) :
    ∃ q, ds.foldlM merge p = ok q ∧ q.1.val = (ds.map Defn.size).foldl max p.1.val ∧
      q.2.val = (ds.map Defn.value).foldl max p.2.val := by
  induction ds generalizing p with
  | nil => exact ⟨p,rfl,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨m,sub⟩ := List.cons_subset.mp valid
    obtain ⟨q,run,size,value⟩ := merge_ok ready m p
    obtain ⟨u,rest,sizes,values⟩ := ih sub q
    simp only [List.foldlM_cons,run,bind_tc_ok,List.map_cons,List.foldl_cons]
    exact ⟨u,rest,by rwa [← size],by rwa [← value]⟩

def total (ds : List Defn) (item : Nat × List Nat) : Result Common := do
  let rs := requests ds item.1
  let p ← rs.foldlM merge (0#u64,0#u64)
  ok ⟨item.1,item.2,p.1.val,p.2.val,
    rs.all fun d => d.sectionId % LinkIndex.stride == LinkIndex.inputLargeCommon⟩

theorem totals (ready : prepare r = .ok j)
    (names : List (Nat × List Nat)) :
    names.mapM (total (unmasked j.source.input)) =
      ok (names.map fun (k,spelling) => aggregate (unmasked j.source.input) k spelling) := by
  induction names with
  | nil => rfl
  | cons item names ih =>
    obtain ⟨k,spelling⟩ := item
    obtain ⟨p,run,size,value⟩ := maxima (k := k) ready _ (List.Subset.refl _) (0#u64,0#u64)
    simp only [List.mapM_cons,total,run,bind_ok,bind_tc_ok,ih,List.map_cons,aggregate,size,value]
    rfl

def allocate (ds : List Defn) : Result (List Common) :=
  let names := (ds.filterMap fun d => d.common.map (d.key, ·)).eraseDups
  let needed := names.filter fun (k,_) => !(ordinaryDefs ds).any fun d => !d.weak && d.key == k
  needed.mapM (total ds)

/-- Keep each alignment for the storage plan, even though the symbol
table only needs the allocated size and section identity. -/
theorem allocate_ok (ready : prepare r = .ok j) :
    allocate (unmasked j.source.input) = ok (allocations (unmasked j.source.input)) := by
  rw [allocate,totals ready]
  rfl

def normalize (ds : List Defn) : Result (List Defn) := do
  let allocated ← allocate ds
  ok (ordinaryDefs ds ++ allocated.map Common.defn)

theorem normalize_ok (ready : prepare r = .ok j) :
    normalize (unmasked j.source.input) = ok (surviving j.source.input) := by
  rw [normalize,allocate_ok ready,bind_ok]
  rfl

end LinkReference.Selection
