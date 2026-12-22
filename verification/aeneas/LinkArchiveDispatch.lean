import LinkArchiveCount
import LinkBatchDisabled

/-! Derive the partition the numbering pass actually uses from
the published ranges, occurrence count and returned metadata. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkReference.Batch
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 3600000

def boundary (xs : Slice Std.Usize) (i : Nat) := xs.val[i]?.getD 0#usize

def widths (xs : Slice Std.Usize) :=
  (List.range 16).map fun i =>
    Keys.hostIndex (((boundary xs (i+1)).val - (boundary xs i).val)/64)

abbrev Partition := Std.Usize × Keys.Widths

def off : Partition := (0#usize,noRanges)

def useKeys (table : LazyTable) (enabled : Bool) (ks : Retention) (r : Request) (j : Job) :=
  !table.queries.isSome && useful enabled (activeRows r j).length (selected ks r j)

def decideRanges (table : LazyTable) (enabled : Bool) (ks : Retention) (r : Request) (j : Job) :
    Result Partition := do
  if table.queries.isSome then ok off
  else
    let use ← NameKeys.use_partition enabled (Keys.hostIndex (activeRows r j).length)
      (Keys.hostIndex (rowed ks (select j.source.input)))
    if use then
      match table.key_ranges with
      | none => ok off
      | some xs =>
        let valid ← NameKeys.valid_partition xs 16#usize
        if valid then ok (boundary xs (xs.val.length-1),widths xs) else ok off
    else ok off

variable {t : Catalog} {table : LazyTable} {r : Request} {j : Job} {p : Publication}

theorem boundary_value (fit : t.Fits) {i : Nat} (le : i ≤ 16) :
    (boundary t.ranges i).val = t.start i := by
  obtain ⟨n,hit,val⟩ := fit.range le
  rw [boundary,hit,Option.getD_some,val]

theorem decode (fit : t.Fits) :
    (boundary t.ranges (t.ranges.val.length-1),widths t.ranges) = (t.limit,t.widths) := by
  have last : t.ranges.val.length-1 = 16 := by simp [Catalog.ranges]
  rw [last,Prod.mk.injEq]
  constructor
  · apply UScalar.eq_of_val_eq
    rw [boundary_value fit le_rfl,fit.limit,Catalog.start,Catalog.capacity,
      Keys.boundary,List.take_of_length_le (by simp [Catalog.widths])]
  · apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    have step := (fit.step lt).1
    rw [boundary_value fit lt,boundary_value fit lt.le,step,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel _ (by decide)]
    exact UScalar.eq_of_val_eq (Keys.host_index (by scalar_tac))

theorem dispatch (valid : p.Valid r j) (ready : prepare r = .ok j)
    (fits : (activeRows r j).length ≤ Std.Usize.max)
    (fit : t.Fits) (built : t.Built table) (f : Hashes) (enabled : Bool) :
    let ks := p.retained t table f r
    decideRanges table enabled ks r j =
      ok (if useKeys table enabled ks r j then (t.limit,t.widths) else off) := by
  let ks := p.retained t table f r
  obtain ⟨eq,le⟩ := total valid ready t table f
  have cnt : (Keys.hostIndex (rowed ks (select j.source.input))).val = selected ks r j :=
    (Keys.host_index (le.trans fits)).trans eq
  simp only [decideRanges,useKeys,coverage,Keys.host_index fits,cnt,ks,bind_ok,built.lengths,
    complete,ite_true,decode fit]
  have result (x y : Bool) :
      (if x then ok off else if y then ok (t.limit,t.widths) else ok off) =
        ok (if !x && y then (t.limit,t.widths) else off) := by
    cases x <;> cases y <;> rfl
  exact result _ _

end LinkReference.Archive.Cache
