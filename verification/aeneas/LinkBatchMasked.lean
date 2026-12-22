import LinkScatterSkip
import LinkBatchEncounter

/-! A file's mask comes from all its successful occurrence lookups.
The worker checks it before touching the sorted range. In a skipped
file that range may be nonempty, but it has no unkeyed comparisons. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

def routesFor (d : NameData) (n : Std.Usize) (xs : List InputRow) :=
  xs.map fun x => d.route n x.spelling.bytes

structure Masked (d : NameData) (n : Std.Usize) (xs : List InputRow) (m : Std.U16) : Prop where
  read : xs.mapM d.readRow = ok (xs.map d.row)
  visit : Keys.gather n (xs.map d.row) = ok (routesFor d n xs)
  bits : Scatter.MaskOf (routesFor d n xs) m

def fromFile (d : NameData) (n : Std.Usize) (i : Nat) (f : Scatter.File InputRow)
    (m : Std.U16) : Result (List Keys.Stamp) := do
  let live ← Scatter.probe m i
  if live then comparisons d n [f] i else ok []

variable {d : NameData} {n : Std.Usize} {xs : List InputRow} {m : Std.U16}
    {f : Scatter.File InputRow} {i : Nat}

theorem make_mask (size : ∀ x ∈ xs, x.index < 2^32) (fresh : ∀ x ∈ xs, d.Fresh n x) :
    ∃ m, Masked d n xs m := by
  obtain ⟨read,visit⟩ := one_per_row xs size fresh
  obtain ⟨m,bits⟩ := Scatter.masked (Keys.legal visit) (by
    intro q h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (by decide))
  exact ⟨m,read,visit,bits⟩

private theorem read_one (sorted : Scatter.Sorted (bucketOf d) xs f) (lt : i < 16) :
    Scatter.gatherFiles [f] i = ok (Scatter.bucket (bucketOf d) xs i) := by
  have singleton : [f].mapM (fun g => g.range i) = ok [Scatter.bucket (bucketOf d) xs i] := by
    rw [List.mapM_cons,sorted.range lt,bind_tc_ok]
    have done : ([] : Buckets).mapM (fun g => g.range i) = ok [] := rfl
    rw [done,bind_tc_ok]
    rfl
  rw [Scatter.gatherFiles,singleton,bind_ok]
  simp

theorem file_extras (sorted : Scatter.Sorted (bucketOf d) xs f)
    (size : ∀ x ∈ xs, x.index < 2^32) (fresh : ∀ x ∈ xs, d.Fresh n x) (lt : i < 16) :
    comparisons d n [f] i = ok (Keys.extrasAt (routesFor d n xs) i) := by
  rw [comparisons,labels_from_rows size fresh (read_one sorted lt),bind_ok,extras_of_bucket]
  rfl

theorem Masked.file (h : Masked d n xs m) (sorted : Scatter.Sorted (bucketOf d) xs f)
    (size : ∀ x ∈ xs, x.index < 2^32) (fresh : ∀ x ∈ xs, d.Fresh n x) (lt : i < 16) :
    fromFile d n i f m = ok (Keys.extrasAt (routesFor d n xs) i) := by
  rw [fromFile,h.bits.2 i lt,bind_ok,file_extras sorted size fresh lt]
  cases Keys.extrasAt (routesFor d n xs) i <;> rfl

end LinkReference.Batch
