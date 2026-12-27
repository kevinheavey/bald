import Batteries.Tactic.OpenPrivate
import DriverRefusalReturnsWork

/-! Candidate indices on the resolution handed to the GNU diagnostic.
ShardLists.gather supplies distinct positions below the old length.
GNU Rest::before_numbers resets first *after* the bounds are installed.
Rest::bind extends by the interval from that reset to its current length.
resolve_finish writes globals.len() to undefined_tail. A later extension
of the table is scanned separately, starting at that saved cursor. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalWork
open bald_undefined_diagnose DriverProductionRefusal
open bald_resolve_assign (At Three)
open private enough from DriverRefusalWeakPrefix
open DriverProductionEligibility (ShardTable)
open bald_resolve_shard_state (ShardLists ShardOut Placed candidates_exact)
open DriverRefusalReturns (indices)

variable {δ β : Type} [Foreign δ] [bald_resolve_shard_state.Foreign β]
  {j : Job δ} {first : Nat} {tables : List (ShardTable β)}
  {out : Slice (ShardOut (σ := β))} {lists : ShardLists}

/-- No numbers or forced names, and idle intervening callbacks. Thus
the range extended in Rest::bind is empty. The final ID handoff copies
the gathered vector, including any stale positions, in order. -/
structure Rest (j : Job δ) (first : Nat) (tables : List (ShardTable β))
    (out : Slice (ShardOut (σ := β))) (lists : ShardLists) : Prop where
  placed : Placed 0 tables out.val
  gather : ShardLists.gather out = ok lists
  size : (tables.flatMap (·.val)).length = first
  indices : (j.res.undefined.val.map fun id => (show Std.U32 from id).val) =
    (lists.undefined.val.map fun id => (show Std.U32 from id).val)

private theorem extend {xs : List Nat} {n m : Nat}
    (distinct : xs.Nodup) (less : ∀ x ∈ xs, x < n) (grown : n ≤ m) :
    (xs ++ List.range' n (m-n)).Nodup ∧ ∀ x ∈ xs ++ List.range' n (m-n), x < m := by
  refine ⟨List.nodup_append.mpr ⟨distinct,List.nodup_range' 1,?_⟩,?_⟩
  · intro x old y new
    exact ne_of_lt ((less _ old).trans_le (List.mem_range'_1.mp new).1)
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact (less _ old).trans_le grown
    · have := List.mem_range'_1.mp new
      omega

/-- Allow a separate suffix after resolution. The explicit positions end
before the saved cursor, including stale positions that now have definitions.
No rank test on the post-assignment globals is needed. -/
theorem workAtFinish (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (size : (tables.flatMap (·.val)).length = first) (few : first < 2^32)
    {reset finish : Nat} (bounds : first ≤ reset) (grown : reset ≤ finish) (later : finish ≤ j.res.globals.val.length)
    (ids : (j.res.undefined.val.map fun id => (show Std.U32 from id).val) =
      (lists.undefined.val.map fun id => (show Std.U32 from id).val) ++ List.range' reset (finish-reset))
    (tail : j.res.undefined_tail.val = finish) :
    (∀ id ∈ j.res.undefined.val, (show Std.U32 from id).val < j.res.globals.val.length) ∧
      (indices j).Nodup := by
  obtain ⟨collected,distinct⟩ := candidates_exact placed (by rw [size]; exact few) gather
  change (lists.undefined.val.map fun id => (show Std.U32 from id).val) = _ at collected
  change (lists.undefined.val.map fun id => (show Std.U32 from id).val).Nodup at distinct
  have before : ∀ x ∈ lists.undefined.val.map (fun id => (show Std.U32 from id).val), x < first := by
    rw [collected,← size]
    intro x mem
    obtain ⟨⟨g,i⟩,hit,rfl⟩ := List.mem_map.mp mem
    exact (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hit).1)).1
  obtain ⟨unique,bound⟩ := extend distinct (fun x mem => (before x mem).trans_le bounds) grown
  rw [← ids] at unique bound
  constructor
  · intro id mem
    exact (bound _ (List.mem_map.mpr ⟨id,mem,rfl⟩)).trans_le later
  · unfold indices
    rw [tail]
    exact (extend unique bound later).1

theorem workIds (ids : Rest j first tables out lists) (few : first < 2^32)
    (grown : first ≤ j.res.globals.val.length) (tail : j.res.undefined_tail.val = j.res.globals.val.length) :
    (∀ id ∈ j.res.undefined.val, (show Std.U32 from id).val < j.res.globals.val.length) ∧
      (indices j).Nodup :=
  workAtFinish ids.placed ids.gather ids.size few grown (Nat.le_refl _) (Nat.le_refl _)
    (by simpa using ids.indices) tail

variable {α ρ σ : Type} [SharedTypes.Foreign α] [bald_resolve_walk.Foreign ρ]
  [bald_resolve_assign.Foreign σ] {p : BaldStage.Program α} {b : DriverRefusalWeak.Batch ρ p}

/-- Every original position still has a name at that position after settle. -/
theorem grows (t : DriverRefusalWeak.Tables σ b j) : t.before.length ≤ t.after.length := by
  by_contra! lt
  have old := List.getElem?_eq_getElem lt
  have hit := (t.tabled _ _).mpr ⟨_,old,rfl⟩
  obtain ⟨_,now,_⟩ := (t.done.tabled _ _).mp (t.done.numbers _ _ hit)
  exact (Nat.lt_irrefl _) (List.getElem?_eq_some_iff.mp now).1

/-- The static projection copies the settled vector without later growth.
The only extra cursor handoff is the final length stored by resolve_finish. -/
theorem settledIds (t : DriverRefusalWeak.Tables σ b j)
    (ids : Rest j t.before.length tables out lists)
    (tail : j.res.undefined_tail.val = t.after.length) :
    (∀ id ∈ j.res.undefined.val, (show Std.U32 from id).val < j.res.globals.val.length) ∧
      (indices j).Nodup := by
  have size := t.same.size.trans t.carried.size
  have grown := grows t
  exact workIds ids (grown.trans_lt t.room) (size.symm ▸ grown) (tail.trans size.symm)

/-- A final rank-zero row existed before assignment, at the same
position and with rank zero. In particular the synthetic bounds cannot
create a hole in the GNU prefix check. -/
theorem zeroIndex (t : DriverRefusalWeak.Tables σ b j) {i : Nat} {g}
    (row : j.res.globals.val[i]? = some g) (zero : g.rank = 0#u8) :
    ∃ x, t.before[i]? = some x ∧ x.rank = 0#u8 := by
  have inside : i < t.after.length := by
    rw [← t.carried.size,← t.same.size]
    exact (List.getElem?_eq_some_iff.mp row).1
  have final := List.getElem?_eq_getElem inside
  let n := t.spell t.after[i].name
  have num := (t.done.tabled n i).mpr ⟨_,final,rfl⟩
  have check : ∀ h, At t.look t.final t.after n = some h → h.rank = 0#u8 := by
    intro h get
    rw [At,num,Option.bind_some] at get
    obtain ⟨_,hit,level,_⟩ := t.copy get
    cases Option.some.inj (hit.symm.trans row)
    exact level.symm.trans zero
  by_cases own : Three n
  · obtain ⟨h,get,_,level⟩ := t.done.own rfl _ own
    exact absurd ((check h get).symm.trans level) (by decide)
  obtain ⟨x,old⟩ := t.previous _ _ num own
  obtain ⟨k,look,slot⟩ := Option.bind_eq_some_iff.mp old
  have eq := Option.some.inj ((t.done.numbers _ _ look).symm.trans num)
  subst k
  refine ⟨x,slot,?_⟩
  by_contra nz
  obtain ⟨h,get,_,level⟩ := t.done.object _ _ (fun _ => own) rfl old nz
  exact nz (level.symm.trans (check h get))

/-- The actual GNU list covers every still undefined row. No bound on
the cursor is necessary for coverage, unlike uniqueness of both walks. -/
theorem prefixOK (t : DriverRefusalWeak.Tables σ b j)
    (ids : Rest j t.before.length tables out lists)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = t.before.map (·.rank)) :
    DriverDiagnosticRoom.checkedPrefix j.res = true := by
  obtain ⟨collected,distinct⟩ :=
    candidates_exact ids.placed (by rw [ids.size]; exact (grows t).trans_lt t.room) ids.gather
  change (lists.undefined.val.map fun id => (show Std.U32 from id).val) = _ at collected
  change (lists.undefined.val.map fun id => (show Std.U32 from id).val).Nodup at distinct
  unfold DriverDiagnosticRoom.checkedPrefix
  rw [ids.indices]
  apply enough distinct
  intro i _ hit
  rw [List.getElem?_map] at hit
  obtain ⟨g,row,zero⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨x,slot,level⟩ := zeroIndex t row (UScalar.eq_of_val_eq zero)
  have same := congrArg (fun xs : List Std.U8 => xs[i]?) ranks
  simp only [List.getElem?_map,slot,Option.map_some] at same
  obtain ⟨y,atY,eq⟩ := Option.map_eq_some_iff.mp same
  rw [collected]
  exact List.mem_map.mpr ⟨(y,i),List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr atY,
    decide_eq_true (eq.trans level)⟩,rfl⟩

#print axioms zeroIndex
#print axioms prefixOK
#print axioms workAtFinish
#print axioms workIds
#print axioms grows
#print axioms settledIds
end LinkReference.Equivalence.DriverRefusalWork
