import CliSlotRefines
import CliDeferred

/-! Use the checked destination of the raw word and its grammar.
A recognized occurrence clears earlier errors belonging to the same destination.
An unregistered failure cannot be deferred. Map errors have a separate owner. -/
open Aeneas Aeneas.Std Result alloc.vec bald_args_parser bald_args_parser.bald_args_last_wins
namespace CliDeferred.Extracted

deriving instance DecidableEq for Owner

variable {σ : Type} [Payload σ]

private abbrev keep :=
  Deferred.discard.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairOwnerErrorBool

private theorem predicate (key : Owner) (x : Owner × anyhow.Error) :
    keep.call_mut key x = ok (!(decide (x.1 = key)), key) := by
  rcases x with ⟨owner, e⟩
  cases key <;> cases owner <;>
    simp [Deferred.discard.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairOwnerErrorBool.call_mut]

theorem clear (q : Deferred) (key : Owner) :
    ∃ r, Deferred.discard q key = ok r ∧ r.val = replace q.val key := by
  let p := fun x : Owner × anyhow.Error => !(decide (x.1 = key))
  have retained := Vec.retain_filter keep q key p (predicate key)
  unfold keep at retained
  refine ⟨Vec.from (q.val.filter p) ((List.length_filter_le _ _).trans q.property), ?_, ?_⟩
  · simp [Deferred.discard, retained]
  · simp [replace, p, bne]
    congr 1

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem add_map (q : Deferred) (e : anyhow.Error) (room : q.val.length < Std.Usize.max) :
    ∃ r, Deferred.map_info_error q e = ok r ∧ r.val = q.val ++ [(.MapInfo, e)] := by
  obtain ⟨r, push, h⟩ := returned (Vec.push_spec q (.MapInfo, e) room)
  exact ⟨r, by simp [Deferred.map_info_error, push], h⟩

theorem no_map (q : Deferred) :
    ∃ r, Deferred.without_map q = ok r ∧ r.val = replace q.val .MapInfo := by
  obtain ⟨r, call, h⟩ := clear q .MapInfo
  exact ⟨r, by simp [Deferred.without_map, call], h⟩

theorem no_pdb (q : Deferred) :
    ∃ r, Deferred.without_pdb q = ok r ∧ r.val = replace q.val (.Last (toStr "pdbpagesize")) := by
  obtain ⟨r, call, h⟩ := clear q (.Last PDB_PAGE_SIZE)
  exact ⟨r, by simp [Deferred.without_pdb, call], by unfold PDB_PAGE_SIZE at h; exact h⟩

abbrev Word := bald_args_parser.bald_args_last_wins.Occurrence

def destination (w : Word) : Option Str :=
  w.grammar.bind (fun g => CliSlot.lookup w.arg g)

theorem slot_eq (w : Word) : w.slot = ok (destination w) := by
  rcases w with ⟨a, _ | g⟩
  · rfl
  · exact CliSlot.classify a g

theorem unregistered (q : Deferred) (w : Word) (e : anyhow.Error) (absent : destination w = none) :
    Deferred.begin q w.arg w.grammar = ok (w, q) ∧ w.reject q e = ok (.Err e, q) := by
  simp [Deferred.begin, bald_args_parser.bald_args_last_wins.Occurrence.reject, slot_eq, absent, Vec.is_empty]

theorem begin_eq (q : Deferred) (w : Word) (k : Str) (known : destination w = some k) :
    ∃ r, Deferred.begin q w.arg w.grammar = ok (w, r) ∧ r.val = replace q.val (.Last k) := by
  by_cases empty : q.val = []
  · exact ⟨q, by simp [Deferred.begin, Vec.is_empty, empty], by simp [replace, empty]⟩
  · obtain ⟨r, call, h⟩ := clear q (.Last k)
    exact ⟨r, by simp [Deferred.begin, Vec.is_empty, empty, slot_eq, known, call], h⟩

theorem reject_eq (q : Deferred) (w : Word) (k : Str) (e : anyhow.Error)
    (known : destination w = some k) (room : q.val.length < Std.Usize.max) :
    ∃ r, w.reject q e = ok (.Ok (), r) ∧ r.val = q.val ++ [(.Last k, e)] := by
  obtain ⟨r, push, h⟩ := returned (Vec.push_spec q (.Last k, e) room)
  exact ⟨r, by simp [bald_args_last_wins.Occurrence.reject, slot_eq, known, push], h⟩

/-- Successful and failed instructions both begin by replacing the same slot. -/
abbrev Event (E : Type) := Word × Option E

def visit (q : Deferred) (o : Event anyhow.Error) :
    Result (core.result.Result Unit anyhow.Error × Deferred) := do
  let (w, rest) ← q.begin o.1.arg o.1.grammar
  match o.2 with
  | none => ok (.Ok (), rest)
  | some e => w.reject rest e

theorem visit_eq (q : Deferred) (o : Event anyhow.Error) (k : Str) (known : destination o.1 = some k)
    (room : q.val.length < Std.Usize.max) :
    ∃ r, visit q o = ok (.Ok (), r) ∧ r.val = update q.val (.Last k, o.2) := by
  obtain ⟨r, call, hr⟩ := begin_eq q o.1 k known
  cases h : o.2 with
  | none => exact ⟨r, by simp [visit, call, h], by simp [update, record, hr]⟩
  | some e =>
    have fit : r.val.length < Std.Usize.max := by
      rw [hr, replace]
      exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) room
    obtain ⟨v, push, hv⟩ := reject_eq r _ _ e known fit
    exact ⟨v, by simp [visit, call, h, push], by simp [hv, hr, update, record]⟩

theorem declined (q : Deferred) (a : Str) :
    Deferred.coff q a (.Ok false) = ok (.Ok false, q) := by simp [Deferred.coff]

theorem claimed (q : Deferred) (a k : Str) (known : CliSlot.lookup a .Coff = some k) :
    ∃ r, Deferred.coff q a (.Ok true) = ok (.Ok true, r) ∧ r.val = replace q.val (.Last k) := by
  by_cases empty : q.val = []
  · exact ⟨q, by simp [Deferred.coff, core.result.Result.is_ok, Vec.is_empty, empty],
      by simp [replace, empty]⟩
  · obtain ⟨r, call, hr⟩ := begin_eq q ⟨a, some .Coff⟩ k known
    exact ⟨r, by simp [Deferred.coff, core.result.Result.is_ok, Vec.is_empty, empty, call], hr⟩

theorem invalid (q : Deferred) (a k : Str) (e : anyhow.Error)
    (known : CliSlot.lookup a .Coff = some k) (room : q.val.length < Std.Usize.max) :
    ∃ r, Deferred.coff q a (.Err e) = ok (.Ok true, r) ∧ r.val = update q.val (.Last k, some e) := by
  obtain ⟨r, call, hr⟩ := begin_eq q ⟨a, some .Coff⟩ k known
  have fit : r.val.length < Std.Usize.max := by
    rw [hr, replace]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) room
  obtain ⟨v, push, hv⟩ := reject_eq r ⟨a, some .Coff⟩ k e known fit
  refine ⟨v, ?_, by simp [hv, hr, update, record]⟩
  simp [Deferred.coff, core.result.Result.is_ok, call, push, core.result.Result.Insts.CoreOpsTry.branch]

theorem immediate (q : Deferred) (a : Str) (e : anyhow.Error) (absent : CliSlot.lookup a .Coff = none) :
    Deferred.coff q a (.Err e) = ok (.Err e, q) := by
  obtain ⟨call, reject⟩ := unregistered q ⟨a, some .Coff⟩ e absent
  simp [Deferred.coff, core.result.Result.is_ok, call, reject, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def run (q : Deferred) : List (Event anyhow.Error) →
    Result (core.result.Result Unit anyhow.Error × Deferred)
  | [] => ok (.Ok (), q)
  | o :: os => do
    let (answer, r) ← visit q o
    match answer with
    | .Ok () => run r os
    | .Err e => ok (.Err e, r)

/-- The spelling table supplies the destination of each recognized option.
Different words and different grammars may name the same destination. -/
inductive Registered {E : Type} : List (Event E) → List (CliDeferred.Occurrence Owner E) → Prop
  | nil : Registered [] []
  | cons {w : Word} {k : Str} {e : Option E} {os ks}
      (known : destination w = some k) (tail : Registered os ks) :
      Registered ((w, e) :: os) ((.Last k, e) :: ks)

theorem history (q : Deferred) (os : List (Event anyhow.Error))
    (ks : List (CliDeferred.Occurrence Owner anyhow.Error)) (keys : Registered os ks)
    (room : q.val.length + os.length ≤ Std.Usize.max) :
    ∃ r, run q os = ok (.Ok (), r) ∧ r.val = ks.foldl update q.val := by
  induction keys generalizing q with
  | nil => exact ⟨q, rfl, rfl⟩
  | @cons w k e os ks known _ ih =>
    simp only [List.length_cons] at room
    obtain ⟨r, call, hr⟩ := visit_eq q (w, e) k known (by omega)
    have len : (record (Owner.Last k, e)).length ≤ 1 := by cases e <;> simp [record]
    have fit : r.val.length + os.length ≤ Std.Usize.max := by
      simp only [hr, update, List.length_append, replace]
      have kept := List.length_filter_le (fun x : Owner × anyhow.Error => x.1 != Owner.Last k) q.val
      omega
    obtain ⟨v, rest, hv⟩ := ih r fit
    exact ⟨v, by simp [run, call, rest], by rw [hv, hr, List.foldl_cons]⟩

def status : Pending Owner anyhow.Error → core.result.Result Unit anyhow.Error
  | [] => .Ok ()
  | (_, e) :: _ => .Err e

theorem finish (q : Deferred) :
    ∃ r, Deferred.finish q = ok (status q.val, r) ∧ r.val = q.val.tail := by
  cases h : q.val with
  | nil => exact ⟨q, by simp [Deferred.finish, Vec.is_empty, h, status], by simp [h]⟩
  | cons pair xs =>
    rcases pair with ⟨k, e⟩
    obtain ⟨⟨⟨slot, err⟩, r⟩, call, eq, tail⟩ :=
      returned (Vec.remove_spec q 0#usize (by simp [h]))
    simp [h] at eq tail
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨r, by simp [Deferred.finish, Vec.is_empty, h, status, call], tail⟩

/-- The first surviving error is decided by the later occurrences of
each destination. The only bound is the capacity for the occurrences. -/
theorem first (os : List (Event anyhow.Error)) (ks : List (CliDeferred.Occurrence Owner anyhow.Error))
    (keys : Registered os ks) (room : os.length ≤ Std.Usize.max) :
    ∃ r, (do let (answer, pending) ← run (Vec.new _) os
             match answer with
             | .Ok () => Deferred.finish pending
             | .Err e => ok (.Err e, pending)) = ok (status (survivors ks), r) ∧
      r.val = (survivors ks).tail := by
  obtain ⟨q, call, h⟩ := history (Vec.new _) os ks keys (by simpa using room)
  simp [CliDeferred.history, untouched] at h
  obtain ⟨r, done, tail⟩ := finish q
  rw [h] at done tail
  exact ⟨r, by simp [call, done], tail⟩

end CliDeferred.Extracted
