import DriverGroupSnapshot

/-! Instantiate DriverGroupStateSearch with directory effects. The raw
walk computes the search from the original rank-bearing notes and makes
only the final directory update per row. The projected walk refreshes
after each store, as in open_groups. As with Calls.refresh, effects must
be determined by position and result (which may carry a note trace).
An empty trace covers disabled directories and failed resolution. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable.Snapshot

variable {D E I A : Type} (c : Calls D E I A)
  (notes : Nat → Except E A → List (Nat × D))

def callbacks : Calls D E I A :=
  { c with refresh := fun i ds result => splice i ds (notes i result) }

def attempt (i : Nat) (extra : List D) (mode : Option Bool) :=
  (c.resolve i extra).bind (c.expand i extra mode)

def save (i : Nat) (xs : List (Note D)) (r : Option (Except E A)) :
    Effect (Except E A) (List (Note D)) :=
  (r, match r with
      | none => xs
      | some result => replace i xs (notes i result))

def row (i : Nat) (xs : List (Note D)) (g : Except E A) :=
  let mid := (changed c i).map fun b => attempt c i [] (some b)
  let extra := (sorted (xs.filter fun a => a.pos < i)).map Note.path
  match mid.getD g with
  | .ok _ => save notes i xs mid
  | .error _ =>
    if extra.isEmpty then save notes i xs mid
    else save notes i xs (some (attempt c i extra none))

def projectRow (e : Effect (Except E A) (List (Note D))) : Change D E A :=
  (e.1,snapshot e.2)

private theorem midRow (i : Nat) (xs : List (Note D)) :
    first (callbacks c notes) i (snapshot xs) =
      projectRow (save notes i xs ((changed c i).map fun b => attempt c i [] (some b))) := by
  have same : changed (callbacks c notes) i = changed c i := rfl
  unfold first
  rw [same]
  cases changed c i <;> simp [projectRow,save,retry,callbacks,attempt,refresh]

theorem row_eq (i : Nat) (xs : List (Note D)) (g : Except E A) :
    visit (callbacks c notes) i (snapshot xs) g = projectRow (row c notes i xs g) := by
  unfold visit row
  rw [midRow, ← search]
  generalize (changed c i).map _ = mid
  cases mid <;> cases h : (earlier i (snapshot xs)).isEmpty <;>
    simp only [projectRow,save,unchanged,Option.getD,h,Bool.false_eq_true,↓reduceIte]
  all_goals split <;> simp [retry,callbacks,attempt,← refresh,overwrite]

/-- A failed target resolution forces the extended search whenever
the original vector contains an earlier note. No premise on the
refreshed snapshot, the old slot, or the second result. -/
theorem failedTarget (i : Nat) (xs : List (Note D)) (g : Except E A)
    (b : Bool) (err : E) (different : changed c i = some b)
    (failed : c.resolve i [] = .error err) (a : Note D) (mem : a ∈ xs) (lt : a.pos < i) :
    let extra := (sorted (xs.filter fun x => x.pos < i)).map Note.path
    let result := attempt c i extra none
    visit (callbacks c notes) i (snapshot xs) g =
      (some result,snapshot (replace i xs (notes i result))) := by
  have hit : a ∈ sorted (xs.filter fun x => x.pos < i) :=
    List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩)
  have nonempty : sorted (xs.filter fun x => x.pos < i) ≠ [] :=
    List.ne_nil_of_mem hit
  rw [row_eq]
  simp [row,different,attempt,failed,Except.bind,nonempty,projectRow,save]

#print axioms failedTarget

/-- Right side of DriverGroupState.range specialized to the snapshot
callbacks. The incoming vector need not be sorted or duplicate-free. -/
theorem collect_eq (i : Nat) (xs : List (Note D)) (gs : List (Except E A)) :
    collect (visit (callbacks c notes)) i (snapshot xs) gs =
      let r := collect (row c notes) i xs gs
      (r.1,snapshot r.2) := by
  induction gs generalizing i xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [collect,row_eq,projectRow,ih]

/-- Run the mutable vector walk on raw notes and expose exactly the
result consumed by the existing range theorem, including its frame. -/
theorem walk (before gs after : List (Except E A)) (xs : List (Note D))
    (out : List (Except E A) × Dirs D) :
    (∃ ys, Walk (fun i s g e => e = row c notes i s g) gs.length before.length
      (before ++ gs ++ after) xs (out.1,ys) ∧ snapshot ys = out.2) ↔
      let r := collect (visit (callbacks c notes)) before.length (snapshot xs) gs
      out = (before ++ r.1 ++ after,r.2) := by
  rw [collect_eq]
  cases out
  simp only [frame (fun i s g e => e = row c notes i s g) (row c notes)
    (fun _ _ _ _ => Iff.rfl) before gs after xs, Prod.mk.injEq]
  simp [and_assoc,eq_comm]

#print axioms row_eq
#print axioms walk
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable.Snapshot
