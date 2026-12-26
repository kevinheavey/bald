/-!
Duplicate diagnostics of bald-resolve-run/src/orphans.rs. Run
`python3 verification/bind_orphans.py` to check against fresh Rust MIR.

We observe the kind and the two arguments of place, before rendering.
Assume successful indexing and conversions, ordinary slice iteration,
HashMap insert returning the old value, and successful formatting and push.
The caller supplies the list from bald-resolve-comdat, in iteration order.
No assumption that the list contains a duplicate, or even a strong symbol.
-/
namespace BindOrphans

structure Site where
  file : Nat
  sym : Nat
  deriving DecidableEq, Repr

/-- Total views of the tables on the indices reached by the loop. Only
Section payloads matter. Replacing LinkerDefined with WeakUndef preserves
this projection (both project to none), rank, name and file_globals. -/
structure Tables where
  firstGlobal : Nat → Nat
  fileGlobals : Nat → Nat → Nat
  binding : Site → Nat
  sectionDef : Nat → Option Site
  rank : Nat → Nat

inductive Error where
  | duplicate (id : Nat) (previous current : Site)
  | other
  deriving DecidableEq, Repr

structure State where
  first : Nat → Option Site
  errors : List Error

def initial (errors : List Error) : State := ⟨fun _ => none, errors⟩

def insert (s : State) (id : Nat) (p : Site) : Option Site × State :=
  (s.first id, { s with first := fun i => if i = id then some p else s.first i })

def push (s : State) (e : Error) : State := { s with errors := s.errors ++ [e] }

-- BEGIN MIR
def globalId (t : Tables) (p : Site) :=
  t.fileGlobals p.file (p.sym - t.firstGlobal p.file)

def step (t : Tables) (allow : Bool) (s : State) (p : Site) : State :=
  let id := globalId t p
  if allow then s
  else if t.binding p = 2 then s
  else
    let result := match t.sectionDef id with
      | some kept => if t.rank id = 3 then (some kept, s) else insert s id p
      | none => insert s id p
    match result.1 with
    | none => result.2
    | some old => push result.2 (.duplicate id old p)

def check (t : Tables) (allow : Bool) (errors : List Error) (xs : List Site) :=
  xs.foldl (step t allow) (initial errors)
-- END MIR

variable (t : Tables)

/-- Independent description of the competitor at a position. Look backwards
through the input, ignoring weak entries and other global IDs. -/
def competitor (xs : List Site) (id : Nat) : Option Site :=
  (if t.rank id = 3 then t.sectionDef id else none).orElse fun _ =>
    xs.reverse.find? fun q => globalId t q == id && !decide (t.binding q = 2)

private def seen (s : State) (id : Nat) :=
  (if t.rank id = 3 then t.sectionDef id else none).orElse fun _ => s.first id

private theorem reverseInduction {motive : List Site → Prop} (xs : List Site)
    (nil : motive []) (append_singleton : ∀ ys p, motive ys → motive (ys ++ [p])) :
    motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons p ys ih => simpa using append_singleton ys.reverse p ih

private theorem history (es : List Error) (xs : List Site) (id : Nat) :
    seen t (check t false es xs) id = competitor t xs id := by
  induction xs using reverseInduction with
  | nil => rfl
  | append_singleton xs p ih =>
    simp only [check, List.foldl_append, List.foldl_cons, List.foldl_nil,
      competitor, List.reverse_append, List.reverse_singleton, List.cons_append,
      List.nil_append, List.find?_cons] at *
    generalize List.foldl _ _ xs = s at *
    by_cases same : globalId t p = id
    · cases h : t.sectionDef id <;> by_cases rank : t.rank id = 3 <;>
        by_cases weak : t.binding p = 2 <;> cases old : s.first id <;>
        simp [step, same, seen, h, rank, weak, insert, push, old] at ih ⊢ <;> exact ih
    · have unchanged : (step t false s p).first id = s.first id := by
        cases h : t.sectionDef (globalId t p) <;>
          by_cases rank : t.rank (globalId t p) = 3 <;>
          by_cases weak : t.binding p = 2 <;> cases old : s.first (globalId t p) <;>
          simp [step, h, rank, weak, insert, push, old, Ne.symm same]
      have no : (globalId t p == id) = false := by simp [same]
      unfold seen at *
      rw [unchanged, no]
      exact ih

/-- Exact change to the existing error vector, including the cited sites. -/
theorem diagnostic (es : List Error) (xs : List Site) (p : Site) :
    (check t false es (xs ++ [p])).errors =
      (check t false es xs).errors ++
        if t.binding p = 2 then [] else
          (competitor t xs (globalId t p)).toList.map fun old =>
            Error.duplicate (globalId t p) old p := by
  rw [← history t es]
  simp only [check, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ _ xs = s
  by_cases weak : t.binding p = 2
  · simp [step, weak]
  cases h : t.sectionDef (globalId t p) <;> by_cases rank : t.rank (globalId t p) = 3 <;>
    cases old : s.first (globalId t p) <;>
    simp [step, weak, h, rank, seen, insert, push, old]

theorem allowed (es : List Error) (xs : List Site) :
    check t true es xs = initial es := by
  induction xs using reverseInduction with
  | nil => rfl
  | append_singleton xs p ih => simpa [check, step] using ih

private theorem preserve (s : State) (ys : List Site) :
    ∃ rest, (ys.foldl (step t false) s).errors = s.errors ++ rest := by
  induction ys generalizing s with
  | nil => exact ⟨[], by simp⟩
  | cons p ys ih =>
    obtain ⟨rest, h⟩ := ih (step t false s p)
    rw [List.foldl_cons, h]
    simp only [step, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨rest, rfl⟩
    cases hsec : t.sectionDef (globalId t p) <;>
      by_cases hr : t.rank (globalId t p) = 3 <;>
      cases ho : s.first (globalId t p) <;>
      simp [hr, insert, ho, push, List.append_assoc]

/-- Any nonweak follower with a competitor adds a fresh Duplicate at this
position. Later iterations cannot erase it, even with pre-existing errors. -/
theorem competing (es : List Error) (xs ys : List Site) (p old : Site)
    (strong : t.binding p ≠ 2)
    (prior : competitor t xs (globalId t p) = some old) :
    ∃ rest, (check t false es (xs ++ p :: ys)).errors =
      (check t false es xs).errors ++ .duplicate (globalId t p) old p :: rest := by
  obtain ⟨rest, h⟩ := preserve t (check t false es (xs ++ [p])) ys
  refine ⟨rest, ?_⟩
  rw [diagnostic, ite_eq_right strong, prior] at h
  simpa only [check, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Option.toList_some, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append] using h

theorem kept (es : List Error) (xs ys : List Site) (p old : Site)
    (strong : t.binding p ≠ 2)
    (defined : t.sectionDef (globalId t p) = some old) (rank : t.rank (globalId t p) = 3) :
    ∃ rest, (check t false es (xs ++ p :: ys)).errors =
      (check t false es xs).errors ++ .duplicate (globalId t p) old p :: rest :=
  competing t es xs ys p old strong (by simp [competitor, rank, defined])

/-- Two dropped definitions suffice even with arbitrary unrelated or weak
rows between them. Section definitions below strong rank do not compete. -/
theorem dropped (es : List Error) (xs middle ys : List Site) (p old : Site)
    (strong : t.binding p ≠ 2) (other : t.binding old ≠ 2)
    (same : globalId t old = globalId t p)
    (unkept : t.rank (globalId t p) = 3 → t.sectionDef (globalId t p) = none)
    (gap : ∀ q ∈ middle, globalId t q = globalId t p → t.binding q = 2) :
    ∃ rest, (check t false es ((xs ++ old :: middle) ++ p :: ys)).errors =
      (check t false es (xs ++ old :: middle)).errors ++
        .duplicate (globalId t p) old p :: rest := by
  apply competing t _ _ _ _ _ strong
  have skip : (middle.reverse.find? fun q =>
      globalId t q == globalId t p && !decide (t.binding q = 2)) = none := by
    rw [List.find?_eq_none]
    intro q h
    by_cases eq : globalId t q = globalId t p
    · simp [gap q (by simpa using h) eq]
    · simp [eq]
  by_cases rank : t.rank (globalId t p) = 3
  · simp [competitor, rank, unkept rank, List.find?_append, skip, same, other]
  · simp [competitor, rank, List.find?_append, skip, same, other]

end BindOrphans
