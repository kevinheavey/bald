import DriverGroupSnapshotWalk

/-! The two mutable stores in bald-input::open_groups, after collecting
the positional File workers. A successful row here is One. With no
incoming target, neither its binary flag nor an earlier directory can
induce a retry. Keep even the unsorted directory notes, including ties.
The hypotheses on script memory and modes are those of Mutable.visit. -/
namespace LinkReference.Equivalence.DriverMemberEntry
open DriverProductionRoot.Groups.Mutable
open DriverProductionRoot.Groups.Mutable.Snapshot

variable {D E I A : Type} (c : Calls D E I A)
  (notes : Nat → Except E A → List (Nat × D))

abbrev slot (i : Nat) (xs : List (Note D)) (g : Except E A)
    (e : Effect (Except E A) (List (Note D))) := e = row c notes i xs g

theorem keep (initial : c.target = none) (i : Nat) (xs : List (Note D)) (a : A) :
    row c notes i xs (.ok a) = (none,xs) := by
  simp [row,changed,initial,save]

private theorem intact (initial : c.target = none) (i : Nat) (xs : List (Note D))
    (as : List A) :
    collect (row c notes) i xs (as.map Except.ok) = (as.map Except.ok,xs) := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,collect,keep c notes initial,ih]; rfl

/-- Characterize all normal outputs, including the frame of the mutable
borrow. No restrictions on either retry callback or on the other slots. -/
theorem preserved (initial : c.target = none) (before after : List (Except E A))
    (as : List A) (xs : List (Note D)) (out : List (Except E A) × List (Note D)) :
    Walk (slot c notes) as.length before.length (before ++ as.map Except.ok ++ after) xs out ↔
      out = (before ++ as.map Except.ok ++ after,xs) := by
  simpa only [List.length_map,intact c notes initial] using
    frame (slot c notes) (row c notes) (fun _ _ _ _ => Iff.rfl)
      before (as.map Except.ok) after xs out

/-- Transport a normal ULLBC row walk (step := Mutable.Step,
cut := Mutable.exactStep) back to raw notes. This direction works
even for errors, retries and changes to the directory snapshot. -/
theorem unproject
    (step : Nat → Dirs D → Except E A → Change D E A → Prop)
    (cut : ∀ i ds g e, step i ds g e ↔ e = visit (callbacks c notes) i ds g)
    (gs : List (Except E A)) (xs : List (Note D)) (out : List (Except E A) × Dirs D)
    (run : Walk step gs.length 0 gs (snapshot xs) out) :
    ∃ ys, Walk (slot c notes) gs.length 0 gs xs (out.1,ys) ∧ snapshot ys = out.2 := by
  have eq := frame step _ cut [] gs [] (snapshot xs) out
  have raw := walk c notes [] gs [] xs out
  simp only [List.length_nil,List.nil_append,List.append_nil] at eq raw
  exact raw.mpr (eq.mp run)

/-- Recover successful One slots from the worker projections without
assuming the post-pass vector, its order, or even successful collection. -/
theorem handoff (initial : c.target = none) {gs : List (Except E A)} {as : List A}
    (workers : gs.mapM Except.toOption = some as) (xs : List (Note D))
    (out : List (Except E A) × List (Note D)) :
    gs = as.map Except.ok ∧
    (Walk (slot c notes) gs.length 0 gs xs out ↔ out = (as.map Except.ok,xs)) := by
  have eq : gs = as.map Except.ok := by
    clear out
    induction gs generalizing as with
    | nil => cases workers; rfl
    | cons g gs ih =>
      cases g with
      | error e => simp [List.mapM_cons,Except.toOption] at workers
      | ok a =>
        simp only [List.mapM_cons,Except.toOption,Option.bind_some,Option.pure_def,
          Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at workers
        obtain ⟨tail,h,rfl⟩ := workers
        rw [ih h,List.map_cons]
  refine ⟨eq,?_⟩
  rw [eq,List.length_map]
  simpa using preserved c notes initial [] [] as xs out

#print axioms preserved
#print axioms unproject
#print axioms handoff
end LinkReference.Equivalence.DriverMemberEntry
