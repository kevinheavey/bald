import RelrPatchAttempt

/-! X78 and X79. Carry the selected physical table, application word
and layout hint through an arbitrary list of attempts. A patch supplies
an ELF snapshot matching the previously selected observation. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Attempts
open Published

inductive Action where
  | layout (file : Slice Std.U8) (placement : Placement) (value : Std.U64)
  | edit (image : Replay.Snapshot) (request : Replay.Request) (pos : Nat)

abbrev Actual := Physical × Std.U64
abbrev Model := Reference × Nat
abbrev Events := List (Bool × Nat)

def execute (size : WordSize) (big : Bool) (hint : Std.U64) : Action → Result Output
  | .layout file p value => place size big hint file p value
  | .edit b e pos => replace hint b e pos

def predict (size : WordSize) (q : Nat) (m : Model) : Action → Plan
  | .layout file p value => planFull size q file p value
  | .edit b e _ => planPatch q m.2 b e m.1

def advance (i : Actual) (out : Output) : Actual := (select i.1 out.1, out.2)

def run (size : WordSize) (big : Bool) (i : Actual) : List Action → Result (Events × Actual)
  | [] => ok ([], i)
  | a :: tail => do
    let out ← execute size big i.2 a
    let (later, last) ← run size big (advance i out) tail
    ok ((out.1.isSome, out.2.val) :: later, last)

def forecast (size : WordSize) (q : Nat) (m : Model) : List Action → Events × Model
  | [] => ([], m)
  | a :: tail =>
    let plan := predict size q m a
    let later := forecast size q (select m.1 plan.1, plan.2) tail
    ((plan.1.isSome, plan.2) :: later.1, later.2)

def Pre (size : WordSize) (big : Bool) (q : Nat) (i : Actual) : Action → Prop
  | .layout _ p _ =>
    Valid size p ∧ ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val
  | .edit b e pos =>
    size = .Eight ∧ big = false ∧ i.1 = project b pos ∧ Ready b e q pos

/-- The caller supplies a fresh layout or a properly mapped snapshot
at each cut. No condition requires a retry or a patch to succeed. -/
def Permitted (size : WordSize) (big : Bool) (q : Nat) (i : Actual) : List Action → Prop
  | [] => True
  | a :: tail =>
    Pre size big q i a ∧
    ∀ out, execute size big i.2 a = ok out → Permitted size big q (advance i out) tail

def Relates (size : WordSize) (big : Bool) (q : Nat) (i : Actual) (m : Model) :=
  i.2.val = m.2 ∧ Agrees (wordBytes size).val big q i.1 m.1

theorem step (size : WordSize) (big : Bool) (q : Nat) (i : Actual) (m : Model)
    (h : Relates size big q i m) (a : Action) (pre : Pre size big q i a) :
    execute size big i.2 a ⦃ out =>
      let plan := predict size q m a
      (out.1.isSome, out.2.val) = (plan.1.isSome, plan.2) ∧
      Relates size big q (advance i out) (select m.1 plan.1, plan.2) ⦄ := by
  have spec : execute size big i.2 a ⦃ out => Checks size big q out (predict size q m a) ⦄ := by
    cases a with
    | layout file p value => exact fullAttempt size big q i.2 file p value pre.1 pre.2
    | edit b e pos =>
      obtain ⟨rfl, rfl, eq, ready⟩ := pre
      have current := h.2
      rw [eq] at current
      rw [predict, ← h.1]
      exact patchAttempt i.2 b e q pos m.1 ready current
  apply WP.spec_mono spec
  intro out check
  exact ⟨Prod.ext check.decision check.hint, check.hint,
    selected _ _ _ _ _ h.2 _ _ check.decision check.commit⟩

theorem runExact (size : WordSize) (big : Bool) (q : Nat) (i : Actual) (m : Model)
    (h : Relates size big q i m) (actions : List Action) (pre : Permitted size big q i actions) :
    run size big i actions ⦃ out =>
      let model := forecast size q m actions
      out.1 = model.1 ∧ Relates size big q out.2 model.2 ⦄ := by
  induction actions generalizing i m with
  | nil => exact (WP.spec_ok _).mpr ⟨rfl, h⟩
  | cons a tail ih =>
    obtain ⟨out, executed, events, next⟩ := Edit.returned (step size big q i m h a pre.1)
    rw [run, executed, bind_ok]
    apply WP.spec_bind (ih _ _ next (pre.2 out executed))
    rintro ⟨later, last⟩ ⟨eq, good⟩
    apply (WP.spec_ok _).mpr
    exact ⟨congrArg₂ List.cons events eq, good⟩

/-- Compare every publication decision and hint and the final loaded
word, including a truncated ELF32 sum and a wrapping ELF64 sum. -/
theorem history (size : WordSize) (big : Bool) (q : Nat) (value hint : Std.U64)
    (actions : List Action) (pre : Permitted size big q (⟨[], value.val⟩, hint) actions) :
    run size big (⟨[], value.val⟩, hint) actions ⦃ out =>
      let model := forecast size q (⟨false, value.val⟩, hint.val) actions
      let w := (wordBytes size).val
      out.1 = model.1 ∧ out.2.2.val = model.2.2 ∧
      (readWire w big out.2.1.table).count q = (if model.2.1.live then 1 else 0) ∧
      ∀ bias, loadWord w big q bias out.2.1 = expected w bias model.2.1 ⦄ := by
  apply WP.spec_mono (runExact size big q _ (⟨false, value.val⟩, hint.val)
    ⟨rfl, empty _ _ _ _⟩ actions pre)
  rintro out ⟨events, amount, h⟩
  exact ⟨events, amount, (observe _ _ q 0 _ _ h).1, fun bias => (observe _ _ q bias _ _ h).2⟩

#print axioms step
#print axioms runExact
#print axioms history
end Relr.Extracted.Attempts
