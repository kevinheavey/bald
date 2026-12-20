import RelrFullAttempt
import RelrPatchProjection

/-! Reopen the prior packed table for each little-endian ELF64 patch.
The ELF directory must still point to the published bytes. We do not
assume that the decoder accepts those bytes. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Attempts
open decode Reader Edit Replay

def linked (b : Snapshot) : Prop :=
  let img := imageFromBytes b.input
  ∃ t a n s, imageTags img = some (t, a, n) ∧
    payload img.parsed.elf a n = some s ∧ Reader.bytes s = tableBytes b

structure Ready (b : Snapshot) (e : Request) (q pos : Nat) : Prop where
  openFile : Replay.Ready b
  admissible : Replay.Admissible b [e]
  located : linked b
  fits : pos + 8 ≤ b.input.val.length
  prior : Away pos (queue e.prior)
  disjoint : Separated (locations b) e.kind e.rows.val q pos
  away : ∀ t xs, expectedTable (imageFromBytes b.input) = .found t xs →
    let bs := data (inputs b e xs)
    Away pos (Edit.publication t (resized b.layout.relr bs.length) bs)

private theorem watch (b : Snapshot) (e : Request) (q pos : Nat) (ready : Ready b e q pos)
    (t : Tags) (xs : List Nat) (read : expectedTable (imageFromBytes b.input) = .found t xs) :
    Watch b e t xs q pos (field b.input pos 8) := by
  refine ⟨ready.fits, ready.disjoint, ?_, fieldBound _ _ _, ready.away t xs read⟩
  rw [Store.read_frame _ _ _ _ ready.prior, Mixed.restoreField _ _ _ ready.fits,
    readBytes _ _ _ ready.fits]
  rfl

def success (r : Edit.Report) : Bool :=
  match r.1 with
  | .Ok _ => true
  | .Err _ => false

private theorem successEq (r : Edit.Report) : success r ↔ accepted r := by
  unfold success accepted
  cases r.1 <;> simp

def replace (hint : Std.U64) (b : Snapshot) (e : Request) (pos : Nat) : Result Output := do
  let pass ← Replay.run b [e]
  if pass.1.head?.any success then
    ok (some (project pass.2 pos), hint)
  else
    ok (none, hint)

def planPatch (q hint : Nat) (b : Snapshot) (e : Request) (r : Published.Reference) : Plan :=
  let candidate := (readIncremental (tableBytes b)).bind fun xs =>
    if grant b e xs then some (Published.patch q (gone e) (rows e) r) else none
  (candidate, hint)

private theorem reopen (b : Snapshot) (link : linked b) :
    let old := readWire 8 false (tableBytes b)
    (readIncremental (tableBytes b) = none ∧
      ∃ msg, expectedTable (imageFromBytes b.input) = .malformed msg) ∨
    (readIncremental (tableBytes b) = some old ∧
      ∃ t, expectedTable (imageFromBytes b.input) = .found t old) := by
  obtain ⟨t, a, n, s, tags, bytes, same⟩ := link
  simp only [expectedTable, tags, bytes, Option.bind_some, same, incrementalSpec]
  split <;> simp

theorem patchAttempt (hint : Std.U64) (b : Snapshot) (e : Request) (q pos : Nat)
    (r : Published.Reference) (ready : Ready b e q pos)
    (h : Published.Agrees 8 false q (project b pos) r) :
    replace hint b e pos ⦃ out => Checks .Eight false q out (planPatch q hint.val b e r) ⦄ := by
  have actual := (replayEdits b [e] ready.openFile ready.admissible).1
  have step : replace hint b e pos =
      ok (if success (predictOne b e) then some (project (nextImage b e) pos) else none, hint) := by
    simp only [replace, actual, Replay.forecast, bind_ok, List.head?_cons, Option.any_some, nextImage]
    by_cases done : success (predictOne b e) <;> simp [done]
  rw [step, WP.spec_ok]
  rcases reopen b ready.located with ⟨failed, msg, bad⟩ | ⟨read, t, found⟩
  · have refused := mt (successEq _).mp (unreadable b e msg bad).1
    simp only [planPatch, failed, Option.bind_none, refused]
    exact declined _ _ _ _ _ rfl
  have same := publicationResult b e t _ found q pos _ (watch b e q pos ready _ _ found) ready.admissible
  have ok := (successEq (predictOne b e)).trans same.1
  have gate := grantEq b e (readWire 8 false (tableBytes b)) (fun x hx => (h.addresses x hx).2)
  by_cases allowed : canPublish b e (readWire 8 false (tableBytes b))
  · obtain ⟨table, word⟩ := same.2.2 allowed
    simp only [planPatch, read, Option.bind_some, gate.mpr allowed, ok.mpr allowed, ite_true]
    exact committed _ _ _ _ _ rfl _ _ (patchProjection b e q pos r h t found allowed.1 table word)
  · simp only [planPatch, read, Option.bind_some, mt gate.mp allowed, mt ok.mp allowed]
    exact declined _ _ _ _ _ rfl

#print axioms patchAttempt
end Relr.Extracted.Attempts
