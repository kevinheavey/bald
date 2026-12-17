import RelrSave

/-! Reopen the current bytes on every attempt. Only the forecast is used
to check the arithmetic and write ranges of later requests. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
namespace Replay
open decode Edit Reader RustDecode

structure Snapshot where
  input : Bytes
  layout : State

structure Request where
  G : Type
  gn : GoneFn G
  g : G
  gone : Std.U64 → Bool
  correct : ∀ x, gn.call g x = ok (gone x)
  rows : Slice Rela
  kind : Std.U32
  asked : Bool
  prior : Writes

def predictOne (b : Snapshot) (e : Request) : Report :=
  let img := imageFromBytes b.input
  Edit.forecast img b.layout e.gone e.rows e.kind e.asked (queue e.prior) (expectedTable img)

def advance (b : Snapshot) (r : Report) : Snapshot :=
  match r.1 with
  | .Err _ => b
  | .Ok _ => ⟨save b.input r.2.2, r.2.1⟩

def run : Snapshot → List Request → Result (List Report × Snapshot)
  | b, [] => ok ([], b)
  | b, e :: es => do
    let opened ← reopen b.input
    match opened with
    | none => fail .panic
    | some img =>
      let out ← decode.rewrite e.gn img b.layout e.g e.rows e.kind e.asked e.prior
      let r := report out
      let (later, last) ← run (advance b r) es
      ok (r :: later, last)

def forecast : Snapshot → List Request → List Report × Snapshot
  | b, [] => ([], b)
  | b, e :: es =>
    let r := predictOne b e
    let later := forecast (advance b r) es
    (r :: later.1, later.2)

def Admissible : Snapshot → List Request → Prop
  | _, [] => True
  | b, e :: es =>
    let r := predictOne b e
    AreaRoom b.layout ∧
    (∀ slots xs, ReaderSpec.table b.input.val.length (file b.input) = .found slots xs →
      EditRoom slots xs.length e.rows.val.length e.prior.bytes.val.length) ∧
    (∀ pair, r.1 = .Ok pair → Allowed b.input r.2.2) ∧
    Admissible (advance b r) es

def Ready (b : Snapshot) : Prop :=
  ReaderSpec.Safe b.input.val.length (file b.input) ∧ peak (b.input.val.length / 8) ≤ Std.Usize.max

private theorem nextReady (b : Snapshot) (r : Report) (h : Ready b)
    (bounds : ∀ pair, r.1 = .Ok pair → Allowed b.input r.2.2) : Ready (advance b r) := by
  unfold advance
  split
  · exact h
  · rename_i pair ok
    exact ⟨preserved b.input _ h.1 (bounds pair ok), by simpa using h.2⟩

end Replay
open Replay

/-- The model store applies the exact queue on success and leaves the file
and reservations alone on failure. No assumption of future decode success. -/
theorem replayEdits (b : Snapshot) (es : List Request) (start : Replay.Ready b)
    (admitEdits : Admissible b es) :
    run b es = ok (Replay.forecast b es) ∧ Replay.Ready (Replay.forecast b es).2 := by
  induction es generalizing b with
  | nil => exact ⟨rfl, start⟩
  | cons e es ih =>
    obtain ⟨areas, room, bounds, rest⟩ := admitEdits
    obtain ⟨_, opened, image, rfl, edit⟩ := Edit.returned
      (rewriteFile e.gn e.g e.gone e.correct b.input start.1 start.2 b.layout
        areas e.rows e.kind e.asked e.prior room)
    obtain ⟨out, executed, eq⟩ := Edit.returned edit
    change Edit.report out = predictOne b e at eq
    obtain ⟨later, final⟩ := ih _ (Replay.nextReady b _ start bounds) rest
    refine ⟨?_, final⟩
    simp [run, opened, executed, eq, later, Replay.forecast]
    cases Replay.forecast (advance b (predictOne b e)) es; rfl

#print axioms replayEdits
end Relr.Extracted
