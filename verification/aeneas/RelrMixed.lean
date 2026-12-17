import RelrRelaOpen

/-! Mixed RELR/RELA histories. Every attempt reopens the current file.
All failures leave the snapshot unchanged and the next attempt still runs. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Edit Reader Replay

namespace Mixed

def predictStep (b : Snapshot) : Admission → Attempt
  | .invalidElf => .invalidElf
  | .rejectedPlan => .rejectedPlan
  | .ready e => predictOne b e

noncomputable def step (b : Snapshot) (u : Update) : Result (Attempt × Snapshot) := do
  let check ← inspect b.packed.input u
  match check with
  | .invalidElf => ok (.invalidElf, b)
  | .rejectedPlan => ok (.rejectedPlan, b)
  | .ready e => edit b e

/-- The existing decode budget suffices to check a truncated segment.
The layout certificate is needed only after the extracted readers accept. -/
def Ready (b : Snapshot) : Prop :=
  let s := b.packed.input
  HeaderOK s → RustDecode.peak (s.val.length / 8) ≤ Std.Usize.max ∧
    (ProgramOK s → ScanRoom (programs s)) ∧
    (OpenOK s → ReaderSpec.Safe s.val.length (file s))

theorem readyOf (b : Snapshot) (h : Replay.Ready b.packed) : Ready b :=
  fun _ =>
    let ready := checkpointReady _ h.1 h.2
    ⟨h.2, fun _ => scanRoomOf _ _ ready.small ready.dyn, fun _ => h.1⟩

def StepBounds (b : Snapshot) : Admission → Prop
  | .ready e => EditBounds b e
  | _ => True

theorem stepEq (b : Snapshot) (u : Update) (h : Ready b)
    (limits : StepBounds b (preflight b.packed.input u)) :
    let r := predictStep b (preflight b.packed.input u)
    step b u = ok (r, advance b r) ∧ Ready (advance b r) := by
  have space (ok : HeaderOK b.packed.input) : b.packed.input.val.length + 8 ≤ Std.Usize.max := by
    have bound := (h ok).1
    have header := ok.2.1
    unfold RustDecode.peak at bound
    split at bound <;> omega
  simp only [step, inspectEq _ _ space (fun valid => (h valid).2.1), bind_ok]
  cases status : preflight b.packed.input u with
  | invalidElf | rejectedPlan => exact ⟨rfl, h⟩
  | ready e =>
    rw [status] at limits
    change EditBounds b e at limits
    obtain ⟨valid, plt⟩ := admitted _ _ _ status
    have start : Replay.Ready b.packed := ⟨(h valid.1).2.2 valid, (h valid.1).1⟩
    exact ⟨editEq b e start limits (plt (by have := start.1.small; omega)),
      readyOf _ (nextReady b _ start limits.2.2.2)⟩

#print axioms stepEq

noncomputable def run : Snapshot → List Update → Result (List Attempt × Snapshot)
  | b, [] => ok ([], b)
  | b, u :: es => do
    let result ← step b u
    let later ← run result.2 es
    ok (result.1 :: later.1, later.2)

def forecast : Snapshot → List Update → List Attempt × Snapshot
  | b, [] => ([], b)
  | b, u :: es =>
    let r := predictStep b (preflight b.packed.input u)
    let later := forecast (advance b r) es
    (r :: later.1, later.2)

def Admissible : Snapshot → List Update → Prop
  | _, [] => True
  | b, u :: es =>
    let check := preflight b.packed.input u
    StepBounds b check ∧ Admissible (advance b (predictStep b check)) es

theorem replay (b : Snapshot) (es : List Update) (start : Ready b)
    (admitEdits : Admissible b es) :
    run b es = ok (forecast b es) ∧ Ready (forecast b es).2 := by
  induction es generalizing b with
  | nil => exact ⟨rfl, start⟩
  | cons u es ih =>
    obtain ⟨limits, rest⟩ := admitEdits
    obtain ⟨here, next⟩ := stepEq b u start limits
    obtain ⟨later, final⟩ := ih _ next rest
    exact ⟨by simp only [run, here, bind_ok, later, forecast], final⟩

namespace PltTests

-- Two sections share a name. The first has one nonlocal descriptor,
-- one matching descriptor and five trailing bytes. The second is valid.
private def input : Bytes :=
  let header := [127,69,76,70,2,1] ++ octets 34 0 ++ octets 8 160 ++ octets 10 0 ++
    octets 2 64 ++ octets 2 4 ++ octets 2 1
  let names := [0,46,114,101,108,97,46,112,108,116,0] ++ octets 5 0
  let desc := fun sym => octets 8 32 ++ octets 4 1031 ++ octets 4 sym ++ octets 8 1
  let payload := desc 1 ++ desc 0 ++ desc 0 ++ octets 8 0
  let record := Changes.DirectoryTests.record
  let directory := record 0 0 0 0 0 ++ record 0 3 64 11 0 ++
    record 1 4 80 53 0 ++ record 1 4 128 24 0
  let data := (header ++ names ++ payload ++ directory).map (scalar (ty := .U8))
  if h : data.length ≤ Std.Usize.max then Slice.from data h else Slice.from [] (by scalar_tac)

private def table (q : Queue) :=
  lazyRows ((Directory.expected (save input q)).bind (·.plt))

private def extent (q : Queue) := (table q).map fun (p,rs) => (p,rs.length)

private def edit (q : Queue) :=
  (Changes.retell .Aarch64 (table q) [⟨32#u64, .Pair, .Existing 7#u64⟩] ([], [])).map Prod.snd

#guard extent [] == some (80,2)
#guard edit [] == some [(120, [7,0,0,0,0,0,0,0])]
-- Clearing the first descriptor's symbol makes it the first match.
#guard edit [(80+12,[0])] == some [(96, [7,0,0,0,0,0,0,0])]
-- Header 2 starts at 288. Move it, truncate its last complete record, or hide its name.
#guard edit [(288+24,[128])] == some [(144, [7,0,0,0,0,0,0,0])]
#guard (edit [(288+32,[47])]).isNone
#guard edit [(288,[0])] == some [(144, [7,0,0,0,0,0,0,0])]
#guard (table [(65,[0])]).isNone
-- Neither an unreadable range nor SHT_NOBITS falls through to the duplicate.
#guard extent [(288+24,octets 8 (2^64-1))] == some (2^64-1,0)
#guard extent [(288+4,[8])] == some (80,0)

end PltTests

end Mixed

#print axioms Mixed.replay
end Relr.Extracted
