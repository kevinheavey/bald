import LinkPatchReceipt
import LinkPatchGroupedProofs

/-! A mixed receipt contains both the per-operation headers and the
flat queue from before the first native write. Check the Rust events,
the installation, rollback and cache keys against the reconstructed
operations, then replay independent split stores from the predecessor. -/
namespace LinkPatch.Grouped
open Relr Relr.Store Relr.Elf LinkObjects Partition

def pureWindows (ps : List Packet) := ps.all (fun p => !p.header.selective)

def details (threads : Nat) (ps : List Packet) : Receipt.Details :=
  let flat := ps.flatMap Packet.copies
  let uniform := pureWindows ps
  ⟨flat.length,ps.length,uniform,uniform && eligible true threads true flat,ps.flatMap dirty⟩

def expected (threads : Nat) (ops : List Mixed.Operation) : Receipt.Details :=
  let uniform := Mixed.pureWindows ops
  ⟨((ops.map pack).flatMap Packet.copies).length,ops.length,uniform,
    uniform && eligible true threads true (Mixed.sections ops),Mixed.dirty ops⟩

theorem pure (ops : List Mixed.Operation) :
    pureWindows (ops.map pack) = Mixed.pureWindows ops := by
  simp [pureWindows,Mixed.pureWindows,Function.comp_def,pack]

theorem windows {ops : List Mixed.Operation} (all : Mixed.pureWindows ops) :
    (ops.map pack).flatMap Packet.copies = Mixed.sections ops := by
  induction ops with
  | nil => rfl
  | cons x xs ih =>
    simp only [Mixed.pureWindows,List.all_cons,Bool.and_eq_true,Option.isNone_iff_eq_none] at all
    rw [List.map_cons,List.flatMap_cons,ih all.2]
    simp [Mixed.sections,pack,all.1]

theorem combined (threads : Nat) (ops : List Mixed.Operation) :
    details threads (ops.map pack) = expected threads ops := by
  have ranges : (ops.map pack).flatMap dirty = Mixed.dirty ops := by
    simp only [List.flatMap_def,List.map_map,Mixed.dirty]
    have eq : dirty ∘ pack = Mixed.Operation.dirty := funext recorded
    rw [eq]
  simp only [details,expected,pure,ranges,List.length_map]
  cases uniform : Mixed.pureWindows ops with
  | true => rw [windows uniform]
  | false => rfl

def replay (t : Receipt.Trial) (id : String) (threads : Nat) (old new prior : ByteArray)
    (forecast observed : Capture) (r : Receipt.Record) : Except String Unit := do
  let ps ← read old.size observed
  let before ← read old.size forecast
  need (same ps before) "different grouped operations"
  Receipt.checkFor t id old new prior (details threads ps) r
  let result ← Parallel.run old observed.data
  need (new == result) "wrong patch forecast"

variable {old prior new : ByteArray} {before now : List ByteArray}
    {p : Predict.Prediction} {hashed : Bool} {t : Receipt.Trial} {id : String}
    {threads : Nat} {r : Receipt.Record} {forecast observed : Capture}

theorem replayed (made : Predict.predict old before now hashed = .ok p)
    (issued : verify old.size (Mixed.forecast old p) forecast = .ok ())
    (ok : replay t id threads old new prior forecast observed r = .ok ()) :
    new = p.out ∧ ∃ xs : List Mixed.Operation, xs.Perm (Mixed.forecast old p) ∧
      read old.size observed = .ok (xs.map pack) ∧
      Receipt.Agrees t id old p.out prior (expected threads xs) r := by
  obtain ⟨ps,loaded,ok⟩ := bind_read ok
  obtain ⟨qs,reported,ok⟩ := bind_read ok
  obtain ⟨_,eq,ok⟩ := bind_read ok
  obtain ⟨_,check,ok⟩ := bind_read ok
  obtain ⟨out,ran,correct⟩ := bind_read ok
  obtain ⟨xs,perm,rfl⟩ := matched issued reported (LinkObjects.checked eq)
  have h := (eq_of_beq (LinkObjects.checked correct)).trans (applied made perm (flat loaded).2 ran)
  subst new
  rw [combined] at check
  exact ⟨rfl,xs,perm,loaded,Receipt.agreed check⟩

end LinkPatch.Grouped
