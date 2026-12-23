import LinkHistoryFrameAgreement
import LinkHistoryStores
import LinkReferenceAArch64Relax
import LinkReferenceRiscV
import LinkFinishStage

/-! Direct static commands with section GC and default relaxations.
A failed edit must preserve the preceding publication. A successful fast
edit supplies stores, never the output, to the comparison. The repaired
file comes from the command, which adds symbols and other unloaded parts to
the linked image. -/
namespace LinkHistoryFrames
open LinkObjects LinkObjects.Observed LinkReference Relr.Elf

structure Request where
  objects : List ByteArray
  gc : Bool

def prepare (r : Request) : ResultOf Arch.InputPlan := do
  let first :: _ := r.objects | throw "missing architecture inputs"
  let arch ← match number first 18 2 with
    | 183 => pure AArch64.Relax.backend
    | 243 => RiscV.choose r.objects true
    | _ => throw "unsupported frame history machine"
  Arch.prepare arch r.objects r.gc {}

def fresh (r : Request) := (prepare r).bind Arch.InputPlan.link

inductive Edit where
  | publish (req : Request) (kind : Kind) (plan : Plan) (file repaired : ByteArray)
  | refused (req : Request) (unchanged : ByteArray)

def advance (old : Option ByteArray) : Edit → Option ByteArray
  | .publish _ _ _ file _ => some file
  | .refused .. => old

def check (old : Option ByteArray) : Edit → ResultOf Unit
  | .publish r k plan file repaired => do
    let p ← prepare r
    let out ← plan.apply old k
    let s ← compare p out
    need (LinkFinish.extended s.fresh repaired) "different sparse frame link"
    need (decide (out.data = file.data)) "different frame publication"
  | .refused r b => do
    match fresh r with
    | .ok _ => throw "unmatched frame rejection"
    | .error _ =>
      let some prev := old | throw "missing rejected predecessor"
      need (decide (prev.data = b.data)) "frame failure lost previous output"

def replay : Option ByteArray → List Edit → ResultOf (Option ByteArray)
  | old, [] => .ok old
  | old, x :: xs => do
    check old x
    replay (advance old x) xs

inductive Verified (old : Option ByteArray) : Edit → Prop where
  | publish {r k plan file repaired p s} (input : prepare r = .ok p)
      (writes : Produced old k plan file) (ok : Agreement p file s)
      (same : LinkFinish.Extends s.fresh repaired) : Verified old (.publish r k plan file repaired)
  | refused {r b msg} (prior : old = some b) (failed : fresh r = .error msg) :
      Verified old (.refused r b)

private theorem eq_bytes {x y : ByteArray} {msg u}
    (ok : need (decide (x.data = y.data)) msg = .ok u) : x = y :=
  congrArg ByteArray.mk (of_decide_eq_true (LinkObjects.checked ok))

theorem checked_edit {old x u} (ok : check old x = .ok u) : Verified old x := by
  cases x with
  | publish r k plan file repaired =>
    obtain ⟨p,input,more⟩ := bind_read ok
    obtain ⟨out,wrote,more⟩ := bind_read more
    obtain ⟨s,compared,more⟩ := bind_read more
    obtain ⟨_,refeq,posted⟩ := bind_read more
    cases eq_bytes posted
    exact .publish input (produced wrote) (sound compared) (LinkFinish.extended_sound (LinkObjects.checked refeq))
  | refused r b =>
    simp only [check] at ok
    split at ok
    · contradiction
    · rename_i msg failed
      cases old with
      | none => contradiction
      | some prior =>
        cases eq_bytes ok
        exact .refused rfl failed

theorem at_edit {old final pre post x} (h : replay old (pre ++ x :: post) = .ok final) :
    Verified (pre.foldl advance old) x := by
  induction pre generalizing old with
  | nil => exact checked_edit (bind_read h).choose_spec.1
  | cons a pre ih =>
    obtain ⟨_,_,tail⟩ := bind_read h
    exact ih tail

end LinkHistoryFrames
