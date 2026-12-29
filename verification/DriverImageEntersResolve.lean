import DriverWinnerGateRows
import DriverPositiveExampleCommand
import DriverEntryPair

/-! The stripped pair's entry in the published shard order. A global ID
is not a SystemLink key. In particular the provider can get ID zero. -/
namespace DriverImageEnters
open LinkReference.Equivalence DriverPositiveExample DriverWinnerGate
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

attribute [local cbv_opaque] LinkReference.System.named

open LinkReference CoreLink LinkEvaluate in
open DriverRouteEvidence.Witness (args stateOf job_ plugged words given) in

/-- Select the command's program without evaluating the output stages. -/
theorem command : AsksSystemFor (.driver "ld.bfd") PC.files args PC.program := by
  have parsed : (Invocation.interpret (.driver "ld.bfd") args : Snapshot _).run PC.files =
      .ok stateOf := by kernel_rfl
  have hands : HandsFor (.driver "ld.bfd") PC.files args stateOf.job :=
    .intro (words := words) (by kernel_rfl) plugged parsed given (by kernel_rfl)
      ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))
      (.inr (by rw [job_]; kernel_rfl))
  rw [job_] at hands
  exact .intro hands ((go_is _ _).symm.trans PC.opens) ((go_is _ _).symm.trans PC.programs)
    PC.covers PC.within

private theorem startRow : DriverEntryPair.Start PC.program 0 0 1 1 0 := by
  refine ⟨by kernel_rfl,by decide_cbv,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_,
    by kernel_rfl,by kernel_rfl⟩
  unfold DriverEntrySymbol.Strong
  decide +kernel

/-- Growth changes the atoms only. Recompute the entry facts from the
command's selection, without evaluating a reference image or layout. -/
theorem selected (extra : List SystemLink.Meaning.Section) :
    DriverEntryPair.Start (PC.program.grown extra) 0 0 1 1 0 := by
  exact ⟨startRow.entry,startRow.lookup,startRow.global,startRow.name,startRow.owner,
    startRow.strong,startRow.location,startRow.value⟩

/-- Read the actual caller/provider symbol arrays with the ordered
scatter slices. The only two names have different lengths. -/
noncomputable def published (route : String → Nat) (h : String → UInt64) : Index :=
  collect walkShard fun s =>
    (readRows h (fun _ _ => true) 0 [PC.a.symbols,SystemExample.b.symbols]
      (DriverShardPrep.expected route s)).getD []

def find (cs : Index) (h : String → UInt64) (name : String) :=
  cs.findIdx? fun c => decide (c.key = ⟨name.toUTF8.size,h name⟩)

theorem published_eq {route : String → Nat} (h : String → UInt64)
    (left : route "_start" < 16) (right : route "f" < 16) :
    published route h = result (route "_start") (route "f") h := by
  obtain ⟨walk,table⟩ := indices left right h
  simp only [published,decoded,Option.getD_some]
  exact walk.trans table

theorem winner {route : String → Nat} (h : String → UInt64)
    (left : route "_start" < 16) (right : route "f" < 16) :
    let cs := published route h
    let id := if route "_start" ≤ route "f" then 0 else 1
    find cs h "_start" = some id ∧ cs[id]?.bind Cell.winner = some (0,1) := by
  rw [published_eq h left right]
  unfold result
  split <;> exact ⟨by simp [find,entry,start,target,useF,List.findIdx?_cons,
    show "_start".utf8ByteSize = 6 by decide],rfl⟩

/-- The section-defined, non-Thumb branch of finish. A missing lookup
or an unassigned value cannot justify taking this path. -/
structure Resolution where
  lookup : String → Option Nat
  origin : Nat → Option Position
  values : Nat → Option UInt64

def Resolution.entry (r : Resolution) (name : String) : Option UInt64 := do
  let i ← r.lookup name
  let _ ← r.origin i
  r.values i

/-- Observations owed by lookup_idx, the post-bind definition and the
global value writer. Only the caller's placed symbol uses the last law. -/
structure Bound (r : Resolution) (route : String → Nat) (h : String → UInt64)
    (addr : UInt64) : Prop where
  left : route "_start" < 16
  right : route "f" < 16
  lookup : r.lookup "_start" = find (published route h) h "_start"
  origin : ∀ i, r.origin i = (published route h)[i]?.bind Cell.winner
  value : ∀ i, r.origin i = some (0,1) → r.values i = some addr

theorem Bound.resolved {r route h addr} (bound : Bound r route h addr)
    (extra : List SystemLink.Meaning.Section) :
    r.entry ((PC.program.grown extra).options.entry.getD "_start") = some addr := by
  obtain ⟨found,win⟩ := winner h bound.left bound.right
  have owner := (bound.origin _).trans win
  rw [(selected extra).entry,Resolution.entry,bound.lookup,found]
  simp [owner,bound.value _ owner]

#print axioms command
#print axioms selected
#print axioms winner
#print axioms Bound.resolved
end DriverImageEnters
