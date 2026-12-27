import DriverOpenPair

namespace LinkReference.Equivalence.DriverOpenPair
open CoreLink DriverGnuDomain DriverPositiveExample
open DriverRouteEvidence.Witness (args src j1 o1)
open LinkShared (second)
open LinkShared.Run (two_is two_size)
open SystemExample (b)

/-- Execute the raw invocation up to the direct openInputs call. -/
def readInputs (argv : List String) : Snapshot (List SystemLink.Input) := do
  let j := (← inv.interpret argv).job
  let (s,text) ← j.read
  let o ← System.settings (System.yielding j) (← System.target s) text
  System.openInputs ⟨j.finish,o⟩ s.files

private theorem runBind {α β} (d : Files) (x : Snapshot α) (f : α → Snapshot β) :
    (x >>= f).run d = (x.run d).bind fun v => (f v).run d := rfl

private theorem runOk {α β} {d : Files} {x : Snapshot α} {v : α}
    (ok : x.run d = .ok v) (f : α → Snapshot β) :
    (x >>= f).run d = (f v).run d := by
  rw [runBind,ok]
  rfl

theorem Batch.run {d : Files} (h : Batch d) :
    (readInputs args).run d = .ok [.object PC.a,.object b] := by
  unfold readInputs
  simp only [runOk h.parsed,h.job,runOk h.source,runOk h.target,runOk h.settings]
  exact (congrArg (fun r => (System.openInputs r src.files : Snapshot _).run d)
    (show (⟨j1.finish,o1⟩ : System.Reader) = reader from rfl)).trans h.opened

theorem ordered : (readInputs args).run PC.files = .ok [.object PC.a,.object b] ∧
    (readInputs args).run PC.files ≠ .ok [.object b,.object PC.a] := by
  refine ⟨positive.run,fun wrong => ?_⟩
  have same := SystemLink.Input.object.inj
    (List.cons.inj (Except.ok.inj (positive.run.symm.trans wrong))).1
  exact (by decide : "a.o" ≠ "b.o") (congrArg SystemLink.ObjectFile.path same)

/-- Keep both names and a regular object at each, but replace the caller
with a second copy of the provider. The exact positive batch is lost. -/
def replaced : Files where
  read p := if p = "a.o" then some second else if p = "b.o" then some second else none

theorem changed : Domain replaced args ∧
    (System.openInputs reader src.files : Snapshot _).run replaced ≠ .ok PC.inputs := by
  have member : Domain replaced args := pair callee
  refine ⟨member,fun ok => ?_⟩
  have same : some second = some PC.first := ((exactReads member).mp ok).readA
  have sizes := congrArg ByteArray.size (Option.some.inj same)
  rw [← two_is,← PC.one_is,two_size,PC.one_size] at sizes
  exact (by decide : 536 ≠ 760) sizes

#print axioms ordered
#print axioms changed
end LinkReference.Equivalence.DriverOpenPair
