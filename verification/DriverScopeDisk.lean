import DriverUnifiedScope
import DriverDomainOpen

/-! The stripped GNU pair with an arbitrary surrounding disk. The two
known bits and two byte arrays suffice even if canonical names change. -/
namespace LinkReference.Equivalence.DriverScopeDisk
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample
open DriverUnifiedScope (InputKind classify snapshot recognized)
open DriverRouteEvidence.Witness (args j1 src o1 flag stateOf job_ plugged given)
open LinkShared (second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def first : InputKind → ByteArray
  | .caller => PC.first
  | .repeated => second
  | .renamed => MissingPair.first

structure Reads (d : Files) (k : InputKind) : Prop where
  knownA : d.known "a.o" = true
  knownB : d.known "b.o" = true
  readA : d.read "a.o" = some (first k)
  readB : d.read "b.o" = some second

def Scope (d : Files) (xs : List String) : Prop :=
  xs = argv true ["a.o","b.o"] ∧ ∃ k, Reads d k

variable {d : Files} {k : InputKind} {xs : List String}

theorem original (k : InputKind) : Reads (snapshot k) k := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem includes (h : DriverUnifiedScope.Scope d xs) : Scope d xs := by
  have eq := (DriverUnifiedScope.partition h (classify d)).mp rfl
  exact ⟨h.1,_,eq.symm ▸ original (classify d)⟩

theorem Reads.kind (h : Reads d k) : classify d = k := by
  apply Eq.trans _ (recognized k)
  unfold classify
  rw [h.readA,(original k).readA]

theorem partition (h : Scope d xs) (k : InputKind) : classify d = k ↔ Reads d k := by
  obtain ⟨_,i,hi⟩ := h
  rw [hi.kind]
  exact ⟨fun e => e ▸ hi,fun r => hi.kind.symm.trans r.kind⟩

/-- Overlay just the two inputs. Even a populated output path is allowed. -/
def overlay (base : Files) (k : InputKind) : Files where
  read p := if p = "a.o" then some (first k) else if p = "b.o" then some second else base.read p
  known p := p == "a.o" || p == "b.o" || base.known p
  canonical := base.canonical

theorem overlayReads (base : Files) (k : InputKind) : Reads (overlay base k) k :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem nonempty (k : InputKind) (bytes : ByteArray) :
    ∃ fs : Files, Scope fs args ∧ classify fs = k ∧ fs.known "out" = true ∧
      fs.read "out" = some bytes ∧ ¬ DriverUnifiedScope.Scope fs args := by
  let fs := overlay {read := fun _ => some bytes} k
  have h : Reads fs k := overlayReads _ k
  refine ⟨fs,⟨rfl,k,h⟩,h.kind,rfl,rfl,?_⟩
  intro old
  have eq := (DriverUnifiedScope.partition old k).mp h.kind
  have absent : (snapshot k).read "out" = none := by cases k <;> rfl
  rw [← eq] at absent
  cases absent

theorem Reads.domain (h : Reads d k) : Domain d args := by
  have small : regular (first k) = true := by
    cases k
    · exact caller
    · exact callee
    · exact MissingPair.regularFirst
  refine ⟨true,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,h.knownA,_,h.readA,small⟩
  · exact ⟨by decide +kernel,by decide +kernel,h.knownB,_,h.readB,callee⟩

theorem raw (h : Scope d xs) : Domain d xs := by
  obtain ⟨rfl,_,reads⟩ := h
  exact reads.domain

structure Front (d : Files) : Prop where
  takes : go (System.takes j1) d = .ok true
  source : go j1.read d = .ok (src,none)
  target : go (System.target src) d = .ok .x86
  settings : go (System.settings (System.yielding j1) .x86 none) d = .ok o1

/-- Use snapshot monotonicity only for successful prefix computations.
The record knows nothing about any other path. -/
theorem Reads.front (h : Reads d k) : Front d := by
  let record := fun name => {snapshot k with
    known := fun p => p == "a.o" || p == "b.o", canonical := name}
  have within : (record d.canonical).Within d := by
    intro p hp
    change (p == "a.o" || p == "b.o") = true at hp
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp with rfl | rfl
    · exact ⟨h.knownA,h.readA.trans (original k).readA.symm,rfl⟩
    · exact ⟨h.knownB,h.readB.trans (original k).readB.symm,rfl⟩
  have transfer {α} {x : Snapshot α} {v}
      (ok : (fun name => x.run (record name)) = fun _ => .ok v) : x.run d = .ok v :=
    x.steady within (congrFun ok d.canonical)
  have read : (j1.read : Snapshot _).run d = .ok (src,none) := by
    apply transfer; unfold record; cases k <;> kernel_rfl
  have arch : (System.target src : Snapshot _).run d = .ok .x86 := by
    apply transfer; unfold record; cases k <;> kernel_rfl
  have settings : (System.settings (System.yielding j1) .x86 none : Snapshot _).run =
      fun _ => .ok o1 := by kernel_rfl
  refine ⟨?_,(go_is _ _).trans read,(go_is _ _).trans arch,(go_is _ _).trans (congrFun settings d)⟩
  rw [go_is]
  unfold System.takes
  split
  · exact System.snap_ok.mpr ⟨_,read,System.snap_ok.mpr ⟨_,arch,rfl⟩⟩
  · rename_i no
    exact absurd rfl no

theorem parsed (fs : Files) : (inv.interpret args : Snapshot _).run fs = .ok stateOf := by
  have parse := DriverStripParity.parsed (strip := true) (paths := ["a.o","b.o"]) pc
  rw [show args = argv true ["a.o","b.o"] from rfl,parse]
  rfl

theorem Reads.hands (h : Reads d k) : HandsFor inv d args j1 := by
  rw [← job_]
  exact .intro (words := args) (by rw [expansion h.domain]; rfl) plugged
    (s := stateOf) (parsed d) given (by kernel_rfl)
    ((gnuMatches h.domain _).mpr (by kernel_rfl))
    (.inr (by rw [job_]; exact (go_is _ _).symm.trans h.front.takes))

noncomputable def objectA : InputKind → SystemLink.ObjectFile
  | .caller => PC.a
  | .repeated => Clash.a
  | .renamed => MissingPair.a

noncomputable def inputs (k : InputKind) : List SystemLink.Input :=
  [.object (objectA k),.object SystemExample.b]

open DriverDomainOpen in
theorem Reads.gather (h : Reads d k) : go (System.gathered j1 src o1) d = .ok (inputs k) := by
  let entries : List Entry := [("a.o",flag 0),("b.o",flag 1)]
  let r : System.Reader := ⟨j1.finish,o1⟩
  have named : src.files = arguments entries := DriverRouteEvidence.Witness.named
  have direct : ∀ p ∈ entries.map Prod.fst, Direct d p :=
    directOfDomain (strip := true) h.domain
  have a : edit d r "a.o" = .ok (objectA k) := by
    rw [edit,h.readA]
    cases k
    · exact PC.edit_a
    · exact Clash.edit_a
    · exact MissingPair.edit_a
  have b : edit d r "b.o" = .ok SystemExample.b := by rw [edit,h.readB]; exact PC.edit_b
  rw [go_is,gathered j1 src o1 (by kernel_rfl) (by kernel_rfl) named direct]
  change (List.mapM (edit d r) ["a.o","b.o"]).map _ = _
  simp only [List.mapM_cons,a,b]
  rfl

theorem Reads.opened (h : Reads d k) : go (System.opened j1) d = .ok (src,o1,inputs k) := by
  unfold System.opened
  simp only [go_bind,h.front.source,ok_bind,h.front.target,h.front.settings,h.gather]
  simp only [go_is]
  cases k <;> rfl

theorem opened (h : Scope d xs) : HandsFor inv d xs j1 ∧
    (System.opened j1 : Snapshot _).run d = .ok (src,o1,inputs (classify d)) := by
  obtain ⟨rfl,_,reads⟩ := h
  rw [reads.kind]
  exact ⟨reads.hands,(go_is _ _).symm.trans reads.opened⟩

#print axioms nonempty
#print axioms raw
#print axioms opened
end LinkReference.Equivalence.DriverScopeDisk
