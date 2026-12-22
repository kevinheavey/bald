import LinkPatchDecision

/-! Construct a write program from placed sections, including hashed
sections mixed with output comparisons. A hash hit is only a hint.
Check the gaps against the actual predecessor before trusting a skip. -/
namespace LinkPatch.Selection
open Relr Relr.Store Relr.Elf Decision

inductive Policy where
  | output
  | hashed (hit : Bool)
  deriving DecidableEq

structure Body where
  source : Source
  policy : Policy

def Body.copy (b : Body) := b.source.copy

def choose (old : File) (b : Body) : Choice :=
  match b.policy with
  | .output => decideFor old b.source
  | .hashed true => .unchanged
  | .hashed false => .window

def validHit (old : File) (b : Body) : Bool :=
  b.policy != .hashed true || (LinkDelta.changed old b.copy.writes).isEmpty

def requests (old : File) (bs : List Body) :=
  bs.flatMap fun b => (choose old b).writes b.copy

def allCopies (bs : List Body) := (bs.map Body.copy).flatMap Copy.writes

def ready (old : ByteArray) (bs : List Body) :=
  Parallel.prepare old.size (bs.map Body.copy) && bs.all (validHit (bytes old))

private theorem body {old : File} {b : Body} (ok : validHit old b) :
    let ws := (choose old b).writes b.copy
    ws.Sublist b.copy.writes ∧ LinkDelta.changed old ws = LinkDelta.changed old b.copy.writes := by
  cases h : b.policy with
  | output =>
    simpa [choose,h,select,full,Body.copy] using trimmed old [b.source]
  | hashed hit =>
    cases hit
    · simp [choose,h,Choice.writes]
    · simp [validHit,h] at ok
      exact ⟨by simp [choose,h,Choice.writes],by simp only [choose,h,Choice.writes,ok]; rfl⟩

theorem trimmed {old : File} {bs : List Body} (ok : bs.all (validHit old)) :
    (requests old bs).Sublist (allCopies bs) ∧
    LinkDelta.changed old (requests old bs) = LinkDelta.changed old (allCopies bs) := by
  induction bs with
  | nil => exact ⟨.refl _,rfl⟩
  | cons b bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have first := body ok.1
    have tail := ih ok.2
    simp only [requests,allCopies,List.map_cons,List.flatMap_cons]
    refine ⟨first.1.append tail.1,?_⟩
    simp only [LinkDelta.changed,List.filter_append]
    exact congr (congrArg List.append first.2) tail.2

variable {old : ByteArray} {bs : List Body}

theorem safe (ok : ready old bs) :
    (requests (bytes old) bs).Pairwise LinkDelta.Apart ∧
    LinkDelta.Fits old.size (requests (bytes old) bs) ∧
    queue (bytes old) (requests (bytes old) bs) = queue (bytes old) (allCopies bs) := by
  obtain ⟨pass,hits⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨apart,fits⟩ := Parallel.isolation pass
  obtain ⟨sub,eq⟩ := trimmed hits
  have sep := apart.sublist sub
  refine ⟨sep,fun w h => fits w (sub.subset h),?_⟩
  rw [← LinkDelta.selective (bytes old) sep,eq,allCopies,LinkDelta.selective (bytes old) apart]

theorem execute (ok : ready old bs) :
    ∃ out, ByteStore.batch old (requests (bytes old) bs) = some out ∧ out.size = old.size ∧
      bytes out = queue (bytes old) (allCopies bs) ∧
      ∀ stride (ws : List Write), ws.Perm (splitAll stride (requests (bytes old) bs)) →
        ByteStore.batch old ws = some out := by
  obtain ⟨apart,room,effect⟩ := safe ok
  obtain ⟨out,made⟩ := ByteStore.batchTotal old _ room
  obtain ⟨size,result⟩ := ByteStore.batchExact _ _ _ made
  refine ⟨out,made,size,result.trans effect,?_⟩
  intro stride ws schedule
  obtain ⟨_,serial,ran,_⟩ := Parallel.complete old apart room schedule
  exact ran.trans (serial.symm.trans made)

end LinkPatch.Selection
