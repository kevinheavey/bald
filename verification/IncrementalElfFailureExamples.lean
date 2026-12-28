import IncrementalElfFailure
import IncrementalElfExample

/-! A 132-byte executable with an immediate at offset 126. The rejected
candidate would exit with 99 and cannot supply a readable cache record. -/
namespace IncrementalElf.Failure.Examples
open IncrementalElf.Example LinkPatch.Completion LinkPatch.Settlement

abbrev Trial := Attempt Bool Unit Nat

def rejected : Revision Bool Unit Nat := { rev 99 with saved := ⟨#[]⟩ }

def exchange : LinkRollback.Trace := [.stat,.exists,.exchange,.swapped,.saved]

def refused (s : Stop) : Trial :=
  ⟨.expanded (if s = .dependency then [] else exchange) true,s,rejected,.quiet⟩

def fast (loc : Location) (s : Stop) (v : UInt8) : Trial :=
  ⟨.patched loc,s,rev v,.quiet⟩

def rebuild (v : UInt8) : Trial := ⟨.expanded vacant true,.success,rev v,.quiet⟩

theorem refused_ok (v : UInt8) {s : Stop} (bad : s ≠ .success) :
    Legal model (some (rev v)) (refused s) := by
  refine ⟨?_,?_,fun yes => absurd yes bad⟩
  · cases s <;> first | contradiction |
      simp only [refused,exchange] <;>
      dsimp only [Stable,LinkRollback.Good,request,LinkRollback.Stable] <;>
      exact ⟨⟨by decide,⟨by decide,fun h => absurd h (by decide),fun _ => rfl⟩,
        by decide⟩,fun h => absurd h (Option.some_ne_none _),by decide,by decide⟩
  · cases s <;> rfl

theorem patch_ok (u v : UInt8) (loc : Location) :
    Legal model (some (rev u)) (fast loc .success v) := by
  refine ⟨rfl,?_,fun _ => ⟨spec v,saved v,?_⟩⟩
  · cases loc <;> rfl
  · exact ⟨rev u,rfl,patch u v⟩

theorem rebuild_ok (v : UInt8) : Legal model none (rebuild v) := by
  refine ⟨?_,rfl,fun _ => ⟨spec v,saved v,?_⟩⟩
  · simp only [rebuild]
    dsimp only [Stable,LinkRollback.Good,request,LinkRollback.Stable]
    exact ⟨⟨by decide,⟨by decide,fun _ _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩,
      fun _ => by decide,by decide,by decide⟩
  · exact ⟨rfl,placed v,(full_ready v).sound⟩

def failures := [refused .dependency,refused .sibling,refused .commit]

theorem rejected_run (v : UInt8) : Valid model (some (rev v)) failures :=
  ⟨refused_ok v (by decide),refused_ok v (by decide),refused_ok v (by decide),trivial⟩

/-- An actual swap, followed by commit failure. The executable is
restored even though publication and reporting were both reached. -/
theorem compensation (v : UInt8) :
    LinkRollback.staged (some (rev v)) (request rejected .commit exchange true) =
      ⟨some rejected,some (rev v)⟩ ∧
    .reports ∈ (refused .commit).calls.complete ∧
    .publish ∈ (refused .commit).calls.complete ∧
    (refused .commit).calls.commit = [.publish,.err,.retain,.failure] ∧
    run (some (rev v)) failures = some (rev v) ∧ erase failures = [] := by
  refine ⟨rfl,by decide,by decide,rfl,preserved (rejected_run v) ?_⟩
  simp only [failures,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl | rfl | rfl) <;> exact ⟨by decide,rfl⟩

def before := fast .direct .success 2 :: failures
def retry := fast .working .success 3

theorem retry_ok : Valid model (some (rev 1)) (before ++ [retry]) :=
  ⟨patch_ok 1 2 _,refused_ok 2 (by decide),refused_ok 2 (by decide),
    refused_ok 2 (by decide),patch_ok 2 3 _,trivial⟩

theorem retry_uses_two :
    History model (rev 1) [rev 2,rev 3] [.patch,.patch] ∧
    run (some (rev 1)) before = some (rev 2) ∧
    Writes (layout 2) (layout 3) (exe 2) (exe 3) ∧
    Ready model (rev 3) ∧ exe 1 ≠ exe 2 ∧ exe 99 ≠ exe 2 ∧ exe 2 ≠ exe 3 ∧
    ¬ Step model rejected (rev 3) .patch := by
  obtain ⟨visible,_,_,writes,ready⟩ :=
    next_patch (xs := before) (x := retry) (ys := []) (fun _ => full_ready 1) retry_ok rfl rfl
  refine ⟨history retry_ok,visible,writes,ready,two_steps.2.2.2.1,?_,two_steps.2.2.2.2,?_⟩
  · intro eq
    have h := congrArg (fun bs => bytes bs 126) eq
    simp [immediate] at h
  · intro step
    cases step with
    | patch opened _ _ _ _ => contradiction

def lost := fast .working .dependency 99

theorem lost_ok (a : Revision Bool Unit Nat) : Legal model (some a) lost :=
  ⟨rfl,rfl,by intro h; contradiction⟩

/-- Dependency reporting failed before sibling publication, *after*
publication of the patched executable. The old inode is unavailable. -/
theorem lost_control :
    (lost.calls.answer = .success) ∧ .publish ∉ lost.calls.complete ∧
    .rollback ∈ lost.calls.runtime ∧ .abandon ∈ lost.calls.runtime ∧
    (outcome (some (rev 1)) lost).visible = none ∧
    ¬ Valid model (some (rev 1)) [lost,retry] :=
  ⟨rfl,(dependency true).1,(rollback true (s := .dependency) (by decide)).1,
    (rollback true (s := .dependency) (by decide)).2.1,
    missing (y := retry) (lost_ok _) rfl (by decide) rfl⟩

/-- Although the prior name was lost, a fresh full installation repairs
the gap and supplies the base for another patch. -/
theorem recover (a : Revision Bool Unit Nat) :
    Valid model (some a) [lost,rebuild 2,retry] ∧
    History model a [rev 2,rev 3] [.fallback,.patch] ∧
    run (some a) [lost,rebuild 2,retry] = some (rev 3) ∧
    Writes (layout 2) (layout 3) (exe 2) (exe 3) := by
  have ok : Valid model (some a) [lost,rebuild 2,retry] :=
    ⟨lost_ok a,rebuild_ok 2,patch_ok 2 3 _,trivial⟩
  have next := next_patch (xs := [lost,rebuild 2]) (x := retry) (ys := []) (fun h => False.elim (h rfl)) ok rfl rfl
  exact ⟨ok,history ok,rfl,next.2.2.2.1⟩

/-- A post-patch map error propagates instead of selecting expansion.
The attempted publication is earlier than this decision. This path does
not reach the completion fixture and has no erasure rule here. -/
theorem map_error :
    .publishOnOk ∈ LinkDispatch.modeTrace .patchOk ∧
    LinkDispatch.run .absent .absent .patchOk .missing = [some .failure] ∧
    LinkDispatch.run .absent .absent .patchError .missing = [some .decline] :=
  ⟨by decide,LinkDispatch.fast_result ..,LinkDispatch.fast_result ..⟩

/-- With the same commit refusal, failed removal leaves the rejected
generation visible. A failed two-rename undo can instead strand the
predecessor without even setting the outer rollback error bit. -/
theorem unsafe_controls (v : UInt8) :
    let old := some (rev v)
    let stuck := { refused .commit with change := .removeError }
    let stranded : Trial := ⟨.expanded LinkRollback.fallbackFailure false,.sibling,rejected,.quiet⟩
    Stable old stuck ∧ (outcome old stuck).visible = some rejected ∧
    ¬ Legal model old stuck ∧
    (outcome old stranded) = ⟨⟨none,old⟩,false⟩ ∧ ¬ Stable old stranded := by
  refine ⟨(refused_ok v (s := .commit) (by decide)).1,rfl,?_,rfl,?_⟩
  · intro ok
    have bad : true = false := ok.2.1
    contradiction
  · intro ok
    have undo : false = true := ok.1.2.1.2.2 (by decide)
    contradiction

/-- Failure does not rewind side effects. On the loaded-cache path both
key writes are attempted even if removing the executable failed. Model
a three-byte first write and a complete second write on a nonzero cache. -/
theorem partial_keys (error : Bool) :
    .abandon ∈ lost.calls.runtime ∧
    (∃ w, LinkTransaction.fastRecovery
      (lost.calls.complete ++ lost.calls.runtime.dropWhile (· != .complete)) (recovery error) = [w] ∧
      .writeBoth ∈ w ∧ .collect ∈ w) ∧
    ∃ final : LinkPartial.Bytes,
      LinkPartial.Writes LinkPartial.zeros 112 8 (fun _ => 7) 3 false
        (LinkPartial.copy (fun _ => 7) LinkPartial.zeros 112 3) ∧
      LinkPartial.Writes LinkPartial.zeros 32 8
        (LinkPartial.copy (fun _ => 7) LinkPartial.zeros 112 3) 8 true final ∧
      final 112 = 0 ∧ final 115 = 7 ∧ final 32 = 0 ∧
      LinkPartial.Agree final (fun _ => 7) 120 80 := by
  have first := LinkPartial.single (fun _ => 7) LinkPartial.zeros 112 8 3 (by decide)
  have second := LinkPartial.single (LinkPartial.copy (fun _ => 7) LinkPartial.zeros 112 3)
    LinkPartial.zeros 32 8 8 (by decide)
  refine ⟨lost_control.2.2.2.1,?_,_,first,second,rfl,rfl,rfl,
    (withdrawal first second).2.2.1⟩
  refine ⟨_,attempted error,?_⟩
  cases error <;> decide

#print axioms compensation
#print axioms retry_uses_two
#print axioms lost_control
#print axioms recover
#print axioms map_error
#print axioms unsafe_controls
#print axioms partial_keys
end IncrementalElf.Failure.Examples
