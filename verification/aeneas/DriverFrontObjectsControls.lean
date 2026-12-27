import DriverFrontObjectsObserve
import DriverReadJoinSnapshots

/-! Reverse the actual worker arguments on the same disk. Compare
the bytes of the resulting objects, ignoring the paths in the raw
records. Even with the positions correctly restamped the result differs. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverFrontObjects
open DriverFrontRoot DriverPositiveExample DriverProductionRoot
open DriverOptionsFinish (PS)
open DriverNativeArgv (Cut)
open DriverCommandInit (Reached)
open DriverReadRanks (Context)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {ρ : Type} [bald_output_apply_types.Foreign ρ]
  {τ D R : Type} [bald_args_types.Foreign τ]
  {strip word diag banner rejected} {c : Cut D R} {r : Reached D R}
  {s t : PS Unit} {n : Usize}
  {ctx : Context Sample.World ρ} {a b : Bald.Object ρ} {keys : Keys}
  {h : Arrival (τ := τ) strip word diag banner rejected c r s n t}

def sizes (xs : Inputs (Bald.Object ρ)) :=
  xs.map fun row => (BaldStage.bytesOf row.object.file.data).size

theorem Loaded.reverse (w : Loaded h ctx a b keys) (i : BaldStage.Inner) :
    let run := expand (Bald.front i (source h ctx)) PC.files (output strip t)
    (run names).map sizes = some [760,536] ∧
      (run ["b.o","a.o"]).map sizes = some [536,760] ∧
      (run names).map sizes ≠ (run ["b.o","a.o"]).map sizes := by
  intro run
  have l : (BaldStage.bytesOf a.file.data).size = 760 := by
    have same : BaldStage.bytesOf a.file.data = PC.first := w.caller.bytes
    rw [same,← PC.one_is,PC.one_size]
  have rsize : (BaldStage.bytesOf b.file.data).size = 536 := by
    have same : BaldStage.bytesOf b.file.data = LinkShared.second := w.callee.bytes
    rw [same,← LinkShared.Run.two_is,LinkShared.Run.two_size]
  have actual : run names = some (raw ctx a b) := (w.batch i).run
  have reversed : run ["b.o","a.o"] = some
      [⟨"b.o",LinkShared.second,tagged ctx 0 b⟩,⟨"a.o",PC.first,tagged ctx 1 a⟩] := by
    apply expand_iff.mpr
    refine ⟨rfl,?_⟩
    rintro (_ | _ | j) hj
    · exact ⟨_,_,rfl,congrArg (Option.map (tagged ctx 0)) w.callee.parsed,rfl⟩
    · exact ⟨_,_,rfl,congrArg (Option.map (tagged ctx 1)) w.caller.parsed,rfl⟩
    · simp at hj
  rw [actual,reversed]
  change some [(BaldStage.bytesOf a.file.data).size,(BaldStage.bytesOf b.file.data).size] =
      some [760,536] ∧ some [(BaldStage.bytesOf b.file.data).size,(BaldStage.bytesOf a.file.data).size] =
      some [536,760] ∧ some [(BaldStage.bytesOf a.file.data).size,(BaldStage.bytesOf b.file.data).size] ≠
      some [(BaldStage.bytesOf b.file.data).size,(BaldStage.bytesOf a.file.data).size]
  rw [l,rsize]
  decide

theorem Loaded.noReuse (w : Loaded h ctx a b keys) :
    (source h ctx).parse (output strip t) 1 "b.o" LinkShared.second ≠ some a ∧
      (tagged ctx 0 b).file.origin ≠ (tagged ctx 1 b).file.origin := by
  constructor
  · intro bad
    have eq : b = a := Option.some.inj (w.callee.parsed.symm.trans bad)
    have l : BaldStage.bytesOf a.file.data = PC.first := w.caller.bytes
    have rs : BaldStage.bytesOf b.file.data = LinkShared.second := w.callee.bytes
    rw [eq,l] at rs
    have clash := congrArg ByteArray.size rs
    rw [← PC.one_is,← LinkShared.Run.two_is,PC.one_size,LinkShared.Run.two_size] at clash
    contradiction
  · intro wrong
    have rank := congrArg (fun o => o.rank.val) wrong
    exact absurd (show (1024#u32).val = (2048#u32).val from rank) (by decide)

end

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

def ordinary : Context Sample.World (DriverProductionCarry.Kept Sample.World) :=
  ⟨.alone,Sample.storage,(DriverReadJoin.sampleReader .alone (fun _ x => x)).views⟩

theorem witness (wide : System.Platform.numBits = 64) (strip : Bool) :
    ∃ (c : Cut Nat Nat) (r : Reached Nat Nat) (s : PS Unit) (n : Usize) (t : PS Unit)
      (h : Arrival (τ := Unit) strip (fun p _ => (toStr "-m",p)) 7 (some "banner") 12 c r s n t),
      ∃ a b keys, Loaded h ordinary a b keys := by
  obtain ⟨c,r,s,n,t,h⟩ := arrive (τ := Unit) strip (fun p _ => (toStr "-m",p))
    (7 : Nat) (some "banner") (12 : Nat)
  exact ⟨c,r,s,n,t,h,loaded h ordinary wide rfl⟩

#print axioms Loaded.reverse
#print axioms Loaded.noReuse
#print axioms witness
end LinkReference.Equivalence.DriverFrontObjects
