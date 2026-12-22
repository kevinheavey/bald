import LinkResolverSetup

/-! Each global ID names one setup slot and one callback. The result
holds for every permitted permutation of the chunk iterations, with no
order assumption on writes to distinct slots. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkLayout LinkPlan LinkResolve LinkReference.Batch LinkReference.Defining
open LinkReference.Eager (InputGlobal)
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {strict : Bool} {addr : NameAddress} {ps : List NamePart} {total : Std.U32}
    {gs : Slice InputGlobal} {prior : List Std.U64} {schedule : List Worker.Iteration}

theorem index_exact (i : Nat) (inside : i < gs.val.length) : (scalar i : Std.Usize).val = i := by
  have small := inside.trans_le gs.property
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))

theorem prepared (mode : GlobalValue.Mode) (emit : Bool)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (res : Resolved strict r j addr ps total gs)
    (len : (joinedNames ps).length = gs.val.length) (room : gs.val.length ≤ prior.length) :
    ∃ vs, setup j l (joinedNames ps) gs.val prior = ok vs ∧ vs.length = gs.val.length ∧
      ∀ i (inside : i < gs.val.length),
        ∃ old, vs[i]? = some old ∧
          install j l (((joinedNames ps)[i]'(by omega),gs.val[i]),prior[i]'(inside.trans_le room)) = ok old ∧
          callback mode r j l emit (joinedNames ps) i gs.val[i] old =
          ok (observed mode r j l ((joinedNames ps)[i]'(by omega),gs.val[i])) := by
  let xs := ((joinedNames ps).zip gs.val).zip prior
  let p := fun (i : Nat) (x : Entry) (old : Std.U64) =>
    callback mode r j l emit (joinedNames ps) i x.1.2 old = ok (observed mode r j l x.1)
  have each : ∀ i x, xs[i]? = some x → ∃ old, install j l x = ok old ∧ p i x old := by
    rintro i ⟨⟨word,g⟩,v⟩ h
    simp only [xs,List.zip,List.getElem?_zipWith] at h
    cases key : (joinedNames ps)[i]? with
    | none => simp [key] at h
    | some w =>
      obtain ⟨a,slot,_,chosen⟩ := res.slot i w key
      cases init : prior[i]? with
      | none => simp [slot,key,init] at h
      | some u =>
        simp [slot,key,init] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        exact row mode emit i _ ready image host fits key chosen
  obtain ⟨vs,run,same,all⟩ := staged (install j l) xs p each
  refine ⟨vs,run,by simp [same,xs,len,Nat.min_eq_left room],?_⟩
  intro i inside
  have key := List.getElem?_eq_getElem (show i < (joinedNames ps).length by omega)
  have slot := List.getElem?_eq_getElem inside
  have old := List.getElem?_eq_getElem (inside.trans_le room)
  apply all i (((joinedNames ps)[i]'(by omega),gs.val[i]),prior[i]'(inside.trans_le room))
  simp [xs,List.zip,List.getElem?_zipWith,key,slot,old]

theorem serial (mode : GlobalValue.Mode) (emit : Bool) (requested : Std.Usize)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (res : Resolved strict r j addr ps total gs)
    (len : (joinedNames ps).length = gs.val.length) (room : gs.val.length ≤ prior.length) :
    ∃ vs, setup j l (joinedNames ps) gs.val prior = ok vs ∧ vs.length = gs.val.length ∧
      Worker.Serial (Worker.config requested) [] (callback mode r j l emit (joinedNames ps))
        (Worker.start gs.val vs) (Eager.columns mode r j l (joinedNames ps) gs.val) := by
  obtain ⟨vs,run,same,all⟩ := prepared mode emit ready image host fits res len room
  have basic := Eager.serial (gs := gs) mode r j l requested len same.symm.le
  refine ⟨vs,run,same,basic.fits,basic.outside,?_⟩
  intro i inside
  change i < gs.val.length at inside
  obtain ⟨old,slot,_,call⟩ := all i inside
  have key := List.getElem?_eq_getElem (show i < (joinedNames ps).length by omega)
  have g := List.getElem?_eq_getElem inside
  refine ⟨gs.val[i],old,none,?_,?_⟩
  · simp only [Worker.Columns.get,Worker.start,List.getElem?_replicate,List.getElem?_take,
      ite_eq_left inside,g,slot]
  · simp only [Worker.marked,List.getElem?_nil,Option.any_none,Bool.false_eq_true,ite_false]
    refine ⟨_,call,?_⟩
    simp only [Worker.Columns.get,Eager.columns,Worker.Row.words,List.getElem?_map,
      List.getElem?_zipWith,g,key]
    rfl

theorem parallel (mode : GlobalValue.Mode) (emit : Bool) (requested : Std.Usize)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (res : Resolved strict r j addr ps total gs)
    (len : (joinedNames ps).length = gs.val.length) (room : gs.val.length ≤ prior.length)
    (order : schedule.Perm (Worker.tasks (Worker.config requested).width gs.val.length)) :
    (do
      let vs ← setup j l (joinedNames ps) gs.val prior
      Worker.collect requested [] (callback mode r j l emit (joinedNames ps)) gs.val vs schedule) =
        ok (Eager.columns mode r j l (joinedNames ps) gs.val) := by
  obtain ⟨vs,run,same,proof⟩ := serial mode emit requested ready image host fits res len room
  rw [run,bind_ok]
  exact Worker.collect_all proof same.symm.le order

end LinkReference.Resolver
