import DriverOriginPairEntry
import DriverOriginPairNumbered
import DriverReadJoinSnapshots

/-! Two independent collision controls. A repeated provider must not
overwrite the other filename. Repeating the filename must not duplicate
the first origin. Exercise the worker projection on arbitrary disks. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverOriginPair.Controls
open DriverProductionRoot DriverScopeDisk DriverReadRanks
open DriverProductionCarry (Kept)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

inductive Model where | unit
instance : bald_input_rank.Foreign Model := ⟨Unit⟩

private def arg (p : Str) : bald_input_rank.bald_args_common.Input (σ := Model) :=
  ⟨.File (.Borrowed p),true,false,false,false,false,false,false,false,true,0#u32⟩

private def inputs (second : Str) : Groups.InputsOf Model :=
  (Array.make 2#usize [arg (toStr "a.o"),arg second]).to_slice

private def context (par : bald_par.Par) : Context Sample.World World :=
  ⟨par,Sample.storage,(DriverReadJoin.sampleReader par (fun _ x => x)).views⟩

variable (wide : System.Platform.numBits = 64) (par : bald_par.Par)
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (i.types World))
  {disk : CoreLink.Files}

include wide settings i tail in
theorem repeated (h : Reads disk .repeated) :
    ∃ u v, (∀ time : DirectInputOrder.Index ["a.o","b.o"] → Time,
      workers (context par) disk (inputs (toStr "b.o")) time =
        some (raw "a.o" "b.o" LinkShared.second LinkShared.second u v)) ∧
      u.file.name ≠ v.file.name ∧ u.file.origin ≠ v.file.origin ∧
      (DriverBindTables.walk (objects u v)).files.val.map (fun f => f.origin.rank.val) =
        [1024,2048] := by
  have args : List.Forall₂ Direct (inputs (toStr "b.o")).val ["a.o","b.o"] :=
    .cons ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl⟩
      (.cons ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl⟩ .nil)
  obtain ⟨u,v,_,made⟩ := scope settings i tail (context par) wide rfl h args
  obtain ⟨names,tags⟩ := identities made.left made.right
  exact ⟨u,v,made.calls,fun eq => (by decide : "a.o" ≠ "b.o") (names.mp eq),tags,
    (walkIdentity made).2.1⟩

include wide settings i tail in
theorem samePath (h : Reads disk .repeated) :
    ∃ u v, (∀ time : DirectInputOrder.Index ["a.o","a.o"] → Time,
      workers (context par) disk (inputs (toStr "a.o")) time =
        some (raw "a.o" "a.o" LinkShared.second LinkShared.second u v)) ∧
      u.file.name = v.file.name ∧ u.file.origin ≠ v.file.origin ∧
      u.file.origin.rank ≠ v.file.origin.rank := by
  have args : List.Forall₂ Direct (inputs (toStr "a.o")).val ["a.o","a.o"] :=
    .cons ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl⟩
      (.cons ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl⟩ .nil)
  have domain : DriverGnuDomain.Domain disk (DriverGnuDomain.argv true ["a.o","a.o"]) := by
    refine ⟨true,["a.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p mem
    have eq : p = "a.o" := by simpa using mem
    subst p
    exact ⟨by decide +kernel,by decide +kernel,h.knownA,_,h.readA,DriverGnuDomain.callee⟩
  have ok : DriverReadJoin.Ready disk ["a.o","a.o"] := by
    intro n hn
    match n with
    | 0 | 1 => exact ready h 0 (by decide)
    | n+2 => simp at hn
  obtain ⟨u,v,_,made⟩ := pair settings i tail (context par) wide rfl domain ok args h.readA h.readA
  obtain ⟨names,tags⟩ := identities made.left made.right
  obtain ⟨_,_,x⟩ := made.left.origin
  obtain ⟨_,_,y⟩ := made.right.origin
  exact ⟨u,v,made.calls,names.mpr rfl,tags,
    by rw [x,y]; exact (by decide +kernel : (1024#u32 : Std.U32) ≠ 2048#u32)⟩

#print axioms repeated
#print axioms samePath
end LinkReference.Equivalence.DriverOriginPair.Controls
