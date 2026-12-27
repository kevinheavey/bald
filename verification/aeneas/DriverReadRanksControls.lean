import DriverReadRanksGNU
import DriverReadJoinSnapshots

/-! Exercise the borrowed static operands on the actual caller, repeated
provider and renamed caller snapshots. The repeated provider has identical
bytes at both positions. Neither position can take the other's rank. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverReadRanks
open DriverProductionRoot DriverProductionRoot.Bald
open DriverUnifiedScope
open DriverProductionCarry (Kept)
open DriverReadJoin (sampleReader)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

inductive Model where | unit
instance : bald_input_rank.Foreign Model := ⟨Unit⟩

def arg (p : Str) : bald_input_rank.bald_args_common.Input (σ := Model) :=
  ⟨.File (.Borrowed p),true,false,false,false,false,false,false,false,true,0#u32⟩

def pair : Groups.InputsOf Model :=
  (Array.make 2#usize [arg (toStr "a.o"),arg (toStr "b.o")]).to_slice

def sample (par : bald_par.Par) : Context Sample.World (Kept Sample.World) :=
  ⟨par,Sample.storage,(sampleReader par (fun _ x => x)).views⟩

variable (wide : System.Platform.numBits = 64) (par : bald_par.Par)
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i (Kept Sample.World)))

open Scheduler

private theorem ordinaryA : Groups.ordinary (arg (toStr "a.o")) "a.o" :=
  ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

include wide in
theorem both (k : InputKind) :
    ∃ rs us keys, Ordered (sample par) settings i tail (snapshot k) true ["a.o","b.o"] pair rs us ∧
      KeysOf (σ := Sample.World) Sample.storage keys ∧
      BaldStage.Tabled (lookOf keys) (us.map Raw.object) (us.map Raw.bytes) ∧
      us.map (fun x => x.object.file.origin.rank.val) = [1024,2048] := by
  have raw : DriverGnuDomain.Domain (snapshot k) (DriverGnuDomain.argv true ["a.o","b.o"]) :=
    DriverUnifiedScope.raw (DriverUnifiedScope.inhabited k)
  have args : List.Forall₂ Groups.ordinary pair.val ["a.o","b.o"] :=
    .cons ordinaryA (.cons ⟨⟨by rw [Std.U32.max_eq]; decide +kernel,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩ .nil)
  obtain ⟨rs,us,keys,done,hash,ids,ranks,_⟩ := gnu (sample par) settings i tail wide rfl
    raw (DriverReadJoin.ready k) pair args (fun _ => ⟨true,false,0#u64,0#u32⟩)
    false (fun _ => 0) (possible _) ⟨Nat.sub_self _,rfl⟩
  exact ⟨rs,us,keys,done,hash,ids,ranks⟩

include wide in
theorem repeated :
    ∃ rs us, Ordered (sample par) settings i tail (snapshot .repeated) true ["a.o","b.o"] pair rs us ∧
      us.map Raw.bytes = [LinkShared.second,LinkShared.second] ∧
      us.map (fun x => x.object.file.origin.rank.val) ≠ [1024,1024] := by
  obtain ⟨rs,us,_,done,_,_,ranks⟩ := both wide par settings i tail .repeated
  refine ⟨rs,us,done,?_,by rw [ranks]; decide⟩
  exact Option.some.inj done.batch.diskBytes.symm

def twice : Groups.InputsOf Model :=
  (Array.make 2#usize [arg (toStr "a.o"),arg (toStr "a.o")]).to_slice

include wide in
theorem samePath :
    ∃ rs us, Ordered (sample par) settings i tail (snapshot .caller) false ["a.o","a.o"] twice rs us ∧
      us.map Raw.path = ["a.o","a.o"] ∧
      us.map (fun x => x.object.file.origin.rank.val) = [1024,2048] := by
  have raw : DriverGnuDomain.Domain (snapshot .caller) (DriverGnuDomain.argv false ["a.o","a.o"]) := by
    refine ⟨false,["a.o","a.o"],rfl,by decide,by decide,?_⟩
    intro p mem
    have eq : p = "a.o" := by simpa using mem
    subst p
    exact ⟨by decide +kernel,by decide +kernel,rfl,DriverPositiveExample.PC.first,
      rfl,DriverGnuDomain.caller⟩
  have ready : DriverReadJoin.Ready (snapshot .caller) ["a.o","a.o"] := by
    intro n h
    match n with
    | 0 | 1 => exact DriverReadJoin.ready .caller 0 (by decide)
    | n+2 => simp at h
  obtain ⟨rs,us,_,done,_,_,ranks,_⟩ := gnu (sample par) settings i tail wide rfl raw ready
    twice (.cons ordinaryA (.cons ordinaryA .nil)) (fun _ => ⟨false,true,0#u64,0#u32⟩)
    true (fun _ => 0) (possible _) ⟨Nat.sub_self _,rfl⟩
  exact ⟨rs,us,done,done.batch.names,ranks⟩

#print axioms both
#print axioms repeated
#print axioms samePath
end LinkReference.Equivalence.DriverReadRanks
