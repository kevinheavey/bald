import DriverResolvedHome
import DriverBindingOffersCases
import AssignedNamesCases
import SymbolStepCases

/-! The b.o fixture at the boundary between the two table translations.
The single global row checks Carried and Occurs. The driver run remains open. -/
namespace DriverResolvedHome.Cases
open Aeneas Aeneas.Std Result
open DriverBindingOffers.Example
open LinkShared (second)
open SystemLink.Stages (Chosen)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 10000000

open private instForeignUnit_driverBindingOffersCases direct bound spelt b us d m g from DriverBindingOffersCases
attribute [local instance] instForeignUnit_driverBindingOffersCases

/-- There is one physical file after the command object. The null local
row does not violate Named. -/
theorem physical :
    (LinkResolve.select data.1).map LinkResolve.Object.fileSlot = [none,some 0] ∧
    Named (fun _ => info) [second].length := by
  have empty : data.1.archive = [] := by
    obtain ⟨_,_,back,len,_⟩ := LinkObjects.decode_sources decode
    rw [back]
    apply List.drop_eq_nil_of_le
    rw [len,List.append_nil]
  have read : BaldStage.Decoded d options data.1 data.2.1 := ⟨⟨[],data.2.2,rfl,decode⟩⟩
  refine ⟨slots direct rfl read empty,?_⟩
  intro _ _ j z row global
  rw [← Array.getElem?_toList,rows] at row
  match j with
  | 0 => cases row; exact absurd rfl global
  | 1 => cases row; decide
  | _ + 2 => simp at row

private def inputs : bald_resolve_walk.Inputs (σ := Unit) :=
  let file := {SymbolStepCases.file 0#u32 (SymbolStepCases.symbol 16#u8) with
    origin := ⟨0#u32,0#u32,0#u32⟩
    symbols := SymbolStepCases.list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,SymbolStepCases.symbol 16#u8]
    first_global := 1#usize}
  ⟨Slice.from [file] (by scalar_tac),Slice.from [none] (by scalar_tac),⟨false,false⟩⟩

private def shardRows (sh : Nat) : bald_resolve_walk.Contents :=
  ⟨fun _ => (0,if sh = 0 then 1 else 0),fun _ _ => ⟨1#usize,0#u32,false⟩,fun _ => false⟩

private def assigned : BindFinish.Assign.Global (σ := Unit) :=
  ⟨(),0#u32,.Section ⟨0#u32,1#u32⟩,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private theorem carried : BindFinish.Carried (fun _ => [102]) [assigned] inputs shardRows (fun _ => 0) us b where
  size := rfl
  global j x y src dst := by
    cases j with
    | zero => cases src; cases dst; exact ⟨rfl,rfl,rfl,_,rfl,rfl⟩
    | succ => simp at src
  number sh _ p place u parsed := by
    by_cases h : sh = 0
    · subst sh
      change p ∈ [(0,0)] at place
      obtain rfl := List.mem_singleton.mp place
      cases parsed
      exact ⟨by decide,_,0#u32,rfl,rfl,rfl⟩
    · simp [bald_resolve_walk.places,bald_resolve_walk.spots,shardRows,h] at place

private theorem occurs : bald_resolve_walk.Occurs inputs (shardRows 0) (fun _ => info) (fun _ => 0) 0 where
  sizes f v file := by
    have : f < 1 := (List.getElem?_eq_some_iff.mp file).1
    obtain rfl : f = 0 := by omega
    cases file
    rw [← Array.length_toList,rows]
    rfl
  bytes _ j x _ row := by
    rw [← Array.getElem?_toList,rows] at row
    match j with
    | 0 => cases row; simp
    | 1 => cases row; simp [z]
    | j + 2 => simp at row
  listed f lt := by
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    rw [rows]
    rfl
  numbers p hp q hq := by
    change p ∈ [(0,0)] at hp
    change q ∈ [(0,0)] at hq
    simp only [List.mem_singleton.mp hp,List.mem_singleton.mp hq,eq_self]

/-- Use the actual fixture's global ID, without the fixture's Gnu or
Spelt proofs. Changing the shard base breaks the ID correspondence. -/
theorem provenance : DriverBindingOffers.Sources d [second] us m b := by
  intro u mem
  change u ∈ [g] at mem
  obtain rfl := List.mem_singleton.mp mem
  apply Or.inl
  refine sourceAt direct carried rfl ?_ physical.2 (by decide) occurs
    (p := (0,0)) (by exact .head _) rfl
  intro f bytes lt file
  change f < 1 at lt
  obtain rfl : f = 0 := by omega
  cases file
  exact old

example : ¬BindFinish.Carried (fun _ => [102]) [assigned] inputs shardRows (fun _ => 1) us b := by
  intro wrong
  obtain ⟨_,ids,id,file,row,eq⟩ := wrong.number 0 (by decide) (0,0) (.head _) _ rfl
  cases file
  cases row
  exact absurd eq (by decide)

private def report (paths : List String) : Chosen :=
  {files := Chosen.numbered paths,homes := DriverBindingOffers.homes (labels paths) us b}

theorem home :
    (report ["b.o"]).used p = [0] ∧
    (report ["b.o"]).moved p = [] ∧
    ((report ["b.o"]).conditions p)[2]? = some ("definitions",true) := by
  have used : (report ["b.o"]).used p = [0] := by cbv
  refine ⟨used,(DriverBindingOffers.definitions (c := report ["b.o"]) (p := p)
    (labels := labels ["b.o"]) direct bound spelt rfl ?_).2⟩
  intro k hk
  rw [used,List.mem_singleton] at hk
  subst k
  exact ⟨0,1,z,regular,label (suffix := []) (by cbv) (by decide)⟩

example : (report ["a.o"]).moved p = [0] := by cbv
example : labels ["b.o","a.o","b.o"] 2 = ("b.o",1) := by cbv
example : labels ["b.o","b.o"] 1 ≠ Chosen.called p 0 := by cbv; decide
example : (LinkResolve.select data.1).map LinkResolve.Object.fileSlot ≠ [none,some 1] := by
  rw [physical.1]; decide

#print axioms physical
#print axioms provenance
#print axioms home
end DriverResolvedHome.Cases
