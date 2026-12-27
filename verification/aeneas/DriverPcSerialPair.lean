import DriverPcSerial

/-! The same two header tables supply the classifier and the metadata
name scan. These are projected section, machine and common-storage
copies. The views do not establish the parser's other Rust fields. -/
open Aeneas Aeneas.Std bald_layout_bin_order
open LinkReference LinkReference.Equivalence DriverPositiveExample
open Relr.Elf (number)
open DriverPcDispatch DriverClassifiedFeeds
open DriverPcHandoff.Hosts (place)
open DriverPcMetadata (objects machines sectionNames)
namespace DriverPcSerial
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {seed : BaldStage.Addresses} {threads masks : Nat} {links : Nat → Nat → Bool}
  {force : Bool} {v : Returned}

/-- The metadata loop reads even the names skipped by the sink. -/
theorem names (b : ByteArray) (f : Nat) :
    sectionNames b = (DriverPcItems.rows b f).map (·.name) := by
  simp only [sectionNames,DriverPcItems.rows,DriverPcHosts.Geometry.raw,List.map_map]
  rfl

theorem inputs :
    original.map (·.bytes) = objects ∧
    DriverPcMetadata.allNames = (DriverPcItems.rows PC.first 0 ++ DriverPcItems.rows LinkShared.second 1).map
      (·.name) := by
  constructor
  · rw [selected,PC.a,SystemExample.b,PC.one_is,LinkShared.Run.two_is]
    rfl
  · simp only [DriverPcMetadata.allNames,objects,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,names PC.first 0,names LinkShared.second 1]

section
variable {σ : Type} [Foreign σ]

def Headers (obj : bald_input_types.ObjectFile (σ := σ)) (b : ByteArray) (f : Nat) : Prop :=
  ∀ j < (project obj).count,
    obj.sections.val[j]? = some (DriverPcHosts.Geometry.header b j) ∧
    row f j = decode (DriverPcItems.observe (DriverPcItems.rowAt b f j)) ∧
    (sectionNames b)[j]? = some (DriverPcItems.nameAt b j)

theorem headers {obj : bald_input_types.ObjectFile (σ := σ)} {b f}
    (read : Reads obj b)
    (side : (f = 0 ∧ b = PC.first) ∨ (f = 1 ∧ b = LinkShared.second)) :
    Headers obj b f := by
  intro j lt
  obtain ⟨raw,exit,_⟩ := rawAt read lt side
  refine ⟨raw,exit,?_⟩
  change j < obj.sections.val.length at lt
  rw [read.1,DriverPcHosts.Geometry.raw,List.length_map,List.length_range] at lt
  rw [names b f,DriverPcItems.rows,List.getElem?_map,List.getElem?_map,List.getElem?_range lt]
  rfl

theorem Produced.copies (h : Produced seed threads masks links force v)
    {a b : bald_input_types.ObjectFile (σ := σ)}
    (l : Reads a PC.first) (r : Reads b LinkShared.second) :
    Mir.bin_impl gnu [project a,project b] masks threads emit links v.1.outsecs v.1.placements ∧
    [a.sections.val,b.sections.val] = objects.map DriverPcHosts.Geometry.raw ∧
    [a.e_machine.val,b.e_machine.val] = machines ∧ Headers a PC.first 0 ∧
    Headers b LinkShared.second 1 := by
  refine ⟨?_,?_,?_,headers l (.inl ⟨rfl,rfl⟩),headers r (.inr ⟨rfl,rfl⟩)⟩
  · rw [projectPair l r]
    exact h.dispatch.returned
  · rw [l.1,r.1]; rfl
  · rw [l.2.2,r.2.2,DriverPcMetadata.rawFiles.2.2.1]; rfl
end

/-- Read the returned slots in the classifier's order, at the original
indices. The two empty BSS deliveries both land in output section 2. -/
theorem Produced.places (h : Produced seed threads masks links force v) :
    (deliveries row links).map (fun (f,j,_) => (f,j,place v.1.placements f j)) =
      [(0,1,some (0,0)),(0,3,some (1,0)),(0,4,some (2,0)),
       (1,1,some (0,8)),(1,2,some (1,1)),(1,3,some (2,0))] := by
  have e := h.dispatch.exactRows
  rw [(DriverClassifiedFeeds.coverage h.dispatch.returned seed).1]
  simp only [six,List.map_cons,List.map_nil,e.aText,e.aData,e.aBss,e.bText,e.bData,e.bBss]

open scoped DriverPcHosts.Geometry in
theorem pair (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool)
    (force : Bool) :
    ∃ v : Returned, Produced seed threads 2 links force v ∧
      DriverPcHosts.Run PC.program v.1.outsecs v.1.placements ∧
      ∃ a b : bald_input_types.ObjectFile (σ := Unit),
        Reads a PC.first ∧ Reads b LinkShared.second ∧
        a.decompressed = none ∧ b.decompressed = none ∧
        Mir.bin_impl gnu [project a,project b] 2 threads emit links v.1.outsecs v.1.placements ∧
        Headers a PC.first 0 ∧ Headers b LinkShared.second 1 := by
  obtain ⟨v,h,_⟩ := produce seed threads links force
  have small (b : ByteArray) (e : number b 60 2 ≤ 8) :
      (DriverPcHosts.Geometry.raw b).length ≤ Std.Usize.max := by
    rw [DriverPcHosts.Geometry.raw,List.length_map,List.length_range]
    exact e.trans (by scalar_tac)
  let a := DriverPcHosts.Geometry.view _ (small PC.first DriverPcHosts.counts.1.le)
  let b := DriverPcHosts.Geometry.view _ (small LinkShared.second (DriverPcHosts.counts.2.1.le.trans (by decide)))
  have l : Reads a PC.first := ⟨Slice.from_val _ _,rfl,rfl⟩
  have r : Reads b LinkShared.second := ⟨Slice.from_val _ _,rfl,rfl⟩
  obtain ⟨call,_,_,copies⟩ := h.copies l r
  exact ⟨v,h,h.tail.1,a,b,l,r,rfl,rfl,call,copies⟩

#print axioms names
#print axioms inputs
#print axioms headers
#print axioms Produced.copies
#print axioms Produced.places
#print axioms pair
end DriverPcSerial
