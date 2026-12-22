import LinkPicAudit
import LinkPicProofs

/-! The entire recovered slot is in a writable load, and all
next-RIP operands for one key reach the same checked pointer. -/
namespace LinkReference.Pic.Audit
open LinkObjects LinkPlan LinkLayout Relr.Elf Relr.Mapping

theorem resident_slot {j : Job} {provided : List (List Nat)} {b : ByteArray} {x : Placement} {relax stripped : Bool} {k : Key}
    (ok : audit j provided b relax stripped = .ok x) (member : k ∈ gotKeys j relax) :
    word b 8 (segments b) (x.slot k).address = some (symbolValue j x.layout k) := by
  obtain ⟨layout,housing,valid⟩ := audited ok
  obtain ⟨h,mem,kind,_,lo,span,_⟩ := housing k member
  simp only [synthetic,Bool.false_eq_true,ite_false] at span
  have range : mapRange (segments b) b.size (x.slot k).address 8 = some (x.slot k).file := by
    apply (certified_iff (mapped layout)).mpr
    exact ⟨h.segment,List.mem_map_of_mem mem,kind,lo,by omega,span.1,span.2.symm⟩
  have slot : pointer j x.layout (x.slot k) [] k ∈ (image j b x relax).fields :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun k => pointer j x.layout (x.slot k) [] k) member)
  have read := pointer_ok valid slot rfl rfl
  simp only [word,range,Option.map_some,Option.some.injEq]
  simpa only [number,pointer,List.idxOf_nil,Nat.mul_zero,Nat.add_zero,image] using read

theorem follows {j : Job} {provided : List (List Nat)} {b : ByteArray} {x : Placement} {relax stripped : Bool} {p : Part} {a : Site}
    (ok : audit j provided b relax stripped = .ok x)
    (live : p ∈ j.parts) (site : a ∈ p.block.sites)
    (kept : Use.mk a [] ∈ uses j relax p) (pc : a.kind = .pc32) (addend : a.addend = -4) :
    let s := x.slot a.key
    (∃ h ∈ loads b, Houses (synthetic j 0 ".got" 8 3 8) s h) ∧
      destination (image j b x relax) (indirect x.layout s [] a) = s.address ∧
      word b 8 (segments b) s.address = some (symbolValue j x.layout a.key) := by
  obtain ⟨_,mapped,valid⟩ := audited ok
  have member := (key_iff j relax a.key).mpr ⟨p,live,⟨a,[]⟩,kept,rfl,rfl⟩
  have operand : indirect x.layout (x.slot a.key) [] a ∈ (image j b x relax).fields := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨p,live,List.mem_map.mpr ⟨a,site,?_⟩⟩
    have yes : keeps (uses j relax p) a :=
      (keeps_iff ..).mpr kept
    simp [lowered,lowerSite,yes,pc,offsetKind]
  refine ⟨mapped _ member,?_,resident_slot ok member⟩
  rw [call_ok valid operand (.inl pc) addend]
  simp [indirect,pc]

end LinkReference.Pic.Audit
