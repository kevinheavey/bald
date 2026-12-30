import ScanEnough
import SlotNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! The notes of a scan in plain types, for the tables of the link. -/
namespace Scan.Loop
open Scan.Slots
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
open SystemLink (Key)
open SystemLink.Stages (SlotNotes Name SlotTables keyOf)
open SystemLink.Meaning (Selection)

def nameOf : GotTarget → Name
  | .Global g => .global g.val
  | .Local a s => .own a.val s.val

/-- What the notes say. -/
def plain_ (b : Demands) : SlotNotes where
  calls := b.imports.val.filterMap fun y => match y.2 with | .PltCall => some y.1.val | _ => none
  fixed := b.imports.val.filterMap fun y => match y.2 with | .Direct => some y.1.val | _ => none
  words := b.got.val.filterMap fun e => (slotKind e).map fun q => (q,(slotTarget e).map nameOf)
  ifuncs := b.ifunc_targets.val.map nameOf
  stubs := ((b.canonical_ifuncs.map (·.val)).getD []).map nameOf
  left := b.absolute.val.map fun id => (id.section.val,id.relocation.val)

theorem nameOf_inj {x y : GotTarget} (h : nameOf x = nameOf y) : x = y := by
  cases x <;> cases y <;> simp only [nameOf,Name.global.injEq,Name.own.injEq,reduceCtorEq] at h
  · exact congrArg _ (UScalar.eq_of_val_eq h)
  · rw [UScalar.eq_of_val_eq h.1,UScalar.eq_of_val_eq h.2]

/-- **Tables that hold the plain notes hold those of the scan.** -/
theorem filed_of {t : SlotTables} {p : Selection} {K : Name → Key} {field : Nat × Nat → SystemLink.Meaning.Section × Nat} {constant : Nat × Nat → Prop} {b : Demands}
    (h : (plain_ b).Held t p K field constant) :
    Filed t p (fun x => K (nameOf x)) (fun id => field (id.section.val,id.relocation.val)) (fun id => constant (id.section.val,id.relocation.val)) b where
  calls g m := (h.calls g.val (List.mem_filterMap.mpr ⟨_,m,rfl⟩)).imp_right .inl
  fixed g m := h.fixed g.val (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
  words e m q is := by
    have := h.words _ (List.mem_filterMap.mpr ⟨e,m,by rw [is]; rfl⟩)
    have key : wordOf (fun x => K (nameOf x)) e = keyOf K ((slotTarget e).map nameOf) := by
      unfold wordOf keyOf
      cases slotTarget e <;> rfl
    rw [key]; exact this
  ifuncs x m := (h.ifuncs _ (List.mem_map_of_mem m)).imp_right fun ⟨i,e,a,b,c,d⟩ => ⟨i,e,a,b,c,fun q => d (List.mem_map_of_mem q)⟩
  fields id m := h.left _ (List.mem_map.mpr ⟨id,m,rfl⟩)

#print axioms filed_of
end Scan.Loop
