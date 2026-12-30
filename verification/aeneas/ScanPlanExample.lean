import EnoughExample
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! What the Lean linker plans for a relocation is what the scan notes for it, for the library of `EnoughExample` and for a program that uses the variable `v` of a library. -/
namespace ScanPlanExample
open EnoughExample Imports ScanHeardWitness
open SystemLink (X86.rule Reloc Atom Key)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)

def atom : Atom := ⟨0,Library.section_⟩

/-- The library calls `f` through the PLT, and the loader fills the word with the address of `v`. -/
theorem shared_agrees :
    (∃ ns, Library.p.plan.direct 0 atom ⟨1,4,1,-4,none,none⟩ (SystemLink.Rule.whole .branch 4 .signed) (fun _ => "") 0 = .ok ns ∧
      Meant Library.p.plan 0 true ⟨.field 0 1,.pointer,some 0,.constant (-4)⟩ (exports 4) ns) ∧
    ∃ ns, Library.p.plan.direct 0 atom ⟨12,1,2,0,none,none⟩ (SystemLink.Rule.whole .address 8 .wrap) (fun _ => "") 1 = .ok ns ∧
      Meant Library.p.plan 1 false ⟨.field 0 12,.pointer,some 1,.constant 0⟩ (exports 1) ns := by
  refine ⟨⟨_,rfl,?_⟩,⟨_,rfl,?_⟩⟩
  · exact (same_shared Library.p.plan 0 atom ⟨1,4,1,-4,none,none⟩ (fun _ => "") 0 true rfl rfl rfl (by decide) rfl rfl).1
  · exact (same_shared Library.p.plan 0 atom ⟨12,1,2,0,none,none⟩ (fun _ => "") 1 false rfl rfl rfl (by decide) rfl rfl).1

/-- It has no distance to `v`. -/
theorem far_refused : ∀ ns, Library.p.plan.direct 0 atom ⟨12,2,2,-4,none,none⟩ (SystemLink.Rule.whole .relative 4 .signed) (fun _ => "") 1 ≠ .ok ns :=
  no_distance _ _ _ _ _ _ rfl rfl (by decide) rfl

/-- The scan of such a call says the same. -/
theorem call_noted : ∃ b, full_need ⟨Library.cx,⟨1#u64,4294967300#u64,(-4)#i64⟩,4#u32,1#usize,some 0#u32,1#u8⟩ 0#u32 (text Library.code 7#u64) demands_ ⟨1#u32,0#u32⟩ = ok (.Ok 0#usize,b) ∧
    Adds 0#u32 (exports 4) demands_ b :=
  exported_full ⟨rfl,rfl,by decide,by
    obtain ⟨c,run,is⟩ := Scan.Static.code ⟨1#u64,4294967300#u64,(-4)#i64⟩
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (is.trans (by decide +kernel)))⟩ (by decide) _ _ _ (fun _ h => by cases h) (by simp [demands_]; scalar_tac)

/-! ## A program that uses `v` of a library -/

def shared_ : SystemLink.SharedFile := { (default : SystemLink.SharedFile) with
  machine := .x86
  symbols := #[default,{ (default : SystemLink.SharedSymbol) with
    «name» := "v"
    kind := 1
    defined := true
    binding := 1
    value := 4096
    size := 4 }] }
def plan : SystemLink.Plan where
  options := { interp := some "ld.so" }
  atoms := #[atom]
  link := ⟨{files := #[Library.input], libraries := #[shared_], globals := #[{«name» := "f"},{«name» := "v", owner := .shared 0 1}], names := #[#[none,some 0,some 1]], dropped := #[{}]},#[2]⟩

/-- Its word gets the address of the copy, or the loader fills it. -/
theorem word_agrees : ∃ ns, plan.direct 0 atom ⟨12,1,2,0,none,none⟩ (SystemLink.Rule.whole .address 8 .wrap) (fun _ => "") 1 = .ok ns ∧
    Meant plan 1 false ⟨.field 0 12,.pointer,some 1,.constant 0⟩ (wants true 1) ns :=
  ⟨_,rfl,same_plan plan 0 atom ⟨12,1,2,0,none,none⟩ (fun _ => "") 1 (l := 0) (i := 1) rfl rfl rfl (by decide) (by decide) rfl rfl⟩

theorem kinds_agree : (X86.rule 9).bind (·.value.slot) = Scan.Slots.slotKind (Scan.Slots.slotOf 1#u32 9) := Scan.Loop.slot_kinds 1#u32 9 (by decide)

#print axioms shared_agrees
#print axioms far_refused
#print axioms call_noted
#print axioms word_agrees
#print axioms kinds_agree
end ScanPlanExample
