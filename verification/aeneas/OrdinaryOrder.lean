import LayoutAssignSectionOrder

/-! Which x86-64 links get their sections in the order of `bald_layout_default_order`, and with which rules for the ranks. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
namespace OrdinaryOrder
variable {σ : Type} [Foreign σ]

/-- `--rosegment` asks for one segment of read-only data. It only counts if code gets pages of its own. -/
def joins (c : bald_layout_control.LayoutControl) : Prop :=
  c.gnu_rosegment = true ∧ (c.separate_code = some .Loadable ∨ c.separate_code = some .Code ∨ c.separate_code = none ∧ c.ld_lld = false)

/-- GNU mode without a linker script, an address for a section or for large data, a list with an order of the sections, or `--rosegment`.
The headers are in the image. -/
structure Plain (o : OrderOptions (σ := σ)) : Prop where
  gnu : o.lld = false
  script : o.script = none
  starts : o.section_start.val = []
  order : o.control.section_order.val = []
  ldata : o.control.ldata_segment = none
  rodata : ¬ joins o.control
  headers : o.headerless = false

private theorem family : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by
  simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
private theorem power : bald_elf_types.Arch.is_ppc64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_ppc64]

/-- **The links that this order is for.** -/
theorem order_route (o : OrderOptions (σ := σ)) (arch : o.arch = .X86_64) :
    ∃ b, ordinary.applies o = ok b ∧ (b = true ↔ Plain o) := by
  have none_ {α : Type} (x : Option α) : core.option.Option.is_none x = decide (x = none) := by cases x <;> simp
  have empty : core.slice.Slice.is_empty o.section_start = ok (decide (o.section_start.val = [])) := by
    unfold core.slice.Slice.is_empty; cases h : o.section_start.val <;> simp [h]
  have empty' : alloc.vec.Vec.is_empty o.control.section_order = ok (decide (o.control.section_order.val = [])) := by
    unfold alloc.vec.Vec.is_empty; cases h : o.control.section_order.val <;> simp [h]
  have apart : ∃ s, bald_layout_control.LayoutControl.script_separate_code o.control .X86_64 = ok s ∧
      (joins o.control ↔ o.control.gnu_rosegment = true ∧ s = true) := by
    unfold bald_layout_control.LayoutControl.script_separate_code joins
    rcases h : o.control.separate_code with _ | (_ | _ | _) <;> cases l : o.control.ld_lld <;> simp [family]
  obtain ⟨s,separate,joins_⟩ := apart
  have plain : Plain o ↔ o.lld = false ∧ o.script = none ∧ o.section_start.val = [] ∧ o.control.section_order.val = [] ∧
      o.control.ldata_segment = none ∧ ¬ (o.control.gnu_rosegment = true ∧ s = true) ∧ o.headerless = false := by
    rw [← joins_]
    exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
  rw [plain]
  unfold ordinary.applies
  simp only [none_,empty,empty',bind_ok,arch,separate,power]
  by_cases b : o.script = none <;> by_cases c : o.section_start.val = [] <;> by_cases d : o.control.section_order.val = [] <;>
    by_cases e : o.control.ldata_segment = none <;> cases o.lld <;> cases o.control.gnu_rosegment <;> cases s <;> cases o.headerless <;>
    simp [b,c,d,e]

/-- **The rules** are those of an x86-64 link without a script. -/
theorem rules_route (o : OrderOptions (σ := σ)) (arch : o.arch = .X86_64) (plain : Plain o) :
    ordinary.rules o = ok { lld := false, now := o.now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false } := by
  simp [ordinary.rules,arch,power,plain.gnu,plain.script,bald_elf_types.Arch.is_aarch64]

#print axioms order_route
#print axioms rules_route
end OrdinaryOrder
