import HeaderSections
import HeaderHandoverCases

import HeaderSections
import HeaderHandoverCases

/-! The finished layouts of a static program and of a library: each has a note with the processor features, and RELRO. The header writer gets its part of them. -/
open Aeneas Aeneas.Std Result bald_output_header_layout HeaderHandover
namespace HeaderHandoverExample

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none | exact .X86_64 | exact alloc.vec.Vec.new _ | exact Slice.new _ | constructor!)

/-- A layout in which everything is empty. -/
noncomputable def empty : Layout (σ := Unit) := by blank

def title : List Std.U8 := [46#u8,110#u8,111#u8,116#u8,101#u8,46#u8,103#u8,110#u8,117#u8,46#u8,112#u8,114#u8,111#u8,112#u8,101#u8,114#u8,116#u8,121#u8]
def section_ (called : List Std.U8) (small : called.length ≤ Usize.max) (type : Std.U32) (flags addr : Std.U64) : From.Section :=
  { «name» := .from called small, flags, sh_type := type, script_command := none, align := 8#u64, size := 32#u64, entsize := 0#u64
    addr, lma := addr, offset := addr, rank := 0#u16, mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false
    backend_metadata := 0#u8, script_input_policy := 0#u8 }

/-- The note, and a section that RELRO protects: `.dynamic` in the library. -/
def outsecs : List From.Section := [section_ title (by simp [title]; scalar_tac) 7#u32 2#u64 0x338#u64,section_ [] (by simp) 6#u32 3#u64 0x3000#u64]

noncomputable def static : Layout (σ := Unit) := { empty with
  sections := { empty.sections with outsecs := .from outsecs (by simp [outsecs]; scalar_tac), order := .from [0#u32,1#u32] (by simp; scalar_tac) }
  dynamic := { empty.dynamic with relro_addr := 0x3000#u64, relro_offset := 0x3000#u64, relro_size := 0x1000#u64 }
  metadata := { empty.metadata with gnu_property := some ⟨0#u32,.new _⟩ } }

noncomputable def info : bald_layout_types.DynInfo (σ := Unit) := by blank
noncomputable def library : Layout (σ := Unit) := { static with
  dynamic := { static.dynamic with info := some { info with layout := { info.layout with dynamic_sec := 1#u32 } }, shared := true } }

theorem sections_ : static.sections.outsecs.val = outsecs ∧ static.sections.order.val = [0#u32,1#u32] := by
  constructor <;> simp [static]

theorem inside : ∀ id ∈ static.sections.order.val, UScalar.val (ty := .U32) id < static.sections.outsecs.val.length := by
  rw [sections_.1,sections_.2]; decide +kernel

/-- The note is the section with the merged properties. -/
theorem titled {found} (all_ : static.metadata.gnu_property.isSome → found = none → ∀ id ∈ static.sections.order.val, ∀ o,
      static.sections.outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o)
    (p : Property static.sections.order.val static.sections.outsecs.val found) : found = some 0#u32 := by
  rw [sections_.1,sections_.2] at all_ p
  cases found with
  | none => exact absurd ⟨by decide +kernel,by decide +kernel⟩ (all_ rfl rfl 0#u32 (by simp) _ rfl)
  | some id =>
    obtain ⟨mem,o,at_,-,name_⟩ := p id rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := Option.some.inj (show some (section_ [] (by simp) 6#u32 3#u64 0x3000#u64) = some o from at_)
    exact absurd name_ (by decide +kernel)

/-- **The library**: PT_DYNAMIC leads to section 1 and PT_GNU_PROPERTY to section 0. -/
theorem given_library : of library = ok (HeaderSections.passed library (some 0#u32)) ∧
    (HeaderSections.passed library (some 0#u32)).dynamic = some ⟨none,some 1#u32⟩ := by
  obtain ⟨found,run,-,p,all_⟩ := HeaderSections.all (x := library) ⟨rfl,inside,by rintro i ⟨⟩; exact inside 1#u32 (by rw [sections_.2]; simp)⟩
  obtain rfl := titled all_ p
  refine ⟨run,?_⟩
  have size : (outsecs[1]?).any (·.size.val ≠ 0) = true := by decide +kernel
  simp only [HeaderSections.passed,HeaderSections.tables]
  have : HeaderSections.dynamic library = some 1#u32 := by
    unfold HeaderSections.dynamic
    show (if (static.sections.outsecs.val[1]?).any (·.size.val ≠ 0) then some 1#u32 else none) = _
    rw [sections_.1,size]; rfl
  rw [this]; rfl

/-- **The static program.** -/
theorem given_static : ∃ found, of static = ok (written static found) ∧
    ∀ id s, (given (written static found)).gnu_property_sec = some id → (given (written static found)).outsecs.val[UScalar.val (ty := .U32) id]? = some s → s.flags.val &&& 2 ≠ 0 := by
  obtain ⟨found,run,-,p⟩ := handed (x := static) ⟨rfl,rfl,rfl,inside⟩
  exact ⟨found,run,merged p⟩

/-- The addresses of the static program: the note is in the first LOAD, and RELRO starts with the second. -/
def addresses : BaldStage.Addresses where
  outputs := []
  segments := [⟨4#u32,0#usize,0#usize,0#u64,0#u64,0#u64,0x358#u64,0x358#u64,0x1000#u64⟩,⟨6#u32,1#usize,1#usize,0x3000#u64,0x3000#u64,0x3000#u64,0x20#u64,0x1000#u64,0x1000#u64⟩]
  page := 0x1000
  tls := none
  index := none
  headers := 0x318
  finish := 0x3020
  values _ _ := 0
  entry := 0

theorem fence_ (found) : LayoutRows.Protected (given (written static found)) addresses :=
  fenced fun _ => by
    show LayoutStage.Fence addresses 0x3000 0x3000
    refine ⟨by simp [addresses],⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),by decide +kernel,by decide +kernel⟩,?_⟩
    simp only [BaldStage.Addresses.loads,addresses,List.map_cons,List.map_nil,List.forall_mem_cons]
    exact ⟨by decide +kernel,by decide +kernel,by simp⟩

#print axioms fence_
#print axioms given_library
#print axioms given_static
end HeaderHandoverExample
