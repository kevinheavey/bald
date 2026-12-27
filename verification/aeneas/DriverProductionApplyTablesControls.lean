import DriverProductionApplyTablesAllocated

/-! Real map lookups, arbitrary symbol rows, and a failing tombstone
handler. Test both sides of the allocation guard. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_input_types bald_output_apply_types
namespace DriverProductionApplyTables.Controls

inductive Model where
  | mk

local instance : Foreign Model := by
  constructor
  case type30 => exact std.collections.hash.map.HashMap InputSectionId Unit
  all_goals exact Unit

local instance : ForeignCalls Model := by
  constructor
  case function15 => exact fun _ => ok false
  case function19 =>
    exact fun m k => std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket InputSectionId) InputSectionId.Insts.CoreCmpEq m k
  case function20 => exact fun m => m.is_empty
  case function32 => exact fun _ => ok ()
  all_goals intros; exact fail .panic

def maps : DeletionMap Model := ⟨id, fun _ => rfl, fun _ _ => rfl⟩

theorem hit (key : InputSectionId) :
    bald_layout_placement.Deletions.is_empty (maps.make ⟨[(key, ())]⟩) = ok false := by
  rw [maps.empty]; rfl

variable (l : RelocationLayout (σ := Model))

theorem noTombstones (obj : ObjectFile (σ := Model)) : ¬ Returns l := by
  intro ret
  obtain ⟨_, bad⟩ := ret.tomb obj 0#u32
  change fail .panic = ok _ at bad
  simp at bad

theorem live (f : File Model) (j : Job) (h : bald_elf_abi.Shdr)
    (file : j.section.file = 0#u32) (header : f.obj.sections.val[j.section.section.val]? = some h)
    (code : h.sh_flags = 6#u64) (r : bald_resolve_types.Resolution (σ := Model))
    (src : Slice Std.U8) (base : Std.Usize) :
    let view := snapshot {} maps (.from [f] (by simp; scalar_tac)) l
    ∃ S, Section.new false false j f.obj r view src base = ok S ∧ Initialized S view j f base := by
  have calls : Queries l := ⟨⟨false, rfl⟩, ⟨(), rfl⟩⟩
  exact (allocated (o := {}) (files := Slice.from [f] (by simp; scalar_tac))
    (j := j) rfl rfl calls (by simp [file]) header (by rw [code]; decide) maps r src base).2.2

theorem debug (j : Job) (obj : ObjectFile (σ := Model)) :
    find_tombstone j obj l false = ok none ∧ find_tombstone j obj l true = fail .panic := by
  have fails : bald_output_apply_routing.discarded.tombstone obj j.section.section l.dead_reloc l.lld = fail .panic := rfl
  exact ⟨rfl, by simp [find_tombstone, InputSectionId.impl.section, fails]⟩

#print axioms hit
#print axioms noTombstones
#print axioms live
#print axioms debug

end DriverProductionApplyTables.Controls
