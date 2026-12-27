import DriverHeaderShape

/-! Count is recomputed by the translated plan. Changing the count
to that of the other strip mode cannot be repaired by resizing the file. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderShape
open DriverProductionExtent

theorem wrongCount {r : Request} {z : Sized} (d : Directory r z)
    (notes : bald_output_notes.NoteLayout) (own : Slice NoteBytes.Own) (elf : HeaderStage.Layout)
    (n : Nat) :
    ¬ HeaderPlan.Shaped { z.work r notes own elf with shnum := word (rowCount {r with strip := !r.strip}) } n := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,count,_⟩ := h.planned
  obtain ⟨_,_,_,_,_,_,_,actual,_⟩ := d.calls
  have eq : z.count = word (rowCount {r with strip := !r.strip}) :=
    Result.ok_injective (actual.symm.trans count)
  have rows := d.rows
  rw [eq] at rows
  unfold rowCount at rows
  dsimp only at rows
  have small := d.order
  rw [val_word (by split <;> omega)] at rows
  cases e : r.strip <;> simp [e] at rows

namespace Controls
open LoadStage

-- Only the projected section coordinates inspected by this test.
-- Sizes from DriverPcWritable.sizes, locations from the forward route
-- in DriverPcWritable.Controls.observe. No claims about segment construction.
private def host (nm : Slice Std.U8) (flags size addr off : Std.U64) (kind : Std.U32) :
    Step.Section :=
  { «name» := nm, flags, sh_type := kind, script_command := none, align := 1#u64,
    size, entsize := 0#u64, addr, lma := addr, offset := off, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def sections :=
  [host (.from [46#u8,116#u8,101#u8,120#u8,116#u8] (by scalar_tac)) 6#u64 9#u64 0x401000#u64 4096#u64 1#u32,
   host (.from [46#u8,100#u8,97#u8,116#u8,97#u8] (by scalar_tac)) 3#u64 2#u64 0x402000#u64 8192#u64 1#u32,
   host (.from [46#u8,98#u8,115#u8,115#u8] (by scalar_tac)) 3#u64 0#u64 0x402002#u64 8194#u64 8#u32]

theorem inputs : sections.map fields = pcFields := by rw [pcSizes]; rfl

-- Exercise nonzero symbol counts and both name lists when unstripped.
private def input (strip : Bool) : Request :=
  { tail := { arch := .X86_64, lld := false, dynamic_tables := none, plt_relocations := none,
              outsecs := .from ((sections.map staged).map asHeader) (by simp [sections]; scalar_tac),
              order := .from [0#u32,1#u32,2#u32] (by scalar_tac),
              emit_relocs := Slice.new _, link_order_targets := Slice.new _,
              verneed_count := 0#usize, verdef_count := 0#usize },
    dataEnd := 8194#u64, strip, locals := 1, globals := 1, localGlobals := 0,
    localNames := [3], globalNames := [4] }

private def observed (strip : Bool) (bss := true) : Option (List Nat) :=
  let r := input strip
  let ids := if bss then r.tail.order else .from [0#u32,1#u32] (by scalar_tac)
  match (run {r with tail.order := ids}).match with
  | .ok z => some [z.tables.symtab_off.val,z.plan.shstrtab_off.val,z.plan.shstrtab.val.length,
      z.plan.shoff.val,z.count.val,z.size.val]
  | _ => none

#guard observed true == some [8200,8200,28,8232,5,8552]
#guard observed false == some [8200,8280,44,8328,7,8776]

#guard observed true false == some [8200,8200,23,8224,4,8480]
#guard observed false false == some [8200,8280,39,8320,6,8704]

theorem possible (seed : BaldStage.Addresses) (strip : Bool) :
    ∃ z, run (input strip) = ok z ∧ Directory (input strip) z ∧ z.size.val ≤ Std.Usize.max ∧
      ∀ notes own elf, HeaderPlan.Shaped (z.work (input strip) notes own elf) z.size.val := by
  let a := {seed with outputs := sections.map staged, finish := 8194}
  have ready : (input strip).Ready a := by
    refine ⟨limits rfl rfl (Nat.le_refl _) (Nat.le_refl _) (by cases strip <;> decide)
      (fun _ => by cases strip <;> decide),Nat.le_refl _,?_,?_⟩

    · intro i mem
      change i ∈ [0#u32,1#u32,2#u32] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> cases strip <;> decide
    · intro i mem s eq _
      change ((sections.map staged).map asHeader)[SectionRows.number i]? = some s at eq
      rw [List.getElem?_map] at eq
      obtain ⟨o,found,rfl⟩ := Option.map_eq_some_iff.mp eq
      refine ⟨o,found,rfl,rfl,?_⟩
      change o.offset.val + o.size.val ≤ 8194
      change i ∈ [0#u32,1#u32,2#u32] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;>
        rw [List.getElem?_eq_getElem (by decide)] at found <;>
        obtain rfl := Option.some.inj found <;> decide
  obtain ⟨z,call,h⟩ := plan ready
  exact ⟨z,call,directory ready rfl (.inl rfl) rfl call h.symbols h.strings h.names h.rows,h.fits.1,h.shaped⟩

#print axioms inputs
#print axioms possible
#print axioms wrongCount
end Controls
end DriverHeaderShape
