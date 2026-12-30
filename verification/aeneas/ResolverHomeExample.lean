import ResolverHome
import StartupTableExample

/-! `ResolverHome.own` for the program of [StartupTableExample](../StartupTableExample.lean). Its indirect function starts at 0x4000c8, and so does its section. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_symbols
open SystemLink.Meaning (Case File)
open SystemLink.Meaning.DriverNoResolvers.Tests (program places image)
namespace ResolverHomeExample

inductive Model
instance : Foreign Model := by constructor <;> exact Unit
instance : ForeignCalls Model := by constructor <;> (intros; exact fail .panic)

/-- A value whose content doesn't matter. -/
macro "any" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none | exact alloc.vec.Vec.new _
  | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32) | constructor!)

/-- An IFUNC of 8 bytes at the start of section 1. -/
def sym : SymbolValues.Sym := ⟨0#u32,10#u8,0#u8,1#u16,0#u64,8#u64⟩
def object : bald_input_types.ObjectFile (σ := Model) :=
  { (by any : bald_input_types.ObjectFile (σ := Model)) with elf32 := false, symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,sym] (by simp; scalar_tac) }
def text : bald_layout_merge_types.OutputSection (σ := Model) := { (by any : bald_layout_merge_types.OutputSection (σ := Model)) with addr := 0x4000c8#u64, size := 8#u64 }

private theorem at_file (f : File) : ∃ v, section_sym_value object ⟨0#u32,1#u32⟩ (some (1#u32,⟨0xffffffff#u32,0#u64⟩)) (.from [text] (by simp; scalar_tac)) (.from [] (by simp)) ⟨⟨[]⟩,⟨[]⟩⟩ = ok (.Ok v) ∧
    v.val = 0x4000c8 ∧ StartupTable.Own ⟨program 10,places 0x4000c8,f⟩ v.val := by
  have output : bald_layout_placement.PlacementTarget.output_section (0xffffffff#u32 : Std.U32) = ok (some 0#u32) := by
    unfold bald_layout_placement.PlacementTarget.output_section bald_layout_placement.PlacementTarget.MERGE
    simp only [show 0xffffffff#u32 > 2#u32 by decide,ite_true,lift,bind_ok,bald_layout_merge_types.OutputSectionId.from_u32]
    rfl
  have still : bald_layout_placement.Deletions.moves_symbols ⟨⟨[]⟩,⟨[]⟩⟩ = ok false := by
    simp [bald_layout_placement.Deletions.moves_symbols,std.collections.hash.map.HashMap.len,std.collections.hash.set.HashSet.len]
  have row : object.symbols.val[(1#u32 : Std.U32).val]? = some sym := by simp [object]
  have there : (.from [text] (by simp; scalar_tac) : Slice (bald_layout_merge_types.OutputSection (σ := Model))).val[(0#u32 : Std.U32).val]? = some text := by simp
  obtain ⟨v,run,is⟩ := SymbolValues.placed object ⟨0#u32,1#u32⟩ 1#u32 ⟨0xffffffff#u32,0#u64⟩ (.from [text] (by simp; scalar_tac)) (.from [] (by simp)) ⟨⟨[]⟩,⟨[]⟩⟩ row (by decide) rfl still output there
  have base : (places 0x4000c8).base[((0,1) : SystemLink.Meaning.Section)]? = some 0x4000c8 := by
    show ((∅ : Std.HashMap SystemLink.Meaning.Section Nat).insert (0,1) _)[_]? = _
    rw [Std.HashMap.getElem?_insert_self]; rfl
  refine ⟨v,run,is,ResolverHome.own (c := ⟨program 10,places 0x4000c8,f⟩) object ⟨0#u32,1#u32⟩ 1#u32 ⟨0xffffffff#u32,0#u64⟩ _ _ _ row (by decide) rfl still output there (by decide) (f := 0) (j := 1) (g := 0) (n := 1)
    Nat.zero_lt_one Nat.one_lt_two (by with_unfolding_all rfl) (by with_unfolding_all rfl) base run⟩

/-- **The hypotheses of `ResolverHome.own` hold together** for the file of that program. The address is the one in its table. -/
theorem resolver : ∃ (f : File) (v : Std.U64), File.open image (places 0x4000c8).startup = .ok f ∧
    section_sym_value object ⟨0#u32,1#u32⟩ (some (1#u32,⟨0xffffffff#u32,0#u64⟩)) (.from [text] (by simp; scalar_tac)) (.from [] (by simp)) ⟨⟨[]⟩,⟨[]⟩⟩ = ok (.Ok v) ∧
    v.val = 0x4000c8 ∧ StartupTable.Own ⟨program 10,places 0x4000c8,f⟩ v.val := by
  obtain ⟨f,opened,_⟩ := StartupTableExample.resolver
  obtain ⟨v,run,is,own⟩ := at_file f
  exact ⟨f,v,opened,run,is,own⟩

#print axioms resolver
end ResolverHomeExample
