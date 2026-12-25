import ScriptResolvers
import LinkerRows

/-! A small library for the theorems about the rows of `.dynsym`, so that their assumptions can hold together. It has a variable of 8 bytes, an
indirect function, a function of another library, and a symbol of the linker, all with one section at 4096. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry
open bald_resolve_types (Global)
open PartialLoop (Gives)
namespace RowsWitness
set_option maxRecDepth 8192

/-- A world in which addresses look up themselves and no symbol is an alias. -/
inductive World : Type

instance kinds : Foreign World := by constructor <;> first | exact Unit | exact fun _ => Unit

instance : Calls World where
  function0 _ := ok (.from [] (by simp))
  function1 _ _ _ := ok none
  function2 n := ok n
  function3 _ value _ _ _ _ := ok value
  function4 text _ := ok text
  function5 _ _ := ok none
  function6 _ _ _ := ok 1#u8

/-- Nothing in every table. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact ([] : List _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact ()
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.map.HashMap _ _)
  | exact (⟨[]⟩ : std.collections.hash.set.HashSet _) | constructor!)

def base : Records (σ := World) := by blank
def anyGlobal : Global (σ := World) := by blank
def anyFile : bald_input_types.ObjectFile (σ := World) := by blank
def anySection : bald_layout_merge_types.OutputSection (σ := World) := by blank

/-- One item for a slice. -/
macro "few" "[" xs:term,* "]" : term => `(Slice.from [$xs,*] (by simp; scalar_tac))
macro "many" "[" xs:term,* "]" : term => `(alloc.vec.Vec.from [$xs,*] (by simp; scalar_tac))

def variable_ : bald_elf_abi.Sym := ⟨0#u32,17#u8,0#u8,1#u16,0#u64,8#u64⟩
def function : bald_elf_abi.Sym := ⟨0#u32,26#u8,0#u8,1#u16,16#u64,4#u64⟩

def object : bald_input_types.ObjectFile (σ := World) := { anyFile with symbols := few [variable_,function] }
def called : Global (σ := World) := { anyGlobal with «def» := .Section ⟨0#u32,1#u32⟩ }

def record : Records (σ := World) := { base with
  files := few [object]
  resolution := { base.resolution with
    globals := many [{ anyGlobal with «def» := .Section ⟨0#u32,0#u32⟩ },called,
      { anyGlobal with «def» := .Dynamic 0#u32 2#u8 4#u64 false },{ anyGlobal with «def» := .LinkerDefined }]
    values := many [4096#u64,4112#u64,0#u64,4096#u64] }
  layout := { base.layout with
    dynamic := { base.layout.dynamic with shared := true }
    sections := { base.layout.sections with
      placements := many [few [⟨0#u32,0#u64⟩,⟨4294967295#u32,0#u64⟩]]
      outsecs := many [{ anySection with addr := 4096#u64, flags := 2#u64 }] } }
  dynamic := { base.dynamic with dynstr := many [0#u8] }
  sec_shndx := few [1#u16]
  by_addr := few [(4096#u64,8192#u64,1#u16)] }

def row (gidx : bald_input_types.GlobalId) : Option (List Nat) :=
  match (Records.entry record gidx 0#u32).match with
  | .ok (.Ok s) => some [s.st_name.val,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val]
  | _ => none

-- Bald's code gives these four rows.
#guard row 0#u32 = some [0,17,0,1,4096,8]
#guard row 1#u32 = some [0,26,0,1,4112,4]
#guard row 2#u32 = some [0,18,0,0,0,0]
#guard row 3#u32 = some [0,16,0,1,4096,0]

theorem plain (gidx : bald_input_types.GlobalId) : DynamicRows.Plain record gidx := ⟨rfl,rfl,rfl⟩

theorem no_alias (gidx : bald_input_types.GlobalId) : bald_resolve_types.Resolution.is_defsym_alias record.resolution gidx = ok false := by
  unfold bald_resolve_types.Resolution.is_defsym_alias
  simp [alloc.vec.Vec.is_empty,record,base]

/-- The variable, from `DynamicRows.defined`. -/
theorem variable_row : Gives (Records.entry record 0#u32 0#u32) fun x => ∀ sym, x = .Ok sym → sym.st_value = DynamicRows.home record 0#u32 variable_ :=
  Gives.imp (DynamicRows.defined record 0#u32 0#u32 _ (plain _) rfl rfl rfl rfl (by decide) (no_alias _)) fun _ h sym eq => (h sym eq).2.2.1

/-- The indirect function, from `IndirectRows.indirect`. -/
theorem function_row : Gives (Records.entry record 1#u32 0#u32) fun x => ∀ sym, x = .Ok sym →
    ∃ resolver, ifunc_resolver record.layout object ⟨0#u32,1#u32⟩ function = ok resolver ∧
      IndirectRows.Row record 1#u32 called object ⟨0#u32,1#u32⟩ function resolver sym.st_info sym.st_shndx sym.st_size sym.st_value :=
  Gives.imp (IndirectRows.indirect record 1#u32 0#u32 _ (plain _) rfl rfl rfl rfl (by decide) (no_alias _)) fun _ h sym eq =>
    let ⟨_,_,v,a,b,_⟩ := h sym eq; ⟨v,a,b⟩

/-- The function of the other library, from `DynamicRows.imported`. -/
theorem import_row : Gives (Records.entry record 2#u32 0#u32) fun x => ∀ sym, x = .Ok sym → sym.st_shndx = 0#u16 :=
  Gives.imp (DynamicRows.imported record 2#u32 0#u32 _ (plain _) rfl rfl rfl (by simp [anyGlobal]) (by decide)) fun _ h sym eq => (h sym eq).2.1

theorem pointer : Gives (Records.global_pointer_section record) (· ≠ 0#u16) := by
  unfold Records.global_pointer_section
  refine Gives.step fun _ _ => Gives.step fun ⟨o,_⟩ _ => ?_
  cases o with
  | none => exact Gives.ret (by decide)
  | some i =>
    intro n ran
    change Slice.index_usize record.sec_shndx i = _ at ran
    unfold Slice.index_usize at ran
    split at ran
    · simp at ran
    · rename_i x eq
      obtain rfl : x = n := by simpa using ran
      have : x ∈ [1#u16] := List.mem_of_getElem? (i := i.val) (by simpa [record,Slice.from_val] using eq)
      rw [List.mem_singleton.mp this]; decide

theorem no_marker (i : Std.Usize) (n : Std.U16) (at_ : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.GlobalId)
    bald_input_types.GlobalId.Insts.CoreCmpEq record.marker_sections 3#u32 = ok (some (some i))) : Slice.index_usize record.sec_shndx i = ok n → n ≠ 0#u16 := by
  rw [DynamicRows.got] at at_
  simp [DynamicRows.find,record,base] at at_

theorem all_defined (i : Std.Usize) : core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd
    (alloc.vec.Vec.deref record.resolution.undefined_assigned) 3#u32 ≠ ok (.Ok i) := by
  intro found
  have : core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref record.resolution.undefined_assigned) 3#u32 =
      ok (.Err 0#usize) := by
    have empty : (alloc.vec.Vec.deref record.resolution.undefined_assigned).val = [] := Slice.from_val _ _
    unfold core.slice.Slice.binary_search core.slice.Slice.binary_search_by core.slice.Slice.binary_search_by.search
    simp [empty]
    rfl
  rw [this] at found
  simp at found

/-- The symbol of the linker, from `LinkerRows.kept`. No script leaves anything undefined, so it has a section. -/
theorem linker_row : Gives (Records.entry record 3#u32 0#u32) fun x => ∀ sym, x = .Ok sym → sym.st_shndx ≠ 0#u16 := by
  refine Gives.imp (LinkerRows.kept record (by simp [record,Slice.from_val]) 3#u32 0#u32 _ (plain _) rfl rfl no_marker pointer) fun _ h sym eq zero => ?_
  obtain ⟨i,found⟩ := h sym eq zero
  exact all_defined i found

/-- No symbol is an alias or has a resolver of a script, from `ScriptResolvers.resolvers_is`. -/
theorem no_resolver : Gives (Records.resolvers record 1#u32 called) fun both => both = (none,none) := by
  refine Gives.imp (ScriptResolvers.resolvers_is record 1#u32 _ rfl rfl) fun ⟨a,s⟩ ⟨x,y⟩ => ?_
  cases s with
  | none => exact Prod.ext x rfl
  | some v => cases (y.given v rfl).1

#print axioms variable_row
#print axioms function_row
#print axioms import_row
#print axioms linker_row
#print axioms no_resolver
end RowsWitness
