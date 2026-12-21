import LinkDispatchLookup

/-! A concrete witness for a real SIZE lookup. The referring symbol
maps to a global ID, then to the defining object's symbol at index 1.
Fields unrelated to the query are arbitrary. -/
open Aeneas Aeneas.Std Result Direct
open Direct.bald_output_apply_types Direct.bald_input_types Direct.bald_resolve_types
namespace LinkReference.Dispatch.Sizes.Example
set_option linter.concreteInstances false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def one {α : Type} (v : α) : Slice α := ⟨1,.cons v .nil,by scalar_tac⟩

private def emptyGlobal : Global := by
  repeat' first | exact default | exact ⟨0⟩ | constructor!

private def header : bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,2#u64,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩

private def null : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
private def symbol (z : Std.U64) : bald_elf_abi.Sym := ⟨1#u32,17#u8,0#u8,1#u16,0#u64,z⟩
private def dest : InputSymbolId := ⟨0#u32,1#u32⟩
private def selectedGlobal := {emptyGlobal with «def» := .Section dest}
def row := one (0#u32 : GlobalId)

def source (o : ObjectFile) (n : Std.U32) :=
  { o with sections := one header, first_global := index n }

def owner (o : ObjectFile) (z : Std.U64) :=
  { o with symbols := ⟨2,.cons null (.cons (symbol z) .nil),by scalar_tac⟩ }

def resolution (r : Resolution) :=
  { r with
    file_globals := ⟨1,.cons row .nil,by scalar_tac⟩
    globals := ⟨1,.cons selectedGlobal .nil,by scalar_tac⟩
    defsym_aliases := ⟨0,.nil,Nat.zero_le _⟩ }

def layout (l : RelocationLayout) (o : ObjectFile) (z : Std.U64) :=
  { l with
    arch := .X86_64, lld := false, shared := false, pie := false, dynamic := none, unapplied := none
    files := one (owner o z)
    global_flags := one 0#u8
    deletions := { l.deletions with «map» := ⟨0⟩ } }

private theorem zero : (index 0#u32).val = 0 := by unfold index; scalar_tac

theorem site (l : RelocationLayout) (o : ObjectFile) (z : Std.U64) (n : Std.U32) :
    Site (layout l o z) (source o n) 0#u32 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,header,?_⟩
  change [header][(index 0#u32).val]? = _
  rw [zero]; rfl

theorem tables [Calls] (l : RelocationLayout) (o : ObjectFile) (r : Resolution)
    (n : Std.U32) (z : Std.U64) :
    Tables (layout l o z) (source o n) (resolution r) ⟨0#u32,n⟩ z := by
  refine .fromGlobal (gi := 0#u32) (g := selectedGlobal) ?_ ?_ rfl ?_
  · refine ⟨Nat.le_refl _,⟨row,?_,?_⟩,?_⟩
    · change [row][(index 0#u32).val]? = _
      rw [zero]; rfl
    · change [0#u32][(index n).val - (index n).val]? = _
      rw [Nat.sub_self]; rfl
    · change [selectedGlobal][(index 0#u32).val]? = _
      rw [zero]; rfl
  · refine .defined (dest := dest) (file := owner o z) ?_ ⟨symbol z,?_,rfl⟩
    · change [owner o z][(index 0#u32).val]? = _
      rw [zero]; rfl
    · have h : (index 1#u32).val = 1 := by unfold index; scalar_tac
      change [null,symbol z][(index 1#u32).val]? = _
      rw [h]; rfl
  · refine ⟨0#u8,?_,by decide⟩
    change [0#u8][(index 0#u32).val]? = _
    rw [zero]; rfl

end LinkReference.Dispatch.Sizes.Example
