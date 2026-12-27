import ElfReservedSymbols

/-! An empty table distinguishes the identity test from an attempted
index. The machine number is read from the extracted ELF crate. -/
open Aeneas Aeneas.Std Result bald_elf_reserved_symbols
namespace DriverReservedStateCases

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit

def state : bald_resolve_types.Resolution (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

def ReservedMachine : Nat := bald_elf_types.EM_X86_64.val

def ReservedSelf : Bool :=
  match (dynamic.is_null state 0#u32 0#u32).match with
  | .ok false => true
  | _ => false

end DriverReservedStateCases
