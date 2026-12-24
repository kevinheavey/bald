import OutputDynSymbols

/-! A copy of three bytes, and a small symbol table. -/
open Aeneas Aeneas.Std Result bald_output_dyn_symbols
namespace DynSymbolsCopyCases

def CopyPieces : Option (List Nat) :=
  match (par_copy .alone (Array.to_slice (Array.repeat 3#usize 0#u8))
      (Array.to_slice (Array.make 3#usize [1#u8,2#u8,3#u8]))).match with
  | .ok out => some (out.val.map UScalar.val)
  | _ => none

def symbol (n : Std.U32) : bald_elf_abi.Sym := ⟨n,0#u8,0#u8,0#u16,0#u64,0#u64⟩

def ofAlias : core.ops.function.Fn Unit bald_layout_types.CopyAlias (core.result.Result bald_elf_abi.Sym anyhow.Error) where
  FnMutInst := { FnOnceInst := ⟨fun _ a => ok (.Ok (symbol a.«name»))⟩, call_mut := fun _ a => ok (.Ok (symbol a.«name»),()) }
  call _ a := ok (.Ok (symbol a.«name»))

def ordinary : core.ops.function.FnMut Unit (Std.Usize × Std.Usize) (core.result.Result bald_elf_abi.Sym anyhow.Error) where
  FnOnceInst := ⟨fun _ p => ok (.Ok (symbol (UScalar.cast .U32 p.1)))⟩
  call_mut _ p := ok (.Ok (symbol (UScalar.cast .U32 p.1)),())

/-- Rows 1 to 4 with an alias in row 2. -/
def AliasRow : Option (List Nat) :=
  match (fill_rows ofAlias ordinary (Array.to_slice (Array.repeat 4#usize (symbol 9#u32))) 1#usize
      (Array.to_slice (Array.make 1#usize [⟨100#u32,0#u32,2#u32,0#u8,false,false,0#u64⟩])) () ()).match with
  | .ok (.Ok (),rows) => some (rows.val.map fun s => s.st_name.val)
  | _ => none

end DynSymbolsCopyCases
