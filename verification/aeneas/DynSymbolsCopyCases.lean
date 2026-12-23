import OutputDynSymbols

/-! A copy of three bytes. -/
open Aeneas Aeneas.Std Result bald_output_dyn_symbols
namespace DynSymbolsCopyCases

def CopyPieces : Option (List Nat) :=
  match (par_copy .alone (Array.to_slice (Array.repeat 3#usize 0#u8))
      (Array.to_slice (Array.make 3#usize [1#u8,2#u8,3#u8]))).match with
  | .ok out => some (out.val.map UScalar.val)
  | _ => none

end DynSymbolsCopyCases
