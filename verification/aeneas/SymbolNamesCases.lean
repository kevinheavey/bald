import LayoutDynInfo

/-! A name in a small string table. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_info
namespace SymbolNamesCases

/-- The name `ab` goes behind the empty string. -/
def AddedName : Option (Nat × List Nat) :=
  match (dynsym.append_name (.from [0#u8] (by simp; scalar_tac)) (Slice.from [97#u8,98#u8] (by simp; scalar_tac))).match with
  | .ok (at_,table) => some (UScalar.val (ty := .U32) at_,table.val.map UScalar.val)
  | _ => none

/-- The rows of the globals 0 and 1, which stand in the table the other way round. -/
def NumberedRows : Option (List Nat) :=
  match (dynsym.number_rows (.Dense (.from [0#u32,0#u32] (by simp; scalar_tac))) (Slice.from [1#u32,0#u32] (by simp; scalar_tac))).match with
  | .ok (.Dense v) => some (v.val.map fun d => UScalar.val (ty := .U32) d)
  | _ => none

private def five : core.ops.function.Fn Unit bald_input_types.GlobalId Bool where
  FnMutInst := ⟨⟨fun _ g => ok (g = (5#u32 : Std.U32))⟩,fun _ g => ok (g = (5#u32 : Std.U32),())⟩
  call _ g := ok (g = (5#u32 : Std.U32))

/-- The undefined symbol 1, the symbol 2 with a PLT address, and the exports 4 and 5. The hash tables leave out 5. -/
def SequencedSymbols : Option (List Nat) :=
  match (dynsym.symbol_order five (Slice.from [1#u32] (by simp; scalar_tac)) (Slice.from [2#u32] (by simp; scalar_tac)) (Slice.from [] (by simp))
      (Slice.from [4#u32,5#u32] (by simp; scalar_tac)) true ()).match with
  | .ok v => some (v.val.map fun g => UScalar.val (ty := .U32) g)
  | _ => none

/-- Where the names `ab` and `c` go behind the empty string, and where they end. -/
def PlacedNames : Option (List Nat × Nat) :=
  match (dynsym.place_names (Slice.from [Slice.from [97#u8,98#u8] (by simp; scalar_tac),Slice.from [99#u8] (by simp; scalar_tac)] (by simp; scalar_tac)) 1#usize).match with
  | .ok (at_,next) => some (at_.val.map fun o => UScalar.val (ty := .U32) o,next.val)
  | _ => none

end SymbolNamesCases
