import LayoutTypes

open Aeneas Aeneas.Std Result bald_layout_types bald_layout_types.bald_layout_records
namespace DriverGlobalsViewCases

scoped instance : Foreign Unit := ⟨Unit,Unit,Unit,fun _ => Unit⟩

def rows : alloc.vec.Vec (bald_elf_abi.Sym × Slice Std.U8) :=
  ⟨.from [(⟨0#u32,0#u8,0#u8,1#u16,0#u64,0#u64⟩,.from [97#u8] (by scalar_tac)),
    (⟨0#u32,16#u8,0#u8,1#u16,4#u64,0#u64⟩,.from [102#u8] (by scalar_tac))] (by scalar_tac)⟩

def GlobalsPrefix : Bool :=
  match (GlobalSymbols.new rows 2#usize).match with
  | .ok (some _) => true
  | _ => false

def GlobalsCount : Option Nat := do
  let .ok (some g) := (GlobalSymbols.new rows 1#usize).match | none
  let plan : SymtabPlan (σ := Unit) := ⟨⟨.from [] (by scalar_tac)⟩,g,none⟩
  let .ok (_,n) := (SymtabPlan.globals plan).match | none
  return n.val

theorem tooLong : GlobalSymbols.new rows 3#usize = ok none := by
  simp [GlobalSymbols.new,core.bool.Bool.then_some,rows,alloc.vec.Vec.val,Slice.from_val]

#print axioms tooLong
end DriverGlobalsViewCases
