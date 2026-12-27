import DriverClashesBridgeWalk
import DriverClashesBridgeSample
import SymbolStepCases

open Aeneas Aeneas.Std bald_resolve_walk SymbolStepCases
namespace DriverClashesBridge.Walk
open Sample

def inputs (a b : Std.U16) (l r : Std.U32) : Inputs (σ := Unit) :=
  let z : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
  let sym := fun i => { symbol 16#u8 with st_shndx := i, st_value := 7#u64 }
  let obj := fun bits => { file 0#u32 z with gsym_meta := list [⟨1#u32,bits,0#u64,0#u64⟩] (by simp) }
  let first := { obj l with first_global := 1#usize, symbols := list [z,sym a] (by simp) }
  let second := { obj r with first_global := 2#usize, symbols := list [z,z,sym b] (by simp) }
  ⟨list [first,second] (by simp),list [none,none],⟨false,false⟩⟩

theorem matched {R : Type} (a b : Std.U16) (l r : Std.U32)
    (p : Reporter (Sample.files a b l r) (Slice Std.U8) R) :
    LinkReference.Equivalence.DriverProductionDuplicate.Clashes (inputs a b l r)
      (hear p (σ := Unit) (fun _ => x)) p.vector ∧
    ∀ c, (hear p (σ := Unit) (fun _ => x)).report c
      { fresh with «def» := .Section ⟨0#u32,1#u32⟩, rank := 3#u8 }
      1#usize 2#usize ⟨false⟩ = p.report c arg 1#usize 2#usize false :=
  ⟨clashes p _ rfl _,fun _ => rfl⟩

#print axioms matched
end DriverClashesBridge.Walk
