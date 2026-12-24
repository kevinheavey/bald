import MachoRead

/-! Relocation tables with a fault in how their records are joined. -/
open Aeneas Aeneas.Std Result bald_macho_read bald_macho_read.pairs
namespace MachoPairCases

/-- The iterator's first items, by their place, addend and whether they are the second half of a pair. -/
def items : Nat → PairedRelocations → List (Nat × Int × Bool)
  | 0, _ => []
  | n + 1, it =>
    match (PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next it).match with
    | .ok (some x,it) =>
      (x.index.val,(x.explicit_addend.map (·.value.val)).getD 0,match x.pairing with | .Minuend => true | _ => false) :: items n it
    | _ => []

def table (cpu : Std.I32) (records : Std.Array bald_macho_types.RelocationInfo 2#usize) : Option (List (Nat × Int × Bool)) :=
  match (paired_relocations (Array.to_slice records) cpu).match with
  | .ok it => some (items 3 it)
  | _ => none

/-- An addend of -16 for the call after it. -/
def MachoPairAddend := table 0x100000c#i32 (Array.make 2#usize [⟨0#i32,0xa4fffff0#u32⟩,⟨0#i32,0x2d000001#u32⟩])
/-- A difference on x86-64. -/
def MachoPairHalf := table 0x1000007#i32 (Array.make 2#usize [⟨0#i32,0x5e000001#u32⟩,⟨0#i32,0x0e000002#u32⟩])

end MachoPairCases
