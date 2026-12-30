import GnuProperties

/-! What Bald keeps of the processor features of two inputs, of which the second has another property too. -/
open Aeneas Aeneas.Std Result bald_gnu_properties
namespace PropertyMergeCases

/-- The bits that both inputs have, if any input has the property. -/
def kept (rows : List (Std.U32 × Std.U32 × Std.U32)) : Option Nat :=
  let all : Result Std.U32 := do
    let m ← rows.foldlM (fun (m : Merged) (r : Std.U32 × Std.U32 × Std.U32) => do let (_,m) ← Merged.add m r.1 r.2.1 r.2.2 (true,false,false); ok m) (⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ : Merged)
    match m.and_props.entries.find? fun e => decide (e.1 = 0xc0000002#u32) with
    | some e => bald_gnu_property_fold.Shared.finish e.2 2#usize
    | none => fail .panic
  match all.match with
  | .ok v => some v.val
  | _ => none

/-- The first input has IBT and SHSTK, the second only IBT, and the level of x86-64 that it uses. -/
def PropertyMergeClass : Option Nat := kept [(0#u32,0xc0000002#u32,3#u32),(1#u32,0xc0010002#u32,2#u32),(1#u32,0xc0000002#u32,1#u32)]
/-- Both have both, and the second says so in two notes. -/
def PropertyMergeOrder : Option Nat := kept [(0#u32,0xc0000002#u32,3#u32),(1#u32,0xc0000002#u32,1#u32),(1#u32,0xc0000002#u32,2#u32)]
/-- The type of the features is the first of its class. -/
def PropertyMergeRange : Option Nat := kept [(0#u32,0xc0000002#u32,1#u32),(1#u32,0xc0000002#u32,1#u32)]

end PropertyMergeCases
