import WidthImports

/-! The fixed prefix names env.__linear_memory and ends with the
memory import tag. The length bytes also rule out shifted matches
inside another import's names. -/
open Aeneas Aeneas.Std Result width
namespace Wasm.Width

def clang : Std.Array Std.U8 21#usize :=
  Std.Array.make 21#usize [
    3#u8,101#u8,110#u8,118#u8,15#u8,95#u8,95#u8,108#u8,105#u8,110#u8,101#u8,
    97#u8,114#u8,95#u8,109#u8,101#u8,109#u8,111#u8,114#u8,121#u8,2#u8]

theorem aligned (ns : Names) (tag arg : Std.U8) (tail : Octets)
    (prefixEq : (ns.row tag arg ++ tail).take 21 = clang.val) :
    tag = 2#u8 ∧ (ns.row tag arg ++ tail).drop 21 = arg :: tail := by
  let rest := (ns.row tag arg ++ tail).drop 21
  have whole : ns.row tag arg ++ tail = clang.val ++ rest := by
    rw [← prefixEq,List.take_append_drop]
  rw [Names.row,List.append_assoc,List.append_assoc] at whole
  have len : ns.library.bytes.length = 4 := by
    have h : some (size _ ns.library.fits) = some (3#u8 : Std.U8) := congrArg List.head? whole
    have l := congrArg UScalar.val (Option.some.inj h)
    simp [size] at l
    simp [Label.bytes,l]
  have part := congrArg (List.drop ns.library.bytes.length) whole
  rw [List.drop_left,len] at part
  have len' : ns.symbol.bytes.length = 16 := by
    have h : some (size _ ns.symbol.fits) = some (15#u8 : Std.U8) := congrArg List.head? part
    have l := congrArg UScalar.val (Option.some.inj h)
    simp [size] at l
    simp [Label.bytes,l]
  have last := congrArg (List.drop ns.symbol.bytes.length) part
  rw [List.drop_left,len'] at last
  change tag :: arg :: tail = 2#u8 :: rest at last
  exact ⟨(List.cons.inj last).1,(List.cons.inj last).2.symm⟩

def imports (fs : List Import) (ns : Names) (flags : Std.U8) (tail : Octets) : Octets :=
  fs.flatMap Import.row ++ (ns.row 2#u8 flags ++ tail)

theorem shortcut (fs : List Import) (ns : Names) (flags : Std.U8) (tail : Octets)
    (hit : (imports fs ns flags tail).take 21 = clang.val) :
    fs = [] ∧ (imports fs ns flags tail).drop 21 = flags :: tail := by
  cases fs with
  | nil => exact ⟨rfl,(aligned ns 2#u8 flags tail hit).2⟩
  | cons f fs =>
    rw [imports,List.flatMap_cons,List.append_assoc] at hit
    have bad := (aligned f.names 0#u8 f.index _ hit).1
    exact absurd bad (by decide)

#print axioms aligned
#print axioms shortcut

end Wasm.Width
