import RuntimeAccess

/-! The array order, the enum discriminants and the mask bytes must all
agree. Validate both the checked shift and the generated wrapping shift. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
namespace Wasm.Runtime

def number : AbiSymbol → Std.U8
  | .CallCtors => 0#u8
  | .StackPointer => 1#u8
  | .TlsBase => 2#u8
  | .TlsSize => 3#u8
  | .TlsAlign => 4#u8
  | .InitTls => 5#u8

def bit : AbiSymbol → Std.U8
  | .CallCtors => 1#u8
  | .StackPointer => 2#u8
  | .TlsBase => 4#u8
  | .TlsSize => 8#u8
  | .TlsAlign => 16#u8
  | .InitTls => 32#u8

theorem discriminant (k : AbiSymbol) :
    IScalar.hcast .U8 (Discriminant.read_discriminant k) = number k := by
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  cases k <;> simp [Discriminant.read_discriminant,AbiSymbol.read_discriminant,number]

theorem bitValue (k : AbiSymbol) :
    k.bit = ok (bit k) ∧ (bit k).val = 2 ^ (number k).val := by
  simp only [AbiSymbol.bit,discriminant,lift,bind_ok]
  cases k <;> exact ⟨rfl,rfl⟩

def symbol : Nat → AbiSymbol
  | 0 => .CallCtors
  | 1 => .StackPointer
  | 2 => .TlsBase
  | 3 => .TlsSize
  | 4 => .TlsAlign
  | _ => .InitTls

theorem readSlot (i : Std.Usize) (bound : i.val < 6) :
    Array.index_usize AbiSymbol.ALL i = ok (symbol i.val) ∧
    (bit (symbol i.val)).val = 2 ^ i.val := by
  rw [Array.index_usize,Array.getElem?_Usize_eq,AbiSymbol.ALL,Array.make_val,(bitValue _).2]
  generalize i.val = n at *
  obtain h | h | h | h | h | h :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  all_goals subst n; exact ⟨rfl,rfl⟩

theorem noSlot (o : Options) (i : Std.Usize) (bound : 6 ≤ i.val) :
    runtime_abi o i = fail .arrayOutOfBounds := by
  simp only [runtime_abi,Array.index_usize,Array.getElem?_Usize_eq,
    AbiSymbol.ALL,Array.make_val]
  rw [List.getElem?_eq_none (by simpa using bound)]
  simp

#print axioms discriminant
#print axioms bitValue
#print axioms readSlot
#print axioms noSlot
end Wasm.Runtime
