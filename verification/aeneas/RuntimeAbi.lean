import RuntimeBits

/-! Compute the complete runtime symbol and its availability at every
in-bounds ABI slot. Cooperative threading changes two spellings, while
both threading modes make all four TLS symbols available. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
open Wasm.Kind
namespace Wasm.Runtime

def present (pic threaded : Bool) : Nat → Bool
  | 0 => true
  | 1 => !pic
  | _ => threaded

def spelling (cooperative : Bool) : Nat → Str
  | 0 => toStr "__wasm_call_ctors"
  | 1 => if cooperative then toStr "__init_stack_pointer" else toStr "__stack_pointer"
  | 2 => if cooperative then toStr "__init_tls_base" else toStr "__tls_base"
  | 3 => toStr "__tls_size"
  | 4 => toStr "__tls_align"
  | _ => toStr "__wasm_init_tls"

theorem fields (o : Options) (n : Nat) :
    (symbol n).present o = ok (present (prefer (outputFlags o)) (tls o) n) ∧
    (symbol n).name o = ok (spelling (thread o).cooperative n) := by
  have bound : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  rcases bound with h|h|h|h|h|h
  all_goals try subst n
  all_goals try
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm]
  all_goals
    simp only [symbol,spelling,present,AbiSymbol.name,AbiSymbol.present,
      Options.stack_pointer_name,Options.stack_pointer,Options.tls_base_name,Options.tls_base,
      (access o).2.2,(threading o).2.1,(threading o).2.2,bind_ok]
    cases (thread o).cooperative <;> simp [SyntheticGlobal.name]

theorem abi (o : Options) (i : Std.Usize) (valid : i.val < 6) :
    ∃ mask : Std.U8, mask.val = 2 ^ i.val ∧
      runtime_abi o i = ok (mask,present (prefer (outputFlags o)) (tls o) i.val,
        spelling (thread o).cooperative i.val) := by
  obtain ⟨read,v⟩ := readSlot i valid
  obtain ⟨eligible,text⟩ := fields o i.val
  exact ⟨_,v,by simp only [runtime_abi,read,bind_ok,(bitValue _).1,eligible,text]⟩

#print axioms fields
#print axioms abi
end Wasm.Runtime
