import WasmCompress
import WasmFieldRead
import WasmRun

/-! The translation of `bald-wasm-compress` has its own copy of `bald_wasm_reloc_field::read_leb`. It is the same function. -/
open Aeneas Aeneas.Std Result
namespace WasmFieldCopy
open bald_wasm_compress in
abbrev Copy := bald_wasm_compress.bald_wasm_reloc_field.Number

def copy : _root_.bald_wasm_reloc_field.Number → Copy
  | .Unsigned v => .Unsigned v
  | .Signed v => .Signed v

def encoding : _root_.bald_wasm_reloc_field.RelocEncoding → bald_wasm_compress.bald_wasm_reloc_field.RelocEncoding
  | .Fixed32 => .Fixed32 | .Fixed64 => .Fixed64 | .Leb32 => .Leb32 | .Leb64 => .Leb64

/-- If the second returns, then so does the first, and the result is a copy. -/
def Same (a : Result (Option _root_.bald_wasm_reloc_field.Number)) (b : Result (Option Copy)) : Prop :=
  ∀ o, b = ok o → ∃ n, a = ok n ∧ o = n.map copy

theorem Same.elim {a b o} (h : Same a b) (run : b = ok o) : ∃ n, a = ok n ∧ o = n.map copy := h o run

theorem Same.none : Same (ok none) (ok none) := fun _ h => ⟨_, rfl, (WasmRun.same h).symm⟩
theorem Same.some (n) : Same (ok (some n)) (ok (some (copy n))) := fun _ h => ⟨_, rfl, (WasmRun.same h).symm⟩
theorem Same.step {α : Type} {m : Result α} {f g} (h : ∀ x, Same (f x) (g x)) : Same (m >>= f) (m >>= g) := by
  intro o run
  obtain ⟨x, hx, run⟩ := WasmRun.step run
  obtain ⟨n, one, is⟩ := h x o run
  exact ⟨n, by simpa [hx] using one, is⟩
theorem Same.branch {c : Prop} [Decidable c] {a a' b b'} (h : Same a b) (h' : Same a' b') : Same (if c then a else a') (if c then b else b') := by
  split <;> assumption

theorem kind_same {k : Std.U8} {e} (h : bald_wasm_compress.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok e) :
    ∃ e', _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok e' ∧ e = encoding e' := by
  have all : ∀ n < 256, ∀ k : Std.U8, k.val = n → ∃ e', _root_.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok e' ∧
      bald_wasm_compress.bald_wasm_reloc_field.RelocEncoding.for_kind k = ok (encoding e') := by
    intro n lt k is
    obtain rfl : k = ⟨BitVec.ofNat 8 n⟩ := UScalar.eq_of_val_eq (by rw [is]; exact (Nat.mod_eq_of_lt lt).symm)
    clear is
    interval_cases n <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨e', one, two⟩ := all k.val k.hBounds k rfl
  exact ⟨e', one, WasmRun.same (h.symm.trans two)⟩

theorem signed_same (k : Std.U8) : bald_wasm_compress.bald_wasm_reloc_field.signed k = _root_.bald_wasm_reloc_field.signed k := by
  unfold bald_wasm_compress.bald_wasm_reloc_field.signed _root_.bald_wasm_reloc_field.signed
  rfl

theorem read_same (k : Std.U8) (s : Slice Std.U8) : Same (_root_.bald_wasm_reloc_field.read_leb k s) (bald_wasm_compress.bald_wasm_reloc_field.read_leb k s) := by
  unfold bald_wasm_compress.bald_wasm_reloc_field.read_leb _root_.bald_wasm_reloc_field.read_leb
  simp only [signed_same]
  intro o run
  obtain ⟨e, he, run⟩ := WasmRun.step run
  obtain ⟨e, he', rfl⟩ := kind_same he
  rw [he']
  simp only [bind_ok]
  refine Same.elim ?_ run
  cases e
  · exact .none
  · exact .none
  all_goals
    simp only [encoding]
    repeat first
      | exact .none
      | exact .some _
      | refine .branch ?_ ?_
      | refine .step fun _ => ?_

#print axioms read_same
end WasmFieldCopy
