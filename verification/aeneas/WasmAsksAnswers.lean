import WasmAsksFound
import WasmLinkAllowed

/-! What the checks of addresses in `imports::run` say of the fields that the claim is about (`Link.Answers`). The caller tells them which
symbols get their address from a loader. -/
open Aeneas Aeneas.Std Result bald_wasm_asks WasmLink.Meaning
namespace WasmAsksFound

/-- `imported` is true of each symbol of file `f` that gets its address from a loader. -/
def Tells {T : Type} (inst : core.ops.function.Fn T Row Bool) (imported : T) (l : Link) (f : Nat) (o : Std.Usize) : Prop :=
  ∀ (i : Std.Usize) near t offset, inst.call imported (o, i) = ok false → l.address f i.val near = .ok (.thing t offset) → t.isLoaderAddress = false

private theorem kinds {k : Nat} {format : Format} {role : Role} (h : field? k = some (format, role)) :
    (role.far = true → k ∈ [1, 3, 4, 14, 15, 18] ∧ format.encoding ≠ .fixed ∨ k ∈ [2, 5, 16, 19] ∧ format.encoding = .fixed) ∧
    (role = .slotFromBase → k ∈ [12, 24]) := by
  have small : k < 28 := by
    refine Decidable.byContradiction fun big => ?_
    obtain ⟨n, rfl⟩ : ∃ n, k = n+28 := ⟨k-28, by omega⟩
    cases h
  have all : ∀ k < 28, (field? k).all (fun x => (!x.2.far || (decide (k ∈ [1, 3, 4, 14, 15, 18]) && x.1.encoding != .fixed ||
      decide (k ∈ [2, 5, 16, 19]) && x.1.encoding == .fixed)) && (x.2 != .slotFromBase || decide (k ∈ [12, 24]))) = true := by decide +kernel
  have := all k small
  rw [h] at this
  simp only [Option.all_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at this
  refine ⟨fun far => ?_, fun e => this.2.resolve_left (absurd e)⟩
  exact this.1.resolve_left (by simp [far])

variable {T : Type} {inst : core.ops.function.Fn T Row Bool} {imported : T} {pic : Bool} {o : Std.Usize} {r : Reloc} {l : Link} {f i : Nat}
  {format : Format} {role : Role}

/-- **Whole addresses.** If `unknown_addresses` doesn't refuse a relocation, and `words_in_code` finds none in code of PIC output, then a field
of code for a whole address is in a module with a fixed place (`Answers.stored`). A loader doesn't supply that address, unless the field is a
word. The patcher refuses those. -/
theorem stored_ok (known : Known inst imported pic o r) (words : pic = true → r.kind.val ∉ [2, 5, 16, 19]) (same : pic = l.options.movable)
    (tells : Tells inst imported l f o) (names_ : (names r).val = i) (kind : field? r.kind.val = some (format, role)) (far : role.far = true) :
    l.options.movable = false ∧ (format.encoding ≠ .fixed → ∀ t offset, l.address f i false = .ok (.thing t offset) → t.isLoaderAddress = false) := by
  rcases (kinds kind).1 far with ⟨whole, _⟩ | ⟨word, fixed_⟩
  · obtain ⟨still, no⟩ := known.1 whole
    exact ⟨same ▸ still, fun _ t offset h => tells (names r) false t offset no (by rw [names_]; exact h)⟩
  · refine ⟨?_, fun other => absurd fixed_ other⟩
    cases p : pic with
    | false => rw [← same, p]
    | true => exact absurd word (words p)

/-- **Offsets of table entries.** In a module with a fixed place, a loader doesn't supply them (`Answers.reaches`). -/
theorem reaches_ok (known : Known inst imported pic o r) (same : pic = l.options.movable) (tells : Tells inst imported l f o)
    (names_ : (names r).val = i) (kind : field? r.kind.val = some (format, .slotFromBase)) (still : l.options.movable = false) :
    ∀ t offset, l.address f i true = .ok (.thing t offset) → t.isLoaderAddress = false := by
  intro t offset h
  exact tells (names r) true t offset (known.2 ((kinds kind).2 rfl) (same.trans still)) (by rw [names_]; exact h)

#print axioms stored_ok
#print axioms reaches_ok
end WasmAsksFound
