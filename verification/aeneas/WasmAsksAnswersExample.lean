import WasmAsksAnswers
import WasmAsksCases
import WasmLinkSmall

/-! Two fields of the program of WasmLinkSmall.lean: the address of its variable in code, and an offset to a table entry of its function. No
loader supplies either. -/
open Aeneas Aeneas.Std Result bald_wasm_asks WasmLink.Meaning
namespace WasmAsksAnswersExample
open WasmAsksCases (row)
open WasmAsksFound
open WasmLink.Small (link)

def imported : core.ops.function.Fn Unit WasmAsksFound.Row Bool := { WasmAsksCases.imported with call := fun _ _ => ok false }

theorem names_ (k : Std.U8) (n : Std.U32) : (names (row k n)).val = n.val := Std.U32.cast_Usize_val_eq n

theorem known (k : Std.U8) (n : Std.U32) : Known imported () false 0#usize (row k n) := ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- Its addresses are its own. -/
theorem tells : Tells imported () link 0 0#usize := by
  intro i near t offset _ h
  match e : i.val with
  | 0 => rw [e] at h; cases WasmLink.Small.address_function.symm.trans h; rfl
  | 1 => rw [e] at h; cases WasmLink.Small.address_variable.symm.trans h; rfl
  | 2 =>
    rw [e] at h
    cases (show link.address 0 2 near = .ok (.thing (.data 0 1 0) 0) by cases near <;> with_unfolding_all rfl).symm.trans h; rfl
  | j+3 =>
    rw [e] at h
    unfold Link.address at h
    obtain ⟨_, hs, _⟩ := WasmLink.Meaning.bind_ok h
    cases (show link.symbol? (0, _) = none by with_unfolding_all rfl).symm.trans (must_ok hs)

theorem answered : (link.options.movable = false ∧ (Encoding.sleb ≠ .fixed → ∀ t offset, link.address 0 1 false = .ok (.thing t offset) → t.isLoaderAddress = false)) ∧
    ∀ t offset, link.address 0 0 true = .ok (.thing t offset) → t.isLoaderAddress = false :=
  ⟨stored_ok (i := 1) (format := ⟨.sleb, 32⟩) (role := .address) (known 4#u8 1#u32) (fun h => by cases h) rfl tells (names_ _ _) rfl rfl,
    reaches_ok (i := 0) (format := ⟨.sleb, 32⟩) (known 12#u8 0#u32) rfl tells (names_ _ _) rfl rfl⟩

#print axioms answered
end WasmAsksAnswersExample
