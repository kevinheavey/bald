import WasmLinkTidy
import WasmLinkExportRows

/-! Exports are in range. For what the inputs define, that follows from the other stages. -/
namespace WasmLink.Meaning
open CoreLink

variable {l : Link} {m : Module} {im : Image}

/-- An export of the linker's own: a function, global or table that it makes, or one of the functions that it starts the module with. -/
def OwnExport (l : Link) (e : Export) : Prop :=
  (e.space = .func ∧ isMade l.options .func e.name = true) ∨ (e.space = .global ∧ isMade l.options .global e.name = true) ∨
    (e.space = .table ∧ isMade l.options .table e.name = true) ∨ (e.space = .func ∧ e.name = relocator) ∨ l.Internal e

private theorem below {α : Type} {a : Array α} {n : Nat} {x : α} (h : a[n]? = some x) : n < a.size := (Array.getElem?_eq_some_iff.mp h).1

theorem global_below {c n g} (h : defined? m isGlobal m.globals n = some g) : n < (m.context c).globals.size :=
  below (a := (m.context c).globals) (space_own (f := globalOf) global_test (defined_map h))

theorem starts_below {c n v b} (h : StartsAt m n v b) : n < (m.context c).globals.size := let ⟨_, h, _⟩ := h; global_below h

/-- **Each export names something of the module,** given that of the linker's own. -/
theorem exports_valid {s : Settings} {c : Bool} (st : Stands.Whole l im m) (h : Exports s l im m) (memory : (memory? m).isSome = true)
    (own : ∀ e ∈ m.exports.toList, OwnExport l e → e.valid (m.context c)) : ∀ e ∈ m.exports.toList, e.valid (m.context c) := by
  intro e mem
  rcases h.exports e (by simpa using mem) with ⟨space, index, _⟩ | ⟨space, name, _⟩ | inner | ⟨claim, there, holds⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp memory
    have := memory_context (c := c) hx
    unfold Export.valid
    simp [space, index, this]
  · exact own e mem (.inr (.inr (.inr (.inl ⟨space, name⟩))))
  · exact own e mem (.inr (.inr (.inr (.inr inner))))
  · obtain ⟨r, refers, means⟩ := List.mem_filterMap.mp there
    have form := exported_form refers
    have at_ : ∀ {t : Thing}, (Claim.thing t 0).Holds m im 32 e.index → ∃ n, im.at t = some n ∧ e.index ≤ n := by
      rintro t ⟨n, hn, is⟩
      refine ⟨n, hn, ?_⟩
      have := Nat.mod_le n (2^32)
      omega
    have placed := fun t n (h : im.at t = some n) => st.placed t n h
    match r with
    | .null | .trap _ => cases means
    | .number v =>
      cases sp : e.space <;> simp only [Link.exportClaim, sp, reduceCtorEq, ite_true, ite_false, Option.some.injEq] at means
      subst means
      obtain ⟨_, g, hg, _⟩ := holds
      unfold Export.valid
      rw [sp]
      simpa using global_below (c := c) hg
    | .thing t offset =>
      cases sp : e.space <;> cases t <;> simp only [Link.exportClaim, sp, reduceCtorEq] at means
      case func.func f i =>
        obtain ⟨n, hn, le⟩ : ∃ n, (im.at (.func f i) = some n ∨ im.at (.command (.func f i)) = some n) ∧ e.index ≤ n := by
          cases means
          obtain ⟨n, hn, le⟩ := at_ holds
          split at hn
          · exact ⟨n, .inr hn, le⟩
          · exact ⟨n, .inl hn, le⟩
        have : ∃ T body, functionAt m n = some (T, body) := by
          rcases hn with hn | hn
          · obtain ⟨o, g, T, _, k, body, _, _, _, _, _, runs, found, _⟩ := placed _ _ hn trivial
            rcases runs with rfl | ⟨b, f, _⟩
            · exact ⟨T, body, found⟩
            · exact ⟨T, b, f⟩
          · obtain ⟨T, body, _, _, found, _⟩ := st.commands _ _ hn
            exact ⟨T, body, found⟩
        obtain ⟨T, body, found⟩ := this
        have known := (functionAt_type (c := c) found).1
        simp only [Context.funcType, Option.bind_eq_bind, Option.bind_eq_some_iff] at known
        obtain ⟨_, known, _⟩ := known
        have := below known
        unfold Export.valid
        rw [sp]
        simpa using Nat.lt_of_le_of_lt le this
      case func.made n =>
        split at means <;> cases means
        cases form
        exact own e mem (.inl ⟨sp, by assumption⟩)
      case table.made n =>
        split at means <;> cases means
        cases form
        exact own e mem (.inr (.inr (.inl ⟨sp, by assumption⟩)))
      case table.table f i =>
        cases means
        obtain ⟨n, hn, le⟩ := at_ holds
        obtain ⟨_, _, _, _, there⟩ := placed _ _ hn trivial
        have := below (a := (m.context c).tables) (space_own (f := tableOf) table_test there)
        unfold Export.valid
        rw [sp]
        simpa using Nat.lt_of_le_of_lt le this
      case tag.tag f i =>
        cases means
        obtain ⟨n, hn, le⟩ := at_ holds
        obtain ⟨_, _, _, _, _, _, _, there, _⟩ := placed _ _ hn trivial
        have := below (a := (m.context c).tags) (space_own (f := tagOf) tag_test there)
        unfold Export.valid
        rw [sp]
        simpa using Nat.lt_of_le_of_lt le this
      case global.global f i =>
        cases means
        obtain ⟨n, hn, le⟩ := at_ holds
        obtain ⟨_, _, _, _, _, there, _⟩ := placed _ _ hn trivial
        unfold Export.valid
        rw [sp]
        simpa using Nat.lt_of_le_of_lt le (global_below (c := c) there)
      case global.data f i p =>
        have : e.index < (m.context c).globals.size := by
          split at means <;> cases means
          · obtain ⟨_, _, _, starts⟩ := holds
            exact starts_below starts
          · obtain ⟨_, _, starts⟩ := holds
            exact starts_below starts
        unfold Export.valid
        rw [sp]
        simpa using this
      case global.made n =>
        cases form
        split at means
        · exact own e mem (.inr (.inl ⟨sp, by assumption⟩))
        · split at means <;> cases means
          obtain ⟨_, _, starts⟩ := holds
          unfold Export.valid
          rw [sp]
          simpa using starts_below (c := c) starts

#print axioms exports_valid
end WasmLink.Meaning
