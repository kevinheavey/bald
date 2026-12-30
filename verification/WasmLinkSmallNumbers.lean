import WasmLinkSmall
import WasmLinkCounted

/-! What selection and layout decide for the program of `WasmLinkSmall`, in Bald's records: they fit the link and its image. This is for the examples
of theorems that take these records. -/
namespace WasmLink.Small
open WasmLink.Meaning

/-- Bald has the file as object 0, and each symbol stands for itself. -/
def selected : Selected where
  object := id
  symbol r := if r = (0, 0) then some (.item .func 0) else if r = (0, 1) then some (.data 0 0) else if r = (0, 2) then some (.data 1 0) else none
  resolve := id
  made _ := none

def assigned : Assigned where
  item kind r := if kind = .func ∧ r = (0, 0) then some 0 else none
  data r := if r = (0, 0) then some 1024 else if r = (0, 1) then some 1032 else none
  string o s p := if o = 0 ∧ s = 1 ∧ p = 0 then some 1032 else none
  made _ := none
  outside _ _ _ := none
  slot _ := none
  command _ := none
  value r := if r = (0, 0) then some 0 else if r = (0, 1) then some 1024 else if r = (0, 2) then some 1032 else none
  live := [0]
  table := 0
  tableBase := 0
  threadBase := 0
  threadSize := 0
  threadAlign := 0
  stackTop := none

theorem file_cases {f : Nat} {o : ObjectFile} (h : link.files[f]? = some o) : f = 0 ∧ o = object := by
  match f, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | f+1, h => simp [link] at h

theorem symbol_cases {f i : Nat} {s : Symbol} (h : link.symbol? (f, i) = some s) : f = 0 ∧ i < 3 ∧ Symbol.isLocal s = true ∧ s.definition ≠ .undefined := by
  obtain ⟨o, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := file_cases hf
  match i, h with
  | 0, h | 1, h | 2, h => cases h; exact ⟨rfl, by decide, rfl, nofun⟩
  | i+3, h => simp [object] at h

theorem selects : selected.Fits link where
  apart _ _ _ _ h := h
  defined f i o s hf hs _ _ := by
    obtain ⟨rfl, rfl⟩ := file_cases hf
    match i, hs with
    | 0, h | 1, h | 2, h => cases h; rfl
    | i+3, h => simp [object] at h
  undefined f i s h none_ := absurd none_ (symbol_cases h).2.2.2
  own _ _ _ _ _ _ := rfl
  chosen f i s c h _ shared := by rw [(symbol_cases h).2.2.1] at shared; cases shared
  rest f i s h _ shared := by rw [(symbol_cases h).2.2.1] at shared; cases shared
  agreed := agree
  made _ _ _ := rfl

theorem number (t : Thing) : image.at t = assigned.number selected link t := by
  rw [at_]
  have item (kind : SymbolKind) (f i : Nat) : Assigned.number.item assigned selected link kind f i = if kind = .func ∧ f = 0 ∧ i = 0 then some 0 else none := by
    unfold Assigned.number.item
    cases h : link.files[f]? with
    | none =>
      have : f ≠ 0 := by rintro rfl; cases h
      simp [this]
    | some o =>
      obtain ⟨rfl, rfl⟩ := file_cases h
      cases kind <;> simp [ObjectFile.own, object, assigned, selected, importsOf]
  cases t with
  | data f s p =>
    cases h : link.segment? f s with
    | none =>
      have no : ¬ (f = 0 ∧ (s = 0 ∨ s = 1)) := by
        rintro ⟨rfl, rfl | rfl⟩
        · rw [segment] at h; cases h
        · rw [segment_string] at h; cases h
      simp only [Assigned.number, h, Thing.data.injEq, Option.bind_eq_bind, Option.bind_none]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
    | some y =>
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := segment_cases h
      · by_cases a : p = 0
        · subst a; simp [Assigned.number, h, assigned, selected, Segment.strings]
        · simp [Assigned.number, h, assigned, selected, Segment.strings, a, Ne.symm a]
      · by_cases a : p = 0
        · subst a; simp [Assigned.number, h, assigned, selected, Segment.strings]
        · simp [Assigned.number, h, assigned, selected, Segment.strings, a, Ne.symm a]
  | func f i => simp only [Assigned.number, item]; simp [eq_comm]
  | global f i | table f i | tag f i => simp only [Assigned.number, item]; simp
  | _ => simp [Assigned.number, assigned]

/-- What a symbol of the file refers to. -/
theorem referents {f i r} (h : link.referent f i = .ok r) :
    f = 0 ∧ (i = 0 ∧ r = .thing (.func 0 0) 0 ∨ i = 1 ∧ r = .thing (.data 0 0 0) 0 ∨ i = 2 ∧ r = .thing (.data 0 1 0) 0) := by
  have there : ∃ s, link.symbol? (f, i) = some s := by
    cases e : link.symbol? (f, i) with
    | some s => exact ⟨s, rfl⟩
    | none =>
      have must_ok : ∀ {α : Type} {x : Option α} {m : String} {y : α}, must x m = .ok y → x = some y := by
        intro α x m y e; cases x <;> cases e; rfl
      unfold Link.referent at h
      obtain ⟨o, ho, h⟩ := bind_ok h
      obtain ⟨s, hs, _⟩ := bind_ok h
      rw [Link.symbol?, must_ok ho] at e
      rw [show o.symbols[i]? = none from e] at hs
      cases hs
  obtain ⟨s, hs⟩ := there
  obtain ⟨rfl, small, _⟩ := symbol_cases hs
  refine ⟨rfl, ?_⟩
  match i, small with
  | 0, _ => exact .inl ⟨rfl, (Except.ok.inj (referent_function.symm.trans h)).symm⟩
  | 1, _ => exact .inr (.inl ⟨rfl, (Except.ok.inj (referent_variable.symm.trans h)).symm⟩)
  | 2, _ => exact .inr (.inr ⟨rfl, (Except.ok.inj (referent_string.symm.trans h)).symm⟩)

/-- **The numbers fit the image,** also those of symbols. -/
theorem assigns : assigned.Fits selected link image where
  number := number
  live := rfl
  table := rfl
  tableBase := rfl
  threadBase := rfl
  threadSize := rfl
  threadAlign := rfl
  stackTop := rfl
  means f i t offset v n h _ value at__ := by
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := referents h <;> cases e <;> cases value <;> rw [at_] at at__ <;> simp at at__ <;> subst at__ <;> rfl
  there f i t offset h _ _ _ := by
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := referents h <;> cases e <;> rw [at_] <;> simp
  fixed f i n v h := by obtain ⟨_, ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩⟩ := referents h <;> cases e
  null f i s v _ _ h := by obtain ⟨_, ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩⟩ := referents h <;> cases e

/-- The function of the file is the only one in the list, and none of the linker's own comes before it. -/
theorem function_at : FunctionsAt [(0, 0)] 0 0 0 0 (assigned.item .func) := by
  intro r n h
  simp only [assigned, true_and] at h
  split at h
  next e => cases h; exact ⟨0, by rw [e]; rfl, rfl⟩
  · cases h

#print axioms selects
#print axioms assigns
#print axioms function_at
end WasmLink.Small
