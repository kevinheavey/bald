import WasmLinkBald

/-! What a reference means (`Link.referent`), by how the link finds it. -/
namespace WasmLink.Meaning
open CoreLink

variable {l : Link} {f i : Nat} {t d : Symbol} {c : Row} {x : Referent}

private theorem referent_eq (sym : l.symbol? (f, i) = some t) : ∃ a b e : String, l.referent f i =
    if Symbol.isLocal t then (do require (l.defines (f, i)) a; l.definition f t)
    else match l.chosen[l.options.means t.name]? with
      | some r => do
        let d ← must (l.symbol? r) b
        require (d.kind = t.kind) e
        l.definition r.1 d
      | none => l.undefined f i t (l.options.means t.name) := by
  obtain ⟨o, file, sym⟩ := Option.bind_eq_some_iff.mp sym
  refine ⟨s!"{o.path}: symbol {i} is in a discarded group", "no such definition", s!"{t.name} has two kinds", ?_⟩
  unfold Link.referent
  have one : must l.files[f]? "no such file" = .ok o := by rw [show l.files[f]? = some o from file]; rfl
  have two : must o.symbols[i]? s!"{o.path}: no symbol {i}" = .ok t := by rw [show o.symbols[i]? = some t from sym]; rfl
  rw [one]
  simp only [bind, Except.bind] at two ⊢
  rw [two]
  by_cases own : Symbol.isLocal t = true
  · simp only [own, ite_true]
  · simp only [own]
    cases l.chosen[l.options.means t.name]? <;> rfl

/-- A local symbol means what its own file defines. -/
theorem Link.referent_own (sym : l.symbol? (f, i) = some t) (own : Symbol.isLocal t = true) :
    l.referent f i = .ok x ↔ l.defines (f, i) = true ∧ l.definition f t = .ok x := by
  obtain ⟨_, _, _, e⟩ := referent_eq sym
  rw [e, ite_eq_left own]
  constructor
  · intro h
    obtain ⟨_, a, h⟩ := bind_ok.mp h
    exact ⟨require_ok.mp a, h⟩
  · rintro ⟨a, h⟩
    exact bind_ok.mpr ⟨(), require_ok.mpr a, h⟩

/-- Any other means the definition that the link chose for its name. -/
theorem Link.referent_chosen (sym : l.symbol? (f, i) = some t) (shared : Symbol.isLocal t = false) (chosen : l.chosen[l.options.means t.name]? = some c)
    (sd : l.symbol? c = some d) : l.referent f i = .ok x ↔ d.kind = t.kind ∧ l.definition c.1 d = .ok x := by
  obtain ⟨_, _, _, e⟩ := referent_eq sym
  rw [e, ite_eq_right (by simp [shared]), chosen]
  simp only [must, sd]
  constructor
  · intro h
    obtain ⟨_, a, h⟩ := bind_ok.mp h
    cases a
    obtain ⟨_, b, h⟩ := bind_ok.mp h
    exact ⟨by simpa using require_ok.mp b, h⟩
  · rintro ⟨a, h⟩
    exact bind_ok.mpr ⟨d, rfl, bind_ok.mpr ⟨(), require_ok.mpr (by simpa using a), h⟩⟩

/-- Without a definition, it means nothing of a file. -/
theorem Link.referent_nowhere {u : Thing} {offset : Nat} (sym : l.symbol? (f, i) = some t) (shared : Symbol.isLocal t = false)
    (none_ : l.chosen[l.options.means t.name]? = none) (h : l.referent f i = .ok (.thing u offset)) : u.file? = none := by
  obtain ⟨_, _, _, e⟩ := referent_eq sym
  rw [e, ite_eq_right (by simp [shared]), none_] at h
  exact undefined_file h

end WasmLink.Meaning
