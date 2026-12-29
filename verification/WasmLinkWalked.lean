import WasmLinkKept

/-! From the rows that Bald's garbage collector marks to the things of the claim. See clanker-docs/wasm-link-claim.md.

Bald numbers objects in its own list, which also has some that it made, and counts functions, globals and tags without imports.
`Walked` has its marks in those terms. `Walked.Reached` is what the walk proves of them, and `Walked.Fits` what selection and the reader
of objects owe. `closed` turns both into `Marks.Closed`, from which the stage `Keeps` follows. -/
namespace WasmLink.Meaning
open CoreLink

/-- What the walk has marked. Rows are Bald's: an object in its list, and a symbol or a definition of that object. -/
structure Walked where
  symbol : Row → Prop
  code : Row → Prop
  data : Row → Prop
  global : Row → Prop
  tag : Row → Prop
  /-- The symbol that stands for another one everywhere. -/
  resolve : Row → Row

/-- What a symbol of an object defines, in the numbers of `Walked`. -/
def Walked.defines (w : Walked) (l : Link) (o : Nat) (f : Nat) (s : Symbol) : Prop :=
  let skip test := (((l.files[f]?).map fun x => (importsOf x.module test).size).getD 0)
  match s.kind, s.definition with
  | .func, .index n => skip isFunc ≤ n ∧ w.code (o, n-skip isFunc)
  | .global, .index n => skip isGlobal ≤ n ∧ w.global (o, n-skip isGlobal)
  | .tag, .index n => skip isTag ≤ n ∧ w.tag (o, n-skip isTag)
  | .data, .data segment _ _ => w.data (o, segment)
  | _, _ => True

/-- What the walk has marked, for the files of a link. `object` is the place of a file in Bald's list. -/
def Walked.marks (w : Walked) (l : Link) (object : Nat → Nat) (live : List Nat) : Marks :=
  let skip f test := (((l.files[f]?).map fun x => (importsOf x.module test).size).getD 0)
  { func f i := skip f isFunc ≤ i ∧ w.code (object f, i-skip f isFunc)
    global f i := skip f isGlobal ≤ i ∧ w.global (object f, i-skip f isGlobal)
    tag f i := skip f isTag ≤ i ∧ w.tag (object f, i-skip f isTag)
    segment f s := w.data (object f, s)
    table f i := ∃ j s, l.symbol? (f, j) = some s ∧ s.kind = .table ∧ s.definition = .index i ∧ w.symbol (object f, j)
    live }

/-- What the walk makes true of its marks. -/
structure Walked.Reached (w : Walked) (l : Link) (object : Nat → Nat) (k : Marks) : Prop where
  /-- A marked symbol has its definition marked. -/
  defined : ∀ f i s, l.symbol? (f, i) = some s → w.symbol (object f, i) → w.defines l (object f) f s
  /-- What a marked function or segment names is marked. -/
  named : ∀ t f fixups fx i, k.has t → l.fields? t = some (f, fixups) → fx ∈ fixups → fx.target = .symbol i →
    w.symbol (w.resolve (object f, i))

/-- What selection owes the walk: a name goes to the definition that was chosen for it, if there is one. -/
structure Walked.Fits (w : Walked) (l : Link) (object : Nat → Nat) : Prop where
  own : ∀ f i s, l.symbol? (f, i) = some s → Symbol.isLocal s = true → w.resolve (object f, i) = (object f, i)
  chosen : ∀ f i s r, l.symbol? (f, i) = some s → Symbol.isLocal s = false → l.chosen[l.options.means s.name]? = some r →
    w.resolve (object f, i) = (object r.1, r.2)

variable {w : Walked} {l : Link} {object : Nat → Nat} {live : List Nat}

/-- The definition of a marked symbol is a marked thing. -/
theorem Walked.Reached.marked (h : w.Reached l object (w.marks l object live)) {f i s t offset} (at_ : l.symbol? (f, i) = some s)
    (mark : w.symbol (object f, i)) (means : l.definition f s = .ok (.thing t offset)) : (w.marks l object live).has t := by
  have := h.defined f i s at_ mark
  unfold defines at this
  unfold Link.definition at means
  split at means
  case h_3 kind definition => cases means; exact ⟨i, s, at_, kind, definition, mark⟩
  case h_6 =>
    obtain ⟨_, _, means⟩ := bind_ok means
    cases means
    simp_all [Marks.has, marks]
  all_goals cases means
  all_goals simp_all [Marks.has, marks]

/-- What a symbol means is marked if the symbol that it resolves to is. -/
theorem Walked.Reached.referent (h : w.Reached l object (w.marks l object live)) (fits : w.Fits l object) {f i t offset}
    (mark : w.symbol (w.resolve (object f, i))) (means : l.referent f i = .ok (.thing t offset)) : (w.marks l object live).has t := by
  unfold Link.referent at means
  obtain ⟨o, file, means⟩ := bind_ok means
  obtain ⟨s, sym, means⟩ := bind_ok means
  have must_ok : ∀ {α : Type} {x : Option α} {m : String} {y : α}, must x m = .ok y → x = some y := by
    intro α x m y e; cases x <;> cases e; rfl
  have at_ : l.symbol? (f, i) = some s := by
    unfold Link.symbol?; rw [must_ok file]; exact must_ok sym
  dsimp only at means
  split at means
  · rename_i own
    obtain ⟨_, _, means⟩ := bind_ok means
    rw [fits.own f i s at_ own] at mark
    exact h.marked at_ mark means
  rename_i shared
  split at means
  · rename_i r chosen
    obtain ⟨d, at', means⟩ := bind_ok means
    obtain ⟨_, _, means⟩ := bind_ok means
    rw [fits.chosen f i s r at_ (by simpa using shared) chosen] at mark
    exact h.marked (must_ok at') mark means
  · exact Marks.has_of_none (undefined_nowhere means).2

/-- **The marks of the walk are closed**, if it has the roots of the claim and each reference that it follows has a meaning. -/
theorem Walked.Reached.closed (h : w.Reached l object (w.marks l object live)) (fits : w.Fits l object)
    (direct : ∀ f ∈ l.direct, f ∈ live) (lives : ∀ t f, (w.marks l object live).has t → t.file? = some f → f ∈ live)
    (means : ∀ t f fixups fx, (w.marks l object live).has t → l.fields? t = some (f, fixups) → fx ∈ fixups →
      ∃ im here c, l.claim im f here fx = .ok c)
    (exports : ∀ name ∈ l.required, name ∈ l.options.memoryNames ∨ name = relocator ∨ l.exported name = [] ∨
      ∃ space, ∃ r ∈ l.exported name, ∃ c, l.exportClaim (l.wrapsCommands live) space r = some c ∧
        ∀ u offset, r = .thing u offset → (w.marks l object live).has u) : (w.marks l object live).Closed l where
  direct
  live := lives
  leads _ _ _ _ _ _ _ _ _ _ marked fields mem target r _ _ := h.referent fits (h.named _ _ _ _ _ marked fields mem target) r
  means
  exports

end WasmLink.Meaning
