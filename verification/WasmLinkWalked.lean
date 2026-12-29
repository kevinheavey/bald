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

/-! ## Exports -/

/-- What a required name owes in `Marks.Closed`. -/
def Marks.Exports (l : Link) (k : Marks) (name : String) : Prop :=
  name ∈ l.options.memoryNames ∨ name = relocator ∨ l.exported name = [] ∨
    ∃ space, ∃ r ∈ l.exported name, ∃ c, l.exportClaim (l.wrapsCommands k.live) space r = some c ∧
      ∀ u offset, r = .thing u offset → k.has u

/-- The roots that exports need. -/
structure Walked.Roots (w : Walked) (l : Link) (object : Nat → Nat) (k : Marks) : Prop where
  /-- Names that options ask for. -/
  asked : ∀ name r, name ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined → l.chosen[name]? = some r →
    w.symbol (object r.1, r.2)
  /-- Symbols that are exported for their flags. -/
  flagged : ∀ r s, l.symbol? r = some s → l.defines r = true → Symbol.isLocal s = false → l.chosen[s.name]? = some r →
    Symbol.exported s = true ∨ l.options.exportAll = true ∨ l.options.exportDynamic = true ∧ Symbol.hidden s = false →
    w.symbol (object r.1, r.2)
  /-- An option can also ask for a name that no symbol has. Then it is the linker's own, or a function has it as its `export_name`. -/
  other : ∀ name, name ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined → l.chosen[name]? = none →
    name ∈ l.required → k.Exports l name

/-- A marked definition can be exported under the name of its symbol. -/
theorem Walked.Reached.exports_symbol (h : w.Reached l object (w.marks l object live)) {r s} (sym : l.symbol? r = some s)
    (mark : w.symbol (object r.1, r.2)) (chosen : l.chosen[s.name]? = some r) (sound : ∃ x, l.definition r.1 s = .ok x) :
    (w.marks l object live).Exports l s.name := by
  obtain ⟨x, hx⟩ := sound
  refine .inr (.inr (.inr ?_))
  have listed : x ∈ l.exported s.name := by
    unfold Link.exported
    simp only [List.mem_append]
    refine .inl (.inr ?_)
    rw [Option.mem_toList, Option.bind_eq_some_iff]
    exact ⟨r, chosen, Option.bind_eq_some_iff.mpr ⟨s, sym, by rw [hx]; rfl⟩⟩
  have has : ∀ u offset, x = .thing u offset → (w.marks l object live).has u :=
    fun u offset e => h.marked (f := r.1) (i := r.2) sym mark (e ▸ hx)
  have : ∃ space c, l.exportClaim (l.wrapsCommands (w.marks l object live).live) space x = some c := by
    unfold Link.definition at hx
    split at hx
    · cases hx; exact ⟨.func, _, rfl⟩
    · cases hx; exact ⟨.global, _, rfl⟩
    · cases hx; exact ⟨.table, _, rfl⟩
    · cases hx; exact ⟨.tag, _, rfl⟩
    · cases hx; exact ⟨.global, _, rfl⟩
    · obtain ⟨_, _, hx⟩ := bind_ok hx
      cases hx; exact ⟨.global, _, rfl⟩
    · cases hx
  obtain ⟨space, c, claim⟩ := this
  exact ⟨space, x, listed, c, claim, has⟩

/-- A marked definition can be exported under each name that the claim gives it. -/
theorem Walked.Reached.exports (h : w.Reached l object (w.marks l object live)) {r s} (sym : l.symbol? r = some s)
    (defines : l.defines r = true) (mark : w.symbol (object r.1, r.2)) (chosen : l.chosen[s.name]? = some r)
    (sound : ∃ x, l.definition r.1 s = .ok x) {name} (mem : name ∈ l.namesOf r s) : (w.marks l object live).Exports l name := by
  unfold Link.namesOf at mem
  split at mem
  · cases List.mem_singleton.mp mem
    exact h.exports_symbol sym mark chosen sound
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    have he := List.mem_filter.mp he
    rw [decide_eq_true_iff] at he
    obtain ⟨he, kind, space, definition⟩ := he
    have file : r.1 < l.files.size := by
      unfold Link.symbol? at sym
      rcases Nat.lt_or_ge r.1 l.files.size with file | out
      · exact file
      · rw [Array.getElem?_eq_none out] at sym
        cases sym
    have keeps : l.keeps r.1 (.func e.index) = true := by
      unfold Link.defines at defines
      rw [sym] at defines
      simpa [Definition.part?, kind, definition] using defines
    refine .inr (.inr (.inr ⟨.func, .thing (.func r.1 e.index) 0, ?_, _, rfl, fun u offset e' => ?_⟩))
    · unfold Link.exported
      simp only [List.mem_append]
      exact .inl (.inl (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr file, List.mem_filterMap.mpr ⟨e, he, by simp [space, keeps]⟩⟩))
    · cases e'
      exact h.marked (offset := 0) (f := r.1) (i := r.2) sym mark (by unfold Link.definition; rw [kind, definition])

/-- Each required name is that of something marked. -/
theorem Walked.Roots.required (roots : w.Roots l object (w.marks l object live)) (h : w.Reached l object (w.marks l object live))
    (picks : Chosen l) (sound : ∀ r s, l.symbol? r = some s → l.defines r = true → s.kind ≠ .section_ → ∃ x, l.definition r.1 s = .ok x) :
    ∀ name ∈ l.required, (w.marks l object live).Exports l name := by
  have option : ∀ name ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined, ∀ n ∈ l.asked name,
      n ∈ l.required → (w.marks l object live).Exports l n := by
    intro name asks n mem needed
    unfold Link.asked at mem
    split at mem
    · rename_i r s found
      obtain ⟨r', chosen, e⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨s', sym, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      have offered := picks.offered name r chosen
      unfold Link.offers at offered
      simp only [sym, Option.any_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at offered
      obtain ⟨defines, ⟨rfl, _⟩, kind⟩ := offered
      exact h.exports sym defines (roots.asked _ _ asks chosen) chosen (sound _ _ sym defines kind) mem
    · rename_i missing
      rw [List.mem_singleton] at mem
      subst mem
      refine roots.other _ asks ?_ needed
      cases chosen : l.chosen[n]? with
      | none => rfl
      | some r =>
        have offered := picks.offered n r chosen
        unfold Link.offers at offered
        cases sym : l.symbol? r with
        | none => simp [sym] at offered
        | some s => rw [chosen] at missing; simp [sym] at missing
  intro name mem
  have needed := mem
  unfold Link.required at mem
  simp only [List.mem_append] at mem
  rcases mem with ((((mem | mem) | mem) | mem) | mem) | mem
  · exact .inl mem
  · obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp mem
    exact option x (by simp [Option.mem_toList.mp hx]) _ mem needed
  · split at mem
    · cases List.mem_singleton.mp mem
      rename_i all
      cases chosen : l.chosen["__wasm_call_ctors"]? with
      | none =>
        refine .inr (.inr (.inr ⟨.func, .thing (.made "__wasm_call_ctors") 0, ?_, .thing (.made "__wasm_call_ctors") 0, rfl,
          fun u _ e => by cases e; trivial⟩))
        unfold Link.exported
        simp only [List.mem_append]
        refine .inr ?_
        rw [ite_eq_right (by rw [Std.HashMap.contains_eq_isSome_getElem?, chosen]; simp)]
        exact List.mem_filterMap.mpr ⟨.func, by simp, by simp [Link.makes, isMade, madeFunctions, sharedNames, threadName, flagName]⟩
      | some r =>
        have offered := picks.offered _ r chosen
        unfold Link.offers at offered
        cases sym : l.symbol? r with
        | none => simp [sym] at offered
        | some s =>
          simp only [sym, Option.any_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at offered
          obtain ⟨defines, ⟨name, shared⟩, kind⟩ := offered
          rw [← name] at chosen ⊢
          exact h.exports_symbol sym (roots.flagged r s sym defines shared chosen (.inr (.inl all))) chosen (sound _ _ sym defines kind)
    · cases mem
  · obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp mem
    exact option x (by simp [(List.mem_filter.mp hx).1]) _ mem needed
  · obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp mem
    exact option x (by simp [(List.mem_filter.mp hx).1]) _ mem needed
  · obtain ⟨r, _, mem⟩ := List.mem_flatMap.mp mem
    split at mem
    · cases mem
    · rename_i s sym
      split at mem
      · cases mem
      rename_i ok
      simp only [not_or, Bool.not_eq_true, Decidable.not_not] at ok
      split at mem
      · rename_i flags
        have offered := picks.offered s.name r ok.2.2
        unfold Link.offers at offered
        simp only [sym, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at offered
        exact h.exports sym (by simpa using ok.1) (roots.flagged r s sym (by simpa using ok.1) (by simpa using ok.2.1) ok.2.2 (by simpa using flags))
          ok.2.2 (sound _ _ sym (by simpa using ok.1) offered.2.2) mem
      · cases mem

end WasmLink.Meaning
