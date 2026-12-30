import WasmLinkKept
import WasmLinkBald

/-! From the rows that Bald's garbage collector marks to the things of the claim. See clanker-docs/wasm-link-claim.md.

`Walked` has the marks by Bald's objects, and `Selected` says what those stand for. `Walked.Reached` is what the walk proves of its marks.
`closed` turns it into `Marks.Closed`, from which the stage `Keeps` follows. -/
namespace WasmLink.Meaning
open CoreLink

/-- What the walk has marked. A row is an object in Bald's list, and a symbol of it or a definition, counted without imports. -/
structure Walked where
  symbol : Row → Prop
  code : Row → Prop
  data : Row → Prop
  global : Row → Prop
  tag : Row → Prop

/-- A symbol is marked that stands for the same as `r`, in the same object. Under `--wrap` it can be another one. -/
def Walked.reaches (w : Walked) (x : Selected) (r : Row) : Prop := ∃ q, w.symbol q ∧ q.1 = r.1 ∧ x.symbol q = x.symbol r

/-- What the walk has marked, for the files of a link. -/
def Walked.marks (w : Walked) (x : Selected) (l : Link) (live : List Nat) : Marks where
  func f i := ∃ o n, l.files[f]? = some o ∧ o.own .func i = some n ∧ w.code (x.object f, n)
  global f i := ∃ o n, l.files[f]? = some o ∧ o.own .global i = some n ∧ w.global (x.object f, n)
  tag f i := ∃ o n, l.files[f]? = some o ∧ o.own .tag i = some n ∧ w.tag (x.object f, n)
  segment f s := w.data (x.object f, s)
  table f i := ∃ o n q, l.files[f]? = some o ∧ o.own .table i = some n ∧ w.symbol q ∧ q.1 = x.object f ∧ x.symbol q = some (.item .table n)
  live

/-- What the walk makes true of its marks. -/
structure Walked.Reached (w : Walked) (x : Selected) (l : Link) (k : Marks) : Prop where
  /-- A marked symbol has its definition marked. -/
  defined : ∀ r, w.symbol r → match x.symbol r with
    | some (.item .func n) => w.code (r.1, n)
    | some (.item .global n) => w.global (r.1, n)
    | some (.item .tag n) => w.tag (r.1, n)
    | some (.data s _) => w.data (r.1, s)
    | _ => True
  /-- What a marked function or segment names is marked. The offset of a section (9), which only debug information has, names nothing. -/
  named : ∀ t f fixups fx i, k.has t → l.fields? t = some (f, fixups) → fx ∈ fixups → fx.kind ≠ 9 → fx.target = .symbol i → w.symbol (x.to f i)

/-- The index of a definition is not that of an import. The reader of objects gives such a symbol no definition. -/
def Link.Counted (l : Link) : Prop := ∀ (f : Nat) (o : ObjectFile) (i : Nat) (s : Symbol) (n : Nat), l.files[f]? = some o → o.symbols[i]? = some s → s.definition = .index n →
  (o.own s.kind n).isSome = true

/-- What a required name owes in `Marks.Closed`. -/
def Marks.Exports (l : Link) (k : Marks) (name : String) : Prop :=
  name ∈ l.options.memoryNames ∨ name = relocator ∨ l.exported name = [] ∨
    ∃ space, ∃ r ∈ l.exported name, ∃ c, l.exportClaim (l.wrapsCommands k.live k.holds) space r = some c ∧
      ∀ u offset, r = .thing u offset → k.has u

variable {w : Walked} {x : Selected} {l : Link} {live : List Nat}

/-- The definition behind a marked symbol is a marked thing. -/
theorem Walked.Reached.marked (h : w.Reached x l (w.marks x l live)) (fits : x.Fits l) (counted : l.Counted) {f i s t offset}
    (at_ : l.symbol? (f, i) = some s) (defines : l.defines (f, i) = true) (mark : w.reaches x (x.object f, i))
    (means : l.definition f s = .ok (.thing t offset)) : (w.marks x l live).has t := by
  obtain ⟨o, file, sym⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨q, marked, object, same⟩ := mark
  have got := h.defined q marked
  have object : q.1 = x.object f := object
  have kind : s.kind ≠ .section_ := by
    intro e
    unfold Link.definition at means
    rw [e] at means
    split at means <;> first | contradiction | cases means
  rw [same, fits.defined f i o s file sym kind defines] at got
  rw [fits.defined f i o s file sym kind defines] at same
  have index := counted f o i s
  unfold ObjectFile.held at got same
  unfold Link.definition at means
  split at means
  case h_6 =>
    obtain ⟨_, _, means⟩ := bind_ok means
    cases means
    simp_all [Marks.has, marks]
  all_goals cases means
  all_goals
    rename_i n kind definition
    obtain ⟨m, own⟩ := Option.isSome_iff_exists.mp (index n file sym definition)
    simp only [definition, kind] at got same own
    simp only [own, Option.map_some] at got same
    first
    | exact ⟨o, m, file, own, by rw [← object]; exact got⟩
    | exact ⟨o, m, q, file, own, marked, object, same⟩

/-- What a reference means is marked if the symbol that it goes to is. -/
theorem Walked.Reached.referent (h : w.Reached x l (w.marks x l live)) (fits : x.Fits l) (counted : l.Counted) (picks : Chosen l)
    {f i t offset} (mark : w.symbol (x.to f i)) (means : l.referent f i = .ok (.thing t offset)) : (w.marks x l live).has t := by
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
    obtain ⟨_, defines, means⟩ := bind_ok means
    have kind : s.kind ≠ .section_ := by
      intro e
      unfold Link.definition at means
      rw [e] at means
      split at means <;> first | contradiction | cases means
    rw [fits.own f i s at_ kind own] at mark
    refine h.marked fits counted at_ ?_ ⟨_, mark, rfl, rfl⟩ means
    unfold require at defines
    split at defines
    · assumption
    · cases defines
  rename_i shared
  split at means
  · rename_i r chosen
    obtain ⟨d, at', means⟩ := bind_ok means
    obtain ⟨_, same, means⟩ := bind_ok means
    have offered := picks.offered _ r chosen
    unfold Link.offers at offered
    simp only [must_ok at', Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at offered
    have kinds : d.kind = s.kind := by
      unfold require at same
      split at same
      · simp_all
      · cases same
    obtain ⟨object, held, _⟩ := fits.chosen f i s r at_ (kinds ▸ offered.2.2) (by simpa using shared) chosen
    exact h.marked fits counted (must_ok at') offered.1 ⟨_, mark, object, held⟩ means
  · exact Marks.has_of_none (undefined_nowhere means).2

/-- The offset of a section claims nothing. -/
theorem claims_kind {im f here fx c} (h : l.claim im f here fx = .ok c) : fx.kind ≠ 9 := by
  intro e
  unfold Link.claim at h
  rw [e] at h
  cases h

/-- **The marks of the walk are closed**, if it has the roots of the claim. -/
theorem Walked.Reached.closed (h : w.Reached x l (w.marks x l live)) (fits : x.Fits l) (counted : l.Counted) (picks : Chosen l)
    (direct : ∀ f ∈ l.direct, f ∈ live) (lives : ∀ t f, (w.marks x l live).has t → t.file? = some f → f ∈ live)
    (exports : ∀ name ∈ l.required, (w.marks x l live).Exports l name) : (w.marks x l live).Closed l where
  direct
  live := lives
  leads _ _ _ _ _ _ _ _ _ _ marked fields mem target r claim _ := h.referent fits counted picks (h.named _ _ _ _ _ marked fields mem (claims_kind claim) target) r
  exports

/-! ## Exports -/

/-- Whether `--export` needs a name to exist. -/
def Link.Demanded (l : Link) (name : String) : Prop :=
  name ∈ l.options.exports ∧ l.absent name = false ∧ l.lent name = false ∧ (l.options.ignoreExports = false ∨ l.has name = true)

/-- The roots that exports need. -/
structure Walked.Roots (w : Walked) (x : Selected) (l : Link) (k : Marks) : Prop where
  /-- Names that options ask for. -/
  asked : ∀ name r, name ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined → l.chosen[name]? = some r →
    w.reaches x (x.object r.1, r.2)
  /-- Symbols that are exported for their flags. -/
  flagged : ∀ r s, l.symbol? r = some s → l.defines r = true → Symbol.isLocal s = false → l.chosen[s.name]? = some r →
    Symbol.exported s = true ∨ l.options.exportAll = true ∨ l.options.exportDynamic = true ∧ Symbol.hidden s = false →
    w.reaches x (x.object r.1, r.2)
  /-- `--entry` and `--export` can also ask for a name that no symbol has. Then it is the linker's own. Linkers refuse any other name, also
  if a function has it as its `export_name`. -/
  granted : ∀ name, l.chosen[name]? = none → l.options.entry = some name ∧ l.lent name = false ∨ l.Demanded name → .thing (.made name) 0 ∈ l.exported name

/-- A name of the linker's own can be exported, whatever is marked. -/
theorem Marks.exports_made {k : Marks} {name : String} (mem : .thing (.made name) 0 ∈ l.exported name) : k.Exports l name := by
  have has : ∀ u offset, Referent.thing (.made name) 0 = .thing u offset → k.has u := by
    intro u offset e; cases e; trivial
  refine .inr (.inr (.inr ?_))
  have from_ := mem
  unfold Link.exported at from_
  simp only [List.mem_append] at from_
  rcases from_ with (h | h) | h
  · obtain ⟨f, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨e, _, h⟩ := List.mem_filterMap.mp h
    split at h <;> cases h
  · rw [Option.mem_toList] at h
    obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases e : l.definition r.1 s with
    | error => rw [e] at h; cases h
    | ok d =>
      rw [e] at h
      cases h
      unfold Link.definition at e
      split at e <;> try cases e
      obtain ⟨_, _, e⟩ := bind_ok e
      cases e
  · split at h
    · cases h
    obtain ⟨kind, list, h⟩ := List.mem_filterMap.mp h
    split at h
    case isFalse => cases h
    case isTrue is_ =>
    have made : isMade l.options kind name = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at is_
      rcases is_ with is_ | ⟨rfl, rfl⟩
      · unfold Link.makes at is_
        simp only [Bool.and_eq_true] at is_
        exact is_.1.1
      · rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at list
    rcases list with rfl | rfl | rfl | rfl
    · exact ⟨.func, _, mem, .thing (.made name) 0, by simp [Link.exportClaim, made], has⟩
    · exact ⟨.global, _, mem, .thing (.made name) 0, by simp [Link.exportClaim, made], has⟩
    · by_cases also : isMade l.options .global name = true
      · exact ⟨.global, _, mem, .thing (.made name) 0, by simp [Link.exportClaim, also], has⟩
      · exact ⟨.global, _, mem, .pointer (.made name) 0, by simp [Link.exportClaim, also, made], has⟩
    · exact ⟨.table, _, mem, .thing (.made name) 0, by simp [Link.exportClaim, made], has⟩

/-- If no input defines a name that the link has, it is the linker's own. -/
theorem Link.exported_made {name : String} (has : l.has name = true) (none_ : l.chosen[name]? = none) :
    .thing (.made name) 0 ∈ l.exported name := by
  have free : l.chosen.contains name = false := by rw [Std.HashMap.contains_eq_isSome_getElem?, none_]; rfl
  unfold Link.has at has
  rw [free, Bool.false_or] at has
  simp only [Bool.and_eq_true] at has
  obtain ⟨⟨own, _⟩, shared⟩ := has
  suffices ∃ k ∈ [SymbolKind.func, .global, .data, .table], l.makes k name = true by
    obtain ⟨k, mem, makes⟩ := this
    unfold Link.exported
    simp only [List.mem_append]
    refine .inr ?_
    rw [ite_eq_right (by simp [free])]
    exact List.mem_filterMap.mpr ⟨k, mem, by simp [makes]⟩
  unfold Link.makes
  rw [shared]
  unfold Options.madeNames at own
  simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton] at own
  rcases own with ((own | own) | own) | rfl
  · exact ⟨.func, by simp, by simp [isMade, own]⟩
  · exact ⟨.global, by simp, by simp [isMade, own]⟩
  · exact ⟨.data, by simp, by simp [isMade, own]⟩
  · exact ⟨.table, by simp, by simp [isMade]⟩

/-- **What Bald refuses is enough for `Walked.Roots.granted`.** Bald proves `right` as `names_granted`, where a name can also be missing from a
library. Nothing is exported by that. -/
theorem Link.granted {name : String} (none_ : l.chosen[name]? = none) (needs : l.options.entry = some name ∧ l.lent name = false ∨ l.Demanded name)
    (right : .thing (.made name) 0 ∈ l.exported name ∨ (l.supplied[name]?).isSome = true ∨
      l.options.entry ≠ some name ∧ (l.absent name = true ∨ l.options.ignoreExports = true)) : .thing (.made name) 0 ∈ l.exported name := by
  rcases right with made | supplied | ⟨entry, absent | ignore⟩
  · exact made
  · have kept : l.lent name = false := needs.elim (·.2) (·.2.2.1)
    have free : l.chosen.contains name = false := by rw [Std.HashMap.contains_eq_isSome_getElem?, none_]; rfl
    have offered : l.supplied.contains name = true := by rw [Std.HashMap.contains_eq_isSome_getElem?]; exact supplied
    unfold Link.lent at kept
    rw [offered, free, Bool.not_false, Bool.and_true, Bool.true_and, List.all_eq_false] at kept
    obtain ⟨k, mem, makes⟩ := kept
    unfold Link.exported
    simp only [List.mem_append]
    refine .inr ?_
    rw [ite_eq_right (by simp [free])]
    exact List.mem_filterMap.mpr ⟨k, mem, by simp [show l.makes k name = true by simpa using makes]⟩
  · have needs := (needs.resolve_left fun h => entry h.1).2.1
    simp [absent] at needs
  · have needs := (needs.resolve_left fun h => entry h.1).2.2.2
    simp only [ignore, Bool.true_eq_false, false_or] at needs
    exact Link.exported_made needs none_

/-- A marked definition can be exported under the name of its symbol. -/
theorem Walked.Reached.exports_symbol (h : w.Reached x l (w.marks x l live)) (fits : x.Fits l) (counted : l.Counted) {r s}
    (sym : l.symbol? r = some s) (defines : l.defines r = true)
    (mark : w.reaches x (x.object r.1, r.2)) (chosen : l.chosen[s.name]? = some r) (sound : ∃ d, l.definition r.1 s = .ok d) :
    (w.marks x l live).Exports l s.name := by
  obtain ⟨d, hx⟩ := sound
  refine .inr (.inr (.inr ?_))
  have listed : d ∈ l.exported s.name := by
    unfold Link.exported
    simp only [List.mem_append]
    refine .inl (.inr ?_)
    rw [Option.mem_toList, Option.bind_eq_some_iff]
    exact ⟨r, chosen, Option.bind_eq_some_iff.mpr ⟨s, sym, by rw [hx]; rfl⟩⟩
  have has : ∀ u offset, d = .thing u offset → (w.marks x l live).has u :=
    fun u offset e => h.marked fits counted (f := r.1) (i := r.2) sym defines mark (e ▸ hx)
  have : ∃ space c, l.exportClaim (l.wrapsCommands (w.marks x l live).live (w.marks x l live).holds) space d = some c := by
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
  exact ⟨space, d, listed, c, claim, has⟩

/-- A marked definition can be exported under each name that the claim gives it. -/
theorem Walked.Reached.exports (h : w.Reached x l (w.marks x l live)) (fits : x.Fits l) (counted : l.Counted) {r s} (sym : l.symbol? r = some s)
    (defines : l.defines r = true) (mark : w.reaches x (x.object r.1, r.2)) (chosen : l.chosen[s.name]? = some r)
    (sound : ∃ d, l.definition r.1 s = .ok d) {name} (mem : name ∈ l.namesOf r s) : (w.marks x l live).Exports l name := by
  unfold Link.namesOf at mem
  split at mem
  · cases List.mem_singleton.mp mem
    exact h.exports_symbol fits counted sym defines mark chosen sound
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
      exact h.marked fits counted (offset := 0) (f := r.1) (i := r.2) sym defines mark (by unfold Link.definition; rw [kind, definition])

/-- Each required name is that of something marked. -/
theorem Walked.Roots.required (roots : w.Roots x l (w.marks x l live)) (h : w.Reached x l (w.marks x l live))
    (fits : x.Fits l) (counted : l.Counted) (picks : Chosen l) (sound : ∀ r s, l.symbol? r = some s → l.defines r = true → s.kind ≠ .section_ → ∃ d, l.definition r.1 s = .ok d) :
    ∀ name ∈ l.required, (w.marks x l live).Exports l name := by
  have option : ∀ name ∈ l.options.entry.toList ++ l.options.exports ++ l.options.exportsIfDefined, 
      (l.chosen[name]? = none → .thing (.made name) 0 ∈ l.exported name) → ∀ n ∈ l.asked name, (w.marks x l live).Exports l n := by
    intro name asks own n mem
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
      exact h.exports fits counted sym defines (roots.asked _ _ asks chosen) chosen (sound _ _ sym defines kind) mem
    · rename_i missing
      rw [List.mem_singleton] at mem
      subst mem
      cases chosen : l.chosen[n]? with
      | none => exact Marks.exports_made (own chosen)
      | some r =>
        have offered := picks.offered n r chosen
        unfold Link.offers at offered
        cases sym : l.symbol? r with
        | none => simp [sym] at offered
        | some s => rw [chosen] at missing; simp [sym] at missing
  intro name mem
  unfold Link.required at mem
  simp only [List.mem_append] at mem
  rcases mem with ((((mem | mem) | mem) | mem) | mem) | mem
  · exact .inl mem
  · obtain ⟨y, hx, mem⟩ := List.mem_flatMap.mp mem
    have hx := List.mem_filter.mp hx
    have asks := Option.mem_toList.mp hx.1
    exact option y (by simp [asks]) (fun none_ => roots.granted y none_ (.inl ⟨asks, by simpa using hx.2⟩)) _ mem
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
          exact h.exports_symbol fits counted sym defines (roots.flagged r s sym defines shared chosen (.inr (.inl all))) chosen (sound _ _ sym defines kind)
    · cases mem
  · obtain ⟨y, hx, mem⟩ := List.mem_flatMap.mp mem
    have hx := List.mem_filter.mp hx
    exact option y (by simp [hx.1]) (fun none_ => roots.granted y none_ (.inr ⟨hx.1, by simpa [and_assoc] using hx.2⟩)) _ mem
  · obtain ⟨y, hx, mem⟩ := List.mem_flatMap.mp mem
    exact option y (by simp [(List.mem_filter.mp hx).1]) (Link.exported_made (List.mem_filter.mp hx).2) _ mem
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
        exact h.exports fits counted sym (by simpa using ok.1) (roots.flagged r s sym (by simpa using ok.1) (by simpa using ok.2.1) ok.2.2 (by simpa using flags))
          ok.2.2 (sound _ _ sym (by simpa using ok.1) offered.2.2) mem
      · cases mem

end WasmLink.Meaning
