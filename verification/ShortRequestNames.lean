import ShortInsistProofs

/-! From the strong marks of the selected input objects to the names of all loader requests. -/
namespace Short
open CoreLink (letters ofLetters)
open SystemLink (Choosing Entered)
open SystemLink.Meaning

variable {x : Inputs} {r : Request} {c : Case} {moves : Bool}

/-- The two directions needed for a strong request and for ruling out a weak one.
The reverse direction excludes definitions provided by options or regular objects. -/
structure RequestMarks (x : Inputs) (r : Request) (c : Case) : Prop extends Names x r c where
  required : ∀ n : String, n ∉ c.options.definitions.map (·.name) → OnlyRefers x (letters n) →
    InputInsists x r (letters n) →
    ∃ k g, c.link.source.index[n]? = some k ∧ c.link.source.globals[k]? = some g ∧ g.name = n ∧ g.firm = true

/-- The search supplies the marks, including the index bound needed before reading a global.
The separate wanted bit (a request by a library) is still a premise. -/
theorem request_marks {inputs : List SystemLink.Input} {fate : SystemLink.Fate} {index : Std.HashMap String Nat}
    (ok : SystemLink.settleNames c.options inputs = .ok (fate,index)) (source : c.link.source = fate.link.source)
    (strict : c.options.tolerant = false ∧ c.options.ignored = []) :
    ∃ m files ch es, SystemLink.Searched c.options inputs files ∧ (SystemLink.asking c.options m).Chooses files ch es ∧
    c.link.source.libraries = ch.libraries ∧
    ∀ {x : Inputs} {r : Request}, RequestObjects x ch →
      (∀ o ∈ plainObjects x, ∀ s ∈ o.symbols, s.common = true → s.bind ≠ 2) →
      (∀ n, letters n ∈ r.asked → n ∈ (SystemLink.request c.options).wanted) →
      (∀ i s, c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 →
        ∀ n ∈ (ofLetters s.name :: s.version.toList.map fun v => ofLetters s.name ++ "@" ++ ofLetters v.2),
          n ∈ (SystemLink.request c.options).wanted → letters n ∈ r.asked) →
      (∀ (n : String) (k : Nat), c.link.source.index[n]? = some k → c.link.source.globals[k]!.wanted = true →
        ∃ l ∈ c.link.source.libraries.toList, ∃ y ∈ l.symbols, y.defined = false ∧ y.binding ≠ 2 ∧ y.wanted = n) →
      Agree SharedAlike (libraries x) c.link.source.libraries.toList → c.shared = r.shared →
      (c.options.defs = true ↔ "defs" ∈ r.settings) → RequestMarks x r c := by
  obtain ⟨m,files,ch,es,searched,chosen,libraries_,indexed,unexcused,both⟩ := firm_from ok strict
  refine ⟨m,files,ch,es,searched,chosen,by rw [source,libraries_],?_⟩
  intro x r objects_ storage roots command wanted libs shared defs
  obtain ⟨forward,back⟩ := both objects_ storage
  refine ⟨⟨?_,?_,wanted,libs,shared,defs⟩,?_⟩
  · rintro i s row_ open_ n mem ⟨k,at_,firm,_⟩
    rw [source] at at_ firm
    obtain ⟨g,row,rfl⟩ := indexed n k at_
    rw [getElem!_def,row] at firm
    exact (forward k g row firm).imp_left (command i s row_ open_ _ mem)
  · intro n k at_
    rw [source] at at_ ⊢
    obtain ⟨g,row,_⟩ := indexed n k at_
    rw [getElem!_def,row]
    exact unexcused k g row
  · intro n free only insists
    rw [source]
    exact back n free only (Or.imp_left (roots n) insists)

/-- If a library supplies the request, its row answers either to the bare name
or to that name followed by its own version. -/
theorem supplied_spelling {n : Name} {o : Object} {t : NameRow} (from_ : supplied x n = some (o,t)) :
    n = t.name ∨ ∃ v ∈ t.version, n = versioned t.name v.2 := by
  unfold supplied at from_
  obtain ⟨_,_,_,_,here,_⟩ := List.findSome?_eq_some_iff.mp from_
  obtain ⟨_,row,made⟩ := Option.map_eq_some_iff.mp here
  cases made
  have found := List.find?_some row
  simp only [Bool.and_eq_true,List.contains_iff_mem] at found
  have mem := found.2
  unfold NameRow.names at mem
  split at mem
  · exact .inr (by simpa [eq_comm] using mem)
  · rcases List.mem_cons.mp mem with h | h
    · exact .inl h
    · exact .inr (by simpa [eq_comm] using h)

/-- The detailed test includes both spellings. Keeping the second one matters
when only an explicit reference to f@V insists on the row. -/
theorem requested_spelling {n : Name} {s : SystemLink.View.Symbol}
    (own : ownDefinition x n = none) (plain : supplied x n = none → splitName n = (n,none))
    (bare : ∀ o t, supplied x n = some (o,t) → 64 ∉ t.name)
    (asks : asked x r [] n = some (s.name,s.version.map fun v => (sysvHash v.2,v.2))) :
    ofLetters n ∈ ofLetters s.name :: s.version.toList.map (fun v => ofLetters s.name ++ "@" ++ ofLetters v.2) := by
  unfold asked at asks
  rw [own] at asks
  dsimp only at asks
  split at asks
  · cases asks
  rw [ite_eq_right (by simp)] at asks
  split at asks
  · cases asks
  simp only [Option.some.injEq,Prod.mk.injEq] at asks
  obtain ⟨base,ver⟩ := asks
  cases from_ : supplied x n with
  | none =>
    rw [plain from_] at base
    exact List.mem_cons.mpr (.inl (congrArg ofLetters base))
  | some pair =>
    obtain ⟨o,t⟩ := pair
    rw [from_] at ver
    rcases supplied_spelling from_ with h | ⟨v,mv,h⟩
    · rw [h,(base_name (bare o t from_) []).1] at base
      rw [h,base]; exact List.mem_cons_self ..
    · rw [h,(base_name (bare o t from_) v.2).2] at base
      obtain ⟨w,mw,rfl⟩ := Option.map_eq_some_iff.mp (ver.symm.trans mv)
      refine List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨w,Option.mem_toList.mpr mw,?_⟩))
      rw [h,base]
      simp [versioned,ofLetters,String.append_assoc]

theorem asked_base {n b : Name} {v : Option Version} (a : asked x r [] n = some (b,v)) :
    (splitName n).1 = b := by
  unfold asked at a
  dsimp only at a
  split at a
  · cases a
  split at a
  · split at a
    · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp a
      exact congrArg Prod.fst e
    · cases a
  · split at a
    · cases a
    · exact congrArg Prod.fst (Option.some.inj a)

/-- Remaining search facts for an input insisting on the base of an undefined weak row.
A versioned reference must have a supplier. When a version is recorded, the provider
must agree too, since the detailed comparison includes its soname. -/
structure WeakSearch (x : Inputs) (c : Case) (n : String) (s : SystemLink.View.Symbol)
    (ch : Choosing) (es : List Entered) : Prop where
  free : n ∉ c.options.definitions.map (·.name)
  only : OnlyRefers x (letters n)
  own : ownDefinition x (letters n) = none
  plain : supplied x (letters n) = none → splitName (letters n) = (letters n,none)
  bare : ∀ o t, supplied x (letters n) = some (o,t) → 64 ∉ t.name
  script : n ∉ (SystemLink.request c.options).assigned
  objects_ : ∀ a b lost, Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n
  same : Agree (Answers n (SystemLink.request c.options).supplied) (libraries x) (es.filterMap Entered.library?)
  outside : n ∉ (SystemLink.request c.options).supplied.supplied
  leads : ∀ k, c.link.source.index[n]? = some k → LedTo c ch n k
  library : ∀ l j lib, ch.owner n = (.shared l j,false) → ch.libraries[l]? = some lib →
    ∀ v ∈ s.version, lib.symbols[j]!.version.map letters = some v.2 → v.1 = letters lib.soname

/-- All of the names clause of Requests, including defined, weak and versioned rows. -/
theorem Loaded.request_names (h : Loaded c moves) (ok : c.requests = true) (versions_ : c.versioned = true)
    (loaded : c.loaded = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) (hash : c.hashed = true) (tagged : tags c.bytes ≠ [])
    (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true)
    (bounds : ∀ e ∈ entries c.bytes, e.symbol ≠ 0 → e.kind ≠ 5 → e.symbol < c.places.count)
    (ordinary : ∀ i < c.places.count, (nameRow c.bytes i).place = 0 →
      64 ∉ (nameRow c.bytes i).name ∧ ∀ a ∈ (nameRow c.bytes i).name, a < 256)
    (marks : RequestMarks x r c) {files : List SystemLink.Input} {ch : Choosing} {es : List Entered}
    (chosen : (SystemLink.request c.options).Chooses files ch es) (libs : c.link.source.libraries = ch.libraries)
    (search : ∀ i s, c.view.symbol c.bytes i = some s → (nameRow c.bytes i).place = 0 → (nameRow c.bytes i).bind = 2 →
      ∀ n, InputInsists x r n → (splitName n).1 = s.name →
        letters (ofLetters n) = n ∧ WeakSearch x c (ofLetters n) s ch es) :
    ∀ e ∈ entries c.bytes, let q := nameRow c.bytes e.symbol
    e.symbol = 0 ∨ e.kind = 5 ∨ q.place ≠ 0 ∧ (∃ t ∈ tables c.bytes, e.symbol ∈ t q.name) ∨ q.place = 0 ∧ q.visibility = 0 ∧
      (q.bind = 2 ∧ (∀ n, InputInsists x r n → asked x r [] n ≠ some (q.name,q.version)) ∨ q.bind ≠ 2 ∧
        (∃ n, InputInsists x r n ∧ (splitName n).1 = q.name) ∧ ((supplied x (q.version.elim q.name fun v => versioned q.name v.2)).isSome = true ∨
          r.shared = true ∧ "defs" ∉ r.settings ∧ q.version = none ∨ Idle x r c.bytes e)) := by
  intro e mem
  by_cases zero : e.symbol = 0
  · exact .inl zero
  by_cases copy : e.kind = 5
  · exact .inr (.inl copy)
  have inside := bounds e mem zero copy
  refine .inr (.inr ?_)
  by_cases open_ : (nameRow c.bytes e.symbol).place = 0
  · obtain ⟨bare,small⟩ := ordinary _ inside open_
    obtain ⟨seen,why⟩ := h.names_row ok versions_ loaded close once low mem zero inside open_ bare small marks.toNames
    refine .inr ⟨open_,seen,?_⟩
    rcases why with ⟨weak,_⟩ | strong
    · refine .inl ⟨weak,?_⟩
      intro n insists asks
      obtain ⟨s,at_,name,why,_,_⟩ := h.requested ok loaded mem zero inside open_
      rcases why with ⟨_,no⟩ | ⟨strong,_⟩
      · obtain ⟨exact_,facts⟩ := search _ s at_ open_ weak n insists ((asked_base asks).trans name.symm)
        rw [← exact_] at insists asks
        have firm := marks.required _ facts.free facts.only insists
        have spelled := requested_spelling (s := s) facts.own facts.plain facts.bare
          (by rw [asks,name,h.requested_version versions_ close once low inside open_ at_])
        rw [exact_] at spelled
        exact h.weak_row versions_ close once low inside open_ at_ (fun f => no ⟨_,spelled,f⟩) firm chosen
          facts.script facts.objects_ facts.same facts.outside facts.leads libs facts.library facts.plain facts.own asks
      · exact absurd weak strong
    · exact .inr strong
  · exact .inl ⟨open_,h.defined_found hash tagged readable inside open_⟩

end Short
