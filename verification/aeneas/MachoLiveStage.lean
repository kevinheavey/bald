import MachoLiveRun
import MachoLinkWalked

/-! From the marks of the walk to the stage `Keeps` of the claim. `Shows` says what the objects stand for in the words of the Lean linker, as `held`
in MachoInputHeld does for the reader. -/
open Aeneas Aeneas.Std Result bald_macho_live MachoLiveStep MachoLiveRun
open MachoLink.Bald (Parts Walked)
namespace MachoLiveStage
variable {σ : Type} [Foreign σ] [Calls σ]

/-- An object of the walk and what Bald has read of it, after the cut. Row by row and section by section they are the same. -/
structure Shows (x : Object (σ := σ)) (q : Parts) : Prop where
  arch : q.held.arch = .x64 ↔ x.cputype.val = 16777223
  arm : q.held.arch ≠ .x64 → x.cputype.val = 16777228
  sections : q.held.sections.length = x.sections.val.length
  records : ∀ (n : Nat) rs, q.held.records[n]? = some rs → ∃ s, x.sections.val[n]? = some s ∧ rs = s.relocs.val.map MachoLiveRecords.recordOf
  rows : ∀ (r : Nat) (y : MachoLink.Read.Row), q.held.rows[r]? = some y → ∃ z, x.symbols.val[r]? = some z ∧ y.type = z.n_type.val ∧ y.desc = z.n_desc.val
  home : q.home = x.sym_sect.val.map (UScalar.val ·)
  /-- The names of sections for unwind records. -/
  frames : ∀ (n : Nat) s t, x.sections.val[n]? = some s → q.held.sections[n]? = some t → t.name ≠ "__eh_frame" → t.name ≠ "__compact_unwind" →
    bald_macho_input.MachoSection.is_section s .EhFrame = ok false ∧ bald_macho_input.MachoSection.is_section s .CompactUnwind = ok false

def at_ (a : Ref) (o n : Nat) : Prop := UScalar.val a.object = o ∧ UScalar.val a.section = n

theorem at_one {a b : Ref} {o n : Nat} (h : at_ a o n) (h' : at_ b o n) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have e1 : a1 = b1 := UScalar.eq_of_val_eq (h1.trans h3.symm)
  have e2 : a2 = b2 := UScalar.eq_of_val_eq (h2.trans h4.symm)
  rw [e1, e2]

/-- **The marks in plain types.** `ids` has the number of each name. -/
def walked (g : Setting σ) (parts : Nat → Option Parts) (ids : String → Name) (marked : Ref → Prop) (referred : Name → Prop) : Walked where
  parts := parts
  literals o n m := ∃ a b, at_ a o n ∧ at_ b o m ∧ Refers g.graph g.called a (.node b)
  live o n := ∃ a, at_ a o n ∧ marked a
  uses s := referred (ids s)
  leads s := (g.leads (ids s)).map fun a => (UScalar.val a.object, UScalar.val a.section)

/-- What is taken as given of the objects and names. -/
structure Knows (g : Setting σ) (parts : Nat → Option Parts) (ids : String → Name) : Prop where
  objects : ∀ o q, parts o = some q → ∃ x, g.graph.objects.val[o]? = some x ∧ Shows x q
  /-- Every symbol goes by the number of its name. -/
  names : ∀ (o r : Std.U32) q y, parts o.val = some q → q.held.rows[r.val]? = some y → g.called o r = ids y.name

open MachoLiveRecords

private theorem small (r : Info) : (recordOf r).number < 2^24 := Nat.mod_lt _ (by decide)

/-- **Whatever the plain records refer to, the walk's do as well.** -/
theorem refers {g : Setting σ} {parts : Nat → Option Parts} {ids : String → Name} (knows : Knows g parts ids) {o n : Nat} {q : Parts} {a : Ref} (here : at_ a o n)
    (known : parts o = some q) (plain : q.ordinary n) {marked : Ref → Prop} {referred : Name → Prop} {e : Nat ⊕ String}
    (h : MachoLink.Bald.Refers q ((walked g parts ids marked referred).literals o) n e) : match e with
      | .inl m => ∃ b, at_ b o m ∧ Refers g.graph g.called a (.node b)
      | .inr s => Refers g.graph g.called a (.name (ids s)) := by
  obtain ⟨x, hx, shows_⟩ := knows.objects o q known
  obtain ⟨rfl, rfl⟩ := here
  -- A record of the section.
  have record : ∀ {rs r}, q.held.records[UScalar.val a.section]? = some rs → r ∈ rs → MachoLink.Bald.carries q.held.arch r = false →
      ∃ s, ∃ k : Nat, ∃ r', x.sections.val[UScalar.val a.section]? = some s ∧ s.relocs.val[k]? = some r' ∧ recordOf r' = r ∧ carries (speaks x.cputype) r' = false ∧
        bald_macho_input.MachoSection.is_section s .EhFrame = ok false ∧ bald_macho_input.MachoSection.is_section s .CompactUnwind = ok false := by
    intro rs r hrs mem whole
    obtain ⟨s, hs, rfl⟩ := shows_.records _ _ hrs
    obtain ⟨r', mem', rfl⟩ := List.mem_map.mp mem
    obtain ⟨k, hk⟩ := List.getElem?_of_mem mem'
    have lt : UScalar.val a.section < q.held.sections.length := by rw [shows_.sections]; exact (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨n1, n2⟩ := plain _ (List.getElem?_eq_getElem lt)
    obtain ⟨f1, f2⟩ := shows_.frames _ _ _ hs (List.getElem?_eq_getElem lt) n1 n2
    refine ⟨s, k, r', hs, hk, rfl, ?_, f1, f2⟩
    unfold carries
    unfold MachoLink.Bald.carries at whole
    by_cases x64 : q.held.arch = .x64
    · have := shows_.arch.mp x64
      simp [speaks, this, isArm]
    · have := shows_.arm x64
      have e : (q.held.arch != .x64) = true := by simpa using x64
      rw [e, Bool.true_and] at whole
      rw [whole]; simp
  -- And its number as the walk has it.
  have number : ∀ r : Info, ∃ i : Std.U32, i.val = (recordOf r).number := fun r => ⟨⟨BitVec.ofNat 32 (recordOf r).number⟩, by
    have := small r
    show (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat]; omega⟩
  have row : ∀ {r : Nat} {y : MachoLink.Read.Row}, q.held.rows[r]? = some y → ∃ z, x.symbols.val[r]? = some z ∧ external z = y.external ∧ inside z = (y.kind == 0xe) ∧ weak z = y.weak := by
    intro r y hr
    obtain ⟨z, hz, type, desc⟩ := shows_.rows r y hr
    refine ⟨z, hz, ?_, ?_, ?_⟩
    · simp only [external, MachoLink.Read.Row.external, type]
    · simp only [inside, MachoLink.Read.Row.kind, type]
    · simp only [weak, inside, MachoLink.Read.Row.weak, MachoLink.Read.Row.kind, type, desc]
  cases h with
  | @part _ _ m records mem whole plain is known' =>
    obtain ⟨s, k, r', hs, hk, rfl, whole, f1, f2⟩ := record records mem whole
    have lt := small r'
    refine ⟨⟨a.object, ⟨BitVec.ofNat 32 m⟩⟩, ⟨rfl, ?_⟩, .field hx hs f1 f2 ⟨k, r', hk, whole, .section_ plain ?_ ?_⟩⟩
    all_goals
      have : (⟨BitVec.ofNat 32 m⟩ : Std.U32).val = m := by
        show (BitVec.ofNat 32 _).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      first | exact this | (rw [this]; first | exact is | (rw [← shows_.sections]; exact known'))
  | own records mem whole symbolic row' kind alone home known' =>
    obtain ⟨s, k, r', hs, hk, rfl, whole, f1, f2⟩ := record records mem whole
    obtain ⟨z, hz, e1, e2, e3⟩ := row row'
    rw [shows_.home, List.getElem?_map] at home
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp home
    exact ⟨⟨a.object, t⟩, ⟨rfl, rfl⟩, .field hx hs f1 f2 ⟨k, r', hk, whole, .own symbolic hz (by rw [e2, kind]; rfl) (by rw [e1, e3]; exact alone) ht
      (by rw [← shows_.sections]; exact known')⟩⟩
  | literal leads =>
    obtain ⟨a', b, ha, hb, h⟩ := leads
    cases at_one ha ⟨rfl, rfl⟩
    exact ⟨b, hb, h⟩
  | «name» records mem whole symbolic row' others =>
    obtain ⟨s, k, r', hs, hk, rfl, whole, f1, f2⟩ := record records mem whole
    obtain ⟨z, hz, e1, _, _⟩ := row row'
    obtain ⟨i, hi⟩ := number r'
    dsimp only
    rw [← knows.names a.object i q _ known (by rw [hi]; exact row')]
    exact .field hx hs f1 f2 ⟨k, r', hk, whole, .name symbolic hz (by rw [e1]; exact others) hi⟩

/-- **The marks of the walk are closed**, in the words of the stage. -/
theorem closes {g : Setting σ} {parts : Nat → Option Parts} {ids : String → Name} (knows : Knows g parts ids) {marked : Ref → Prop} {referred : Name → Prop}
    (walk : ∀ n, marked n → (∀ m, Lead g n (.node m) → marked m) ∧ ∀ k, Lead g n (.name k) → referred k)
    (names : ∀ k, referred k → ∀ n, g.leads k = some n → marked n) {support : List Ref} (joins : ∀ a ∈ support, Wakes g marked referred a → marked a)
    (all : ∀ o q (n : Nat) s, parts o = some q → q.held.sections[n]? = some s → s.flags &&& 0x8000000 ≠ 0 → q.ordinary n → ∃ a, at_ a o n ∧ (a ∈ support ∨ marked a)) :
    (walked g parts ids marked referred).Closed where
  fields o q n known live plain e h := by
    obtain ⟨a, here, live⟩ := live
    have := refers knows here known plain h
    cases e with
    | inl m => obtain ⟨b, hb, h⟩ := this; exact ⟨b, hb, (walk a live).1 b (.inl h)⟩
    | inr s => exact (walk a live).2 _ (.inl this)
  names s r uses to_ := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp to_
    exact ⟨a, ⟨rfl, rfl⟩, names _ uses a ha⟩
  supports o q n s known at' flag plain e h reason := by
    obtain ⟨a, here, now⟩ := all o q n s known at' flag plain
    rcases now with mem | live
    · refine ⟨a, here, joins a mem ?_⟩
      have := refers knows here known plain h
      rcases reason with marked' | ⟨s, r, rfl, to_, live⟩
      · cases e with
        | inl m =>
          obtain ⟨b, hb, h⟩ := this
          obtain ⟨b', hb', live⟩ := marked'
          cases at_one hb hb'
          exact .inl ⟨b, h, live⟩
        | inr s => exact .inr ⟨_, this, .inl marked'⟩
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp to_
        obtain ⟨b', hb', live⟩ := live
        cases at_one (⟨rfl, rfl⟩ : at_ b _ _) hb'
        exact .inr ⟨_, this, .inr ⟨b, hb, live⟩⟩
    · exact ⟨a, here, live⟩

variable {S T : Type} {g : Setting σ} {marks : graph.Marks S} {log : S → Asked}

/-- **Bald keeps all that a program needs**: when `settle` returns, the marks have it. The names in `taken` are those that the command asks for. -/
theorem kept_all {taken : Name → Prop} {inst : walk.Rounds T} {start : T → List Ref} {jobs : T → List (Job S)} (runs : Runs g marks log taken inst start jobs)
    (good : g.Good) (logged : Logged marks log) {t t' : T} {frontier support : Stack} (roots : start t = frontier.val)
    (known : ∀ k, taken k → ∀ n, g.leads k = some n → n ∈ frontier.val) (run : walk.settle inst t frontier support = ok t')
    {parts : Nat → Option Parts} {ids : String → Name} (knows : Knows g parts ids)
    (all : ∀ o q (n : Nat) s, parts o = some q → q.held.sections[n]? = some s → s.flags &&& 0x8000000 ≠ 0 → q.ordinary n →
      ∃ a, at_ a o n ∧ (a ∈ support.val ∨ a ∈ frontier.val))
    {l : MachoLink.Meaning.Link} {x : MachoLink.Bald.Selected} (made : MachoLink.Pieces.make l.job.resolved = .ok l.pieces) :
    let w := walked g parts ids (Reached log (start t') (jobs t')) (Referred log taken (jobs t'))
    w.Agrees l x → w.Reads l x → w.Starts l x → w.Plain l x → l.Keeps (MachoLink.Bald.Needs l) ∧ ∀ i, MachoLink.Bald.Needs l i → w.Keeps l x i := by
  intro w agrees reads starts plain
  obtain ⟨first, walk, names, joins⟩ := settled runs good logged roots known run
  exact (closes knows walk names joins fun o q n s h at' flag ordinary =>
    let ⟨a, here, or⟩ := all o q n s h at' flag ordinary
    ⟨a, here, or.imp_right (first a)⟩).stage agrees reads starts plain made

#print axioms refers
#print axioms kept_all
#print axioms closes
end MachoLiveStage
