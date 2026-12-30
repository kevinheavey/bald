import ShortTableProofs

/-! What the relocations name is in the file, and both descriptions agree on it. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {common : Nat × Nat → Option Name} {changed : Nat → Nat → Nat → Option Nat}

/-- Both descriptions find the same definitions. This is about the inputs only. -/
structure Defined (x : Inputs) (c : Case) (common : Nat × Nat → Option Name) : Prop where
  alone : ∀ k, c.plan.libraryRow k = none
  refer : ∀ f i, Usable x f i → ∃ t kind, Refers x f i t kind ∧ Meets x c common (c.link.key f i) (c.place (c.link.key f i)) t ∧ c.plan.kind (c.link.key f i) = kind
  sized : ∀ f i, f < x.size → i < x[f]!.symbols.size → i ≠ 0 → ∃ n : Nat, Sized x f i n ∧ (n : Int) = extentOf c (c.link.key f i)
  /-- A name that nothing defines and that the linker doesn't know is missing for both. -/
  absent : ∀ f i, f < x.size → i < x[f]!.symbols.size → i ≠ 0 → x[f]!.symbols[i]!.bind ≠ 0 →
    (∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0) →
    purpose x x[f]!.symbols[i]!.name = none → c.place (c.link.key f i) = .missing
  /-- One that the linker knows gets its address from the layout for both. -/
  known : ∀ f i, f < x.size → i < x[f]!.symbols.size → i ≠ 0 → x[f]!.symbols[i]!.bind ≠ 0 →
    (∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = x[f]!.symbols[i]!.name → strength x p x[p]!.symbols[j]! = 0) →
    (purpose x x[f]!.symbols[i]!.name).isSome = true → (∃ moves, c.place (c.link.key f i) = .layout moves) ∨ c.place (c.link.key f i) = .missing ∧ Vain c x[f]!.symbols[i]!.name
  /-- A place in a section is the same for both. -/
  found : ∀ f i o s v kind, f < x.size → Refers x f i (.inside o s v) kind → c.place (c.link.key f i) = .inside o s v ∧ o < x.size
  /-- The key of a symbol has its name, if the linker defines it. -/
  called : ∀ f i, f < x.size → i < x[f]!.symbols.size → i ≠ 0 → ∀ moves, c.place (c.link.key f i) = .layout moves → ascii (c.label (c.link.key f i)) = x[f]!.symbols[i]!.name
  /-- Only COMMON storage has sections behind those of the inputs. -/
  stored : ∀ q : Nat × Nat, x.size ≤ q.1 → common q = none → (origin_ c q).alloc = false

/-- A section for memory is one of the inputs or COMMON storage. -/
theorem inside_of (src : Parts x c common) (def_ : Defined x c common) {q : Nat × Nat} (own : common q = none) (alloc : (origin_ c q).alloc = true) :
    q.1 < x.size ∧ q.2 < x[q.1]!.sections.size ∧ (x.at_ q).loaded = true := by
  have h1 : q.1 < x.size := by
    apply Classical.byContradiction
    intro no
    rw [def_.stored q (by omega) own] at alloc
    cases alloc
  have h2 : q.2 < x[q.1]!.sections.size := by
    apply Classical.byContradiction
    intro no
    unfold origin_ at alloc
    rw [getElem!_neg _ q.2 (by rw [(src.parted q.1 h1).sections.1]; exact no)] at alloc
    cases alloc
  exact ⟨h1,h2,(src.at_ h1 h2).loaded.symm.trans alloc⟩

/-- The conditions that `Case.refers` tests. -/
structure Referring (c : Case) (file : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) : Prop where
  symbol : r.symbol ≠ 0 ∧ r.symbol < c.link.source.files[file]!.symbols.size
  local_ : c.link.source.files[file]!.symbols[r.symbol]!.binding ≠ 0 ∨ ∃ n, c.link.source.files[file]!.symbols[r.symbol]!.location = .inside n ∨
    c.link.source.files[file]!.symbols[r.symbol]!.location = .absolute
  missing : c.place (c.link.key file r.symbol) = .missing → c.link.source.files[file]!.symbols[r.symbol]!.binding = 2
  dynamic : c.link.source.files[file]!.symbols[r.symbol]!.binding = 2 ∨ ∀ a, c.places.edge[c.label (c.link.key file r.symbol)]? = some a →
    c.nowhere (c.label (c.link.key file r.symbol)) a = false
  small : Small c (c.link.key file r.symbol)
  alloc : ∀ g n off, c.place (c.link.key file r.symbol) = .inside g n off → (origin_ c (g,n)).alloc = true
  function : c.plan.kind (c.link.key file r.symbol) = 10 → ∃ g n off, c.place (c.link.key file r.symbol) = .inside g n off ∧ Case.mergeable (origin_ c (g,n)) = false
  extent : r.code ∈ [32,33] → 0 ≤ (((c.link.definition (c.link.key file r.symbol)).elim 0 (·.2.size) : Nat) : Int)+r.addend ∧
    (((c.link.definition (c.link.key file r.symbol)).elim 0 (·.2.size) : Nat) : Int)+r.addend < if r.code = 32 then 2^32 else 2^64
  called : r.code ∈ [2,13,15,24] → calling d r = true → c.plan.kind (c.link.key file r.symbol) ≠ 10 ∧ c.place (c.link.key file r.symbol) ≠ .missing
  plain : c.plainly (c.link.key file r.symbol) = true ∨ r.code ∈ [1,2,10,11,12,13,14,15,24,25] ∧ (r.code ∈ [2,13,15,24] → d.code = false) ∧ 0 ≤ r.addend
  vain : c.place (c.link.key file r.symbol) = .missing → Vain c (ascii (c.label (c.link.key file r.symbol))) → r.code ∈ [9,41,42,43] ∧ Elf.bytes d.data (r.offset-2) ≠ 0xff
  thread : Case.threadCode r.code = true → c.plainly (c.link.key file r.symbol) = true ∧ c.plan.kind (c.link.key file r.symbol) ≠ 10 ∧ (r.code = 20 → d.code = true) ∧
    (r.code ∈ [19,22,34,44,45,50] → r.addend = -4)

theorem referring_of {file : Nat} {d : SystemLink.Contribution} {r : SystemLink.Reloc} (ok : c.refers file d r = true) : Referring c file d r := by
  unfold Case.refers at ok
  dsimp only at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩,a9⟩,b1⟩,b0⟩,b2⟩ := ok
  refine ⟨⟨by simpa using a1,by simpa using a2⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases Bool.or_eq_true_iff.mp a3 with e | e
    · exact .inl (by simpa using e)
    · right
      cases loc : c.link.source.files[file]!.symbols[r.symbol]!.location with
      | inside n => exact ⟨n,.inl rfl⟩
      | absolute => exact ⟨0,.inr rfl⟩
      | undefined => rw [loc] at e; cases e
      | common => rw [loc] at e; cases e
  · intro e
    rw [e] at a4
    simpa using a4
  · rcases Bool.or_eq_true_iff.mp a5 with e | e
    · exact .inl (beq_iff_eq.mp e)
    · refine .inr fun a at_ => ?_
      rw [at_] at e
      simpa using e
  · refine ⟨fun g n off e => ?_,fun m e => ?_⟩
    · rw [e] at a6
      simp only [Bool.and_eq_true,decide_eq_true_eq] at a6
      exact ⟨a6.1.2,a6.2⟩
    · rw [e] at a6
      exact a6
  · intro g n off e
    rw [e] at a6
    simp only [Bool.and_eq_true] at a6
    exact a6.1.1
  · intro ten
    rw [ten] at a7
    simp only [bne_self_eq_false,Bool.false_or] at a7
    split at a7
    · rename_i g n off e; exact ⟨g,n,off,e,by simpa using a7⟩
    · cases a7
  · intro which
    simp only [List.contains_iff_mem.mpr which,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a8
    exact a8
  · intro which call
    unfold calling at call
    rw [List.contains_iff_mem.mpr which,call] at a9
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at a9
    refine ⟨a9.1,fun e => ?_⟩
    rw [e] at a9
    exact absurd a9.2 (by simp)
  · rcases Bool.or_eq_true_iff.mp b1 with e | e
    · exact .inl e
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      refine .inr ⟨List.contains_iff_mem.mp e.1.1,fun which => ?_,e.2⟩
      have := e.1.2
      rw [List.contains_iff_mem.mpr which] at this
      simpa using this
  · intro gone ⟨pic,which⟩
    have vacant : c.vacant (c.link.key file r.symbol) = true := by
      unfold Case.vacant
      rcases which with e | e <;> rw [ascii_inj e] <;> rfl
    rw [gone,pic,vacant] at b0
    simpa using b0
  · intro thread
    rw [thread] at b2
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,bne_iff_ne] at b2
    refine ⟨b2.1.1.1,b2.1.1.2,fun e => by have := b2.1.2; rw [e] at this; simpa using this,fun which => ?_⟩
    have := b2.2
    rw [List.contains_iff_mem.mpr which] at this
    simpa using this

/-- What `ShortConditions` asks of the symbols gives what the search for a definition needs. -/
theorem usable_of (src : Sources x c common) (def_ : Defined x c common) (titled : c.titled = true) {file : Nat} (hf : file < x.size) {d : SystemLink.Contribution}
    {r : SystemLink.Reloc} (ok : Referring c file d r) : Usable x file r.symbol := by
  have hi : r.symbol < x[file]!.symbols.size := by rw [← (src.objects file hf).count]; exact ok.symbol.2
  have row : ∀ {p : Nat} (_ : p < x.size) {j : Nat} (_ : j < x[p]!.symbols.size), x[p]!.symbols[j]? = some x[p]!.symbols[j]! := fun {p} _ {j} hj => by
    rw [getElem!_pos x[p]!.symbols j hj]; exact Array.getElem?_eq_getElem hj
  obtain ⟨name,bind,kind,_,place⟩ := (src.objects file hf).symbols r.symbol _ (row hf hi) ok.symbol.1
  refine ⟨⟨hf,hi,ok.symbol.1⟩,?_,?_,?_⟩
  · intro local_
    have there := ok.local_.resolve_left (by rw [bind]; exact fun no => no local_)
    obtain ⟨n,there⟩ := there
    rcases place with ⟨l,_⟩ | ⟨l,_⟩ | ⟨_,a,b,_⟩ | ⟨_,a,b,_⟩
    · rw [l] at there; rcases there with e | e <;> cases e
    · rw [l] at there; rcases there with e | e <;> cases e
    · exact ⟨a,b⟩
    · exact ⟨a,b⟩
  · intro global none_ unknown
    rw [← bind]
    exact ok.missing (def_.absent _ _ hf hi ok.symbol.1 global none_ unknown)
  · intro p hp j hj global is
    have jne : j ≠ 0 := by
      rintro rfl
      exact global ((src.objects p hp).first _ (row hp hj)).1
    obtain ⟨_,_,k,_,place⟩ := (src.objects p hp).symbols j _ (row hp hj) jne
    have hp' := Nat.lt_of_lt_of_le hp src.small
    have hj' : j < c.link.source.files[p]!.symbols.size := by rw [(src.objects p hp).count]; exact hj
    have mine := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp titled c.link.source.files[p]! (by rw [getElem!_pos _ p hp']; exact Array.getElem_mem hp'))
      c.link.source.files[p]!.symbols[j]! (by rw [getElem!_pos c.link.source.files[p]!.symbols j hj']; exact Array.getElem_mem hj')
    have loc : c.link.source.files[p]!.symbols[j]!.location = .common := by
      rcases place with ⟨_,_,no,_⟩ | ⟨l,_⟩ | ⟨_,_,no,_⟩ | ⟨_,_,no,_⟩
      · rw [is] at no; cases no
      · exact l
      · rw [is] at no; cases no
      · rw [is] at no; cases no
    simp only [Bool.and_eq_true] at mine
    have := mine.1
    rw [loc] at this
    rw [← k]
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at this
    exact this.1

/-- The addend doesn't choose an entry, for the short description either. -/
theorem plainly_spot (src : Parts x c common) (def_ : Defined x c common) {k : Key} {t : Target} {kind : Nat} (meets : Meets x c common k (c.place k) t)
    (sort_ : c.plan.kind k = kind) (alloc : ∀ g n off, c.place k = .inside g n off → (origin_ c (g,n)).alloc = true) (plain : c.plainly k = true) (n : Int) :
    spot x t kind n = (t,n) := by
  generalize place : c.place k = p at meets alloc
  cases meets with
  | @inside g m off own =>
    obtain ⟨h1,h2,h3⟩ := inside_of src def_ own (alloc _ _ _ rfl)
    unfold Case.plainly at plain
    rw [place,sort_] at plain
    unfold spot
    dsimp only
    rw [ite_eq_right]
    rintro ⟨rfl,yes⟩
    rw [src.merges h1 h2 h3] at yes
    simp only [bne_self_eq_false,Bool.false_or,Bool.not_eq_true'] at plain
    rw [show Case.mergeable (origin_ c (g,m)) = false from plain] at yes
    cases yes
  | common own => rfl
  | number => rfl
  | edge => rfl
  | missing => rfl
  | vain => rfl

/-- What both know about a reference. -/
theorem written_of (src : Sources x c common) (def_ : Defined x c common) (titled : c.titled = true) {file : Nat} (hf : file < x.size) {d : SystemLink.Contribution}
    {r : SystemLink.Reloc} (ok : Referring c file d r) : ∃ t kind size, Refers x file r.symbol t kind ∧ Sized x file r.symbol size ∧
      (∃ width, (∀ rule, SystemLink.X86.rule r.code = some rule → rule.width = width) ∧ Refer x c common file d r width t kind size) ∧
      (Case.threadCode r.code = true → (∀ n, spot x t kind n = (t,n)) ∧ kind ≠ 10 ∧ (r.code ∈ [19,22,34,44,45,50] → r.addend = -4) ∧ (r.code = 20 → d.code = true)) := by
  have use := usable_of src def_ titled hf ok
  obtain ⟨t,kind,refers,meets,sort_⟩ := def_.refer _ _ use
  obtain ⟨size,sized,extent⟩ := def_.sized _ _ hf use.inside.2.1 use.inside.2.2
  have spots := fun plain n => plainly_spot src.toParts def_ meets sort_ ok.alloc plain n
  refine ⟨t,kind,size,refers,sized,⟨((SystemLink.X86.rule r.code).map (·.width)).getD 0,fun rule e => by rw [e]; rfl,?_⟩,?_⟩
  · refine ⟨⟨Nat.lt_of_lt_of_le hf src.small,ok.symbol.2⟩,meets,sort_,fun ten => ok.function (sort_.trans ten),?_,?_,ok.vain,?_,?_,?_,ok.small⟩
    · intro which
      have bounds := ok.extent which
      have same : (((c.link.definition (c.link.key file r.symbol)).elim 0 (·.2.size) : Nat) : Int) = extentOf c (c.link.key file r.symbol) := by
        unfold extentOf
        rw [def_.alone]
        cases c.link.definition (c.link.key file r.symbol) <;> rfl
      rw [same,← extent] at bounds
      refine ⟨extent,bounds.1,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with e | e
      · rw [e] at bounds ⊢; exact bounds.2
      · rw [e] at bounds ⊢; exact bounds.2
    · intro which why
      rw [Bool.eq_false_iff]
      intro call
      obtain ⟨ten,there⟩ := ok.called which call
      rcases why with e | e
      · exact ten (sort_.trans e)
      · exact there e
    · intro which
      exact spots (ok.plain.resolve_right fun e => which e.1)
    · intro which code
      refine spots (ok.plain.resolve_right fun e => ?_)
      rw [e.2.1 which] at code; cases code
    · exact ok.plain.imp spots fun e => e.2.2
  · intro thread
    obtain ⟨plain,ten,twenty,operand⟩ := ok.thread thread
    exact ⟨spots plain,fun e => ten (sort_.trans e),operand,twenty⟩

end Short
