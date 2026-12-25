import ShortSelect
import ShortObjectProofs
import SystemLinkWinnerProofs

/-! The Lean linker selects the files that the short rules select, in the same order. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Location Claim Entered Choosing)
open CoreLink (letters bind_ok Offer Demand Summary)
open Std

/-- An object of the short description and one of the Lean linker are the same in all that decides about the selection.
The last two conditions leave out what the short rules don't describe: symbol versions, and definitions in sections that
no linker puts in its output (SHF_EXCLUDE). -/
structure SameObject (o : Object) (f : ObjectFile) : Prop where
  count : f.symbols.size = o.symbols.size
  /-- The first row of a symbol table is empty. -/
  first : ∀ s, o.symbols[0]? = some s → s.bind = 0 ∧ s.same = none ∧ s.place = 0
  machine : f.machine = .x86
  symbols : ∀ (i : Nat) (s : Symbol), o.symbols[i]? = some s → i ≠ 0 → let y := f.symbols[i]!
    letters y.name = s.name ∧ y.binding = s.bind ∧ y.kind = s.kind ∧ s.same = none ∧
      (y.location = .undefined ∧ s.place = 0 ∧ s.common = false ∧ s.absolute = false ∨
       y.location = .common ∧ s.place ≠ 0 ∧ s.common = true ∧ s.absolute = false ∨
       y.location = .absolute ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = true ∨
       y.location = .inside s.place ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = false)
  groups : o.groups = f.comdats.map fun g => (letters g.signature,g.members)
  plain : ∀ (i : Nat), i < f.symbols.size → f.symbols[i]!.name.splitOn "@" = [f.symbols[i]!.name]
  stays : ∀ (i : Nat), i < f.symbols.size → f.symbols[i]!.binding ≠ 0 → ∀ n, f.symbols[i]!.location = .inside n → f.sections[n]!.flags &&& 0x80000000 = 0
  /-- The selection doesn't look at the rest: the values of symbols, and the sections with their relocations. -/
  values : ∀ (i : Nat) (s : Symbol), o.symbols[i]? = some s → i ≠ 0 → f.symbols[i]!.value = s.value ∧ f.symbols[i]!.size = s.size
  sections : f.sections.size = o.sections.size ∧ ∀ (n : Nat) (s : Section), o.sections[n]? = some s → SameSection o.bytes n s f.sections[n]!
  relocs : ∀ (n : Nat) (s : Section), o.sections[n]? = some s → s.loaded = true →
    o.relocs[n]! = f.sections[n]!.relocs.toList.map fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩

/-- What else has to hold for an object and its file, such as that a file of the command has its name. The choice of files keeps it. -/
class Tag where
  tag : Object → ObjectFile → Prop

structure Labelled [Tag] (o : Object) (f : ObjectFile) : Prop extends SameObject o f where
  tag : Tag.tag o f

variable [Tag]

omit [Tag] in
theorem letters_eq {s t : String} : letters s = letters t ↔ s = t := ⟨SystemLink.letters_injective,fun h => h ▸ rfl⟩

/-- How strong a definition of a file is, if `lost` are its sections in the copies of COMDAT groups that are left out. -/
def strong (lost : Nat → Bool) (s : Symbol) : Nat :=
  if s.same.isSome then 4 else if s.bind = 0 ∨ s.place = 0 then 0 else if s.common then 2
  else if !s.absolute ∧ lost s.place then 0 else if s.bind = 2 then 1 else 3

omit [Tag] in
theorem strength_strong (x : Inputs) (o : Nat) (s : Symbol) : strength x o s = strong (dropped x o) s := rfl

variable {o : Object} {f : ObjectFile}

omit [Tag] in
/-- One row: it is a definition for both or for neither, with the same strength. -/
theorem SameObject.row (h : SameObject o f) {lost : HashSet Nat} {gone : Nat → Bool} (same : ∀ n, lost.contains n = gone n) {i : Nat} {s : Symbol}
    (at_ : o.symbols[i]? = some s) (ne : i ≠ 0) : let y := f.symbols[i]!
    (strong gone s ≠ 0 ↔ y.binding ≠ 0 ∧ y.location ≠ .undefined ∧ f.loses lost y = false) ∧
      (strong gone s ≠ 0 → y.claim.rank = strong gone s) := by
  have lt : i < f.symbols.size := by have := h.count; have := (Array.getElem?_eq_some_iff.mp at_).1; omega
  obtain ⟨_,bind,_,same_,place⟩ := h.symbols i s at_ ne
  have alloc := h.stays i lt
  generalize f.symbols[i]! = y at *
  dsimp only
  unfold strong ObjectFile.loses InputSymbol.claim
  rw [same_]
  by_cases zero : s.bind = 0
  · simp [zero,bind]
  rw [← bind] at zero
  rcases place with ⟨l,p,c,a⟩ | ⟨l,p,c,a⟩ | ⟨l,p,c,a⟩ | ⟨l,p,c,a⟩
  · simp [l,p]
  · simp [l,p,c,← bind,zero,Claim.rank]
  · by_cases weak : y.binding = 2
    · simp [l,p,c,a,← bind,weak,Claim.rank]
    · simp [l,p,c,a,← bind,zero,weak,beq_eq_false_iff_ne.mpr weak,Claim.rank]
  · have al := alloc zero _ l
    simp only [l,al,same]
    by_cases g : gone s.place = true
    · simp [g,p,c,a,← bind,zero]
    · by_cases weak : y.binding = 2
      · simp [g,p,c,a,← bind,weak,Claim.rank]
      · simp [g,p,c,a,← bind,zero,weak,beq_eq_false_iff_ne.mpr weak,Claim.rank]

omit [Tag] in
/-- What a file offers under a name are its definitions of that name, with the same strength. -/
theorem SameObject.offers (h : SameObject o f) {lost : HashSet Nat} {gone : Nat → Bool} (same : ∀ n, lost.contains n = gone n) (n : String) (k : Nat) (some_ : k ≠ 0) :
    (∃ a ∈ (f.summary lost).offers, a.name = n ∧ a.claim.rank = k) ↔ ∃ s ∈ o.symbols, s.name = letters n ∧ strong gone s = k := by
  constructor
  · rintro ⟨a,mem,rfl,rfl⟩
    obtain ⟨i,hi,bound,placed,kept,name,rfl,claim⟩ := ((f.summary_exact lost).1 a).mp mem
    simp only [List.mem_range'_1] at hi
    have lt : a.symbol < o.symbols.size := by have := h.count; omega
    have at_ : o.symbols[a.symbol]? = some o.symbols[a.symbol] := Array.getElem?_eq_getElem lt
    obtain ⟨spelt,_⟩ := h.symbols a.symbol _ at_ (by omega)
    obtain ⟨iff_,rank⟩ := h.row same at_ (by omega)
    refine ⟨_,Array.getElem_mem lt,?_,?_⟩
    · rw [SystemLink.definedNames,h.plain a.symbol (by omega)] at name
      simp only [List.mem_singleton] at name
      rw [name,spelt]
    · rw [claim]
      exact (rank (iff_.mpr ⟨bound,placed,kept⟩)).symm
  · rintro ⟨s,mem,name,rfl⟩
    obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem mem
    have at_ : o.symbols[i]? = some o.symbols[i] := Array.getElem?_eq_getElem lt
    have ne : i ≠ 0 := by
      rintro rfl
      have := h.first _ at_
      simp [strong,this.1,this.2] at some_
    obtain ⟨spelt,_⟩ := h.symbols i _ at_ ne
    obtain ⟨iff_,rank⟩ := h.row same at_ ne
    obtain ⟨bound,placed,kept⟩ := iff_.mp some_
    have lt' : i < f.symbols.size := by have := h.count; omega
    refine ⟨⟨n,i,f.symbols[i]!.claim⟩,((f.summary_exact lost).1 _).mpr ⟨i,by simp only [List.mem_range'_1]; omega,bound,placed,kept,?_,rfl,rfl⟩,rfl,rank some_⟩
    rw [SystemLink.definedNames,h.plain i lt']
    simp only [List.mem_singleton]
    exact letters_eq.mp (name.symm.trans spelt.symm)

omit [Tag] in
/-- A file asks for each of its undefined names. -/
theorem SameObject.demand_each (h : SameObject o f) (lost : HashSet Nat) (P : Demand → Prop) :
    (∃ d ∈ (f.summary lost).demands, P d) ↔ ∃ (i : Nat) (s : Symbol), o.symbols[i]? = some s ∧ i ≠ 0 ∧ s.bind ≠ 0 ∧ s.place = 0 ∧
      P ⟨f.symbols[i]!.name,i,s.bind != 2,s.bind != 2⟩ := by
  have named : ∀ i, i < f.symbols.size → SystemLink.referenceName f.symbols[i]!.name = f.symbols[i]!.name := fun i lt => by
    rw [SystemLink.referenceName,SystemLink.splitVersion,h.plain i lt]
  constructor
  · rintro ⟨d,mem,p⟩
    obtain ⟨i,hi,bound,none_,rfl⟩ := ((f.summary_exact lost).2 d).mp mem
    simp only [List.mem_range'_1] at hi
    have lt : i < o.symbols.size := by have := h.count; omega
    have at_ : o.symbols[i]? = some o.symbols[i] := Array.getElem?_eq_getElem lt
    obtain ⟨_,bind,_,_,place⟩ := h.symbols i _ at_ (by omega)
    rw [named i (by omega),bind] at p
    refine ⟨i,_,at_,by omega,bind ▸ bound,?_,p⟩
    rcases place with ⟨_,p,_⟩ | ⟨l,_⟩ | ⟨l,_⟩ | ⟨l,_⟩
    · exact p
    all_goals exact absurd (l.symm.trans none_) (by simp)
  · rintro ⟨i,s,at_,ne,bound,zero,p⟩
    have lt' : i < f.symbols.size := by have := h.count; have := (Array.getElem?_eq_some_iff.mp at_).1; omega
    obtain ⟨_,bind,_,_,place⟩ := h.symbols i _ at_ ne
    refine ⟨_,((f.summary_exact lost).2 _).mpr ⟨i,by simp only [List.mem_range'_1]; omega,by rw [bind]; exact bound,?_,rfl⟩,?_⟩
    · rcases place with ⟨l,_⟩ | ⟨_,p,_⟩ | ⟨_,p,_⟩ | ⟨_,p,_⟩
      · exact l
      all_goals exact absurd zero p
    · rw [named i lt',bind]; exact p

omit [Tag] in
theorem SameObject.each (h : SameObject o f) (P : Symbol → Prop) :
    (∃ s ∈ o.symbols, s.bind ≠ 0 ∧ P s) ↔ ∃ (i : Nat) (s : Symbol), o.symbols[i]? = some s ∧ i ≠ 0 ∧ s.bind ≠ 0 ∧ P s := by
  constructor
  · rintro ⟨s,hs,b,p⟩
    obtain ⟨i,hi⟩ := Array.getElem?_of_mem hs
    exact ⟨i,s,hi,by rintro rfl; exact b (h.first s hi).1,b,p⟩
  · rintro ⟨i,s,hi,_,p⟩
    exact ⟨s,Array.mem_of_getElem? hi,p⟩

omit [Tag] in
/-- What a file asks for under a name are its references to it, some of which are weak. -/
theorem SameObject.asks (h : SameObject o f) (lost : HashSet Nat) (n : String) (Q : Bool → Prop) :
    (∃ d ∈ (f.summary lost).demands, d.name = n ∧ Q d.pulls) ↔
      ∃ s ∈ o.symbols, s.bind ≠ 0 ∧ s.name = letters n ∧ s.place = 0 ∧ Q (s.bind != 2) := by
  rw [h.demand_each,h.each fun s => s.name = letters n ∧ s.place = 0 ∧ Q (s.bind != 2)]
  refine exists_congr fun i => exists_congr fun s => and_congr_right fun at_ => and_congr_right fun ne => and_congr_right fun _ => ?_
  rw [← (h.symbols i s at_ ne).1,letters_eq]
  exact and_left_comm

/-! ## The files so far -/

/-- The files that the short rules have loaded are those that entered the Lean linker's link, in the same order. -/
structure Like (x : Inputs) (es : List Entered) : Prop where
  size : x.size = es.length
  each : ∀ i < x.size, ∃ f lost, es[i]? = some (.object f f lost) ∧ Labelled x[i]! f ∧ ∀ n, lost.contains n = dropped x i n

variable {x : Inputs} {es : List Entered}

theorem Like.offers (h : Like x es) (n : String) (k : Nat) (some_ : k ≠ 0) :
    (∃ s ∈ es.map Entered.summary, ∃ a ∈ s.offers, a.name = n ∧ a.claim.rank = k) ↔
      ∃ i < x.size, ∃ s ∈ x[i]!.symbols, s.name = letters n ∧ strength x i s = k := by
  constructor
  · rintro ⟨s,mem,found⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
    obtain ⟨f,lost,at_,same,gone⟩ := h.each i (by have := h.size; omega)
    rw [List.getElem?_eq_getElem lt] at at_
    rw [Option.some.inj at_] at found
    exact ⟨i,by have := h.size; omega,(same.offers gone n k some_).mp found⟩
  · rintro ⟨i,lt,found⟩
    obtain ⟨f,lost,at_,same,gone⟩ := h.each i lt
    exact ⟨_,List.mem_map_of_mem (List.mem_of_getElem? at_),(same.offers gone n k some_).mpr found⟩

theorem Like.asks (h : Like x es) (n : String) (Q : Bool → Prop) :
    (∃ e ∈ es, ∃ d ∈ e.summary.demands, d.name = n ∧ Q d.pulls) ↔
      ∃ o ∈ x, ∃ s ∈ o.symbols, s.bind ≠ 0 ∧ s.name = letters n ∧ s.place = 0 ∧ Q (s.bind != 2) := by
  constructor
  · rintro ⟨e,he,found⟩
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
    have lt' : i < x.size := by have := h.size; omega
    obtain ⟨f,lost,at_,same,gone⟩ := h.each i lt'
    rw [List.getElem?_eq_getElem lt] at at_
    rw [Option.some.inj at_] at found
    refine ⟨x[i]!,by rw [getElem!_pos x i lt']; exact Array.getElem_mem lt',(same.asks lost n Q).mp found⟩
  · rintro ⟨o,ho,found⟩
    obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem ho
    obtain ⟨f,lost,at_,same,gone⟩ := h.each i lt
    rw [getElem!_pos x i lt] at same
    exact ⟨_,List.mem_of_getElem? at_,(same.asks lost n Q).mpr found⟩

/-- A claim of an object has a rank between those of a library and a script. -/
theorem claim_rank (h : Like x es) {s : Summary Claim} (hs : s ∈ es.map Entered.summary) {a : Offer Claim} (ha : a ∈ s.offers) :
    a.claim.rank = 1 ∨ a.claim.rank = 2 ∨ a.claim.rank = 3 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
  obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
  obtain ⟨f,lost,at_,_,_⟩ := h.each i (by have := h.size; omega)
  rw [List.getElem?_eq_getElem lt] at at_
  rw [Option.some.inj at_] at ha
  obtain ⟨j,_,_,_,_,_,_,claim⟩ := ((f.summary_exact lost).1 a).mp ha
  rw [claim]
  unfold InputSymbol.claim
  split
  · simp [Claim.rank]
  · cases f.symbols[j]!.binding == 2 <;> simp [Claim.rank]

/-- What the command itself asks for, without a placement script. -/
structure Asked (asked : List Name) (base : Summary Claim) (needs : List Demand) : Prop where
  script : base.offers = #[]
  names : ∀ n : String, (∃ d ∈ needs, d.name = n ∧ d.pulls = true) ↔ letters n ∈ asked
  pulls : ∀ d ∈ needs, d.pulls = true

variable {asked : List Name} {base : Summary Claim} {needs : List Demand}

theorem needed_iff (h : Like x es) (q : Asked asked base needs) (n : String) :
    needed asked x (letters n) = true ↔ ∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = n ∧ d.pulls = true := by
  have asks : _ ↔ ∃ o ∈ x, ∃ s ∈ o.symbols, s.name = letters n ∧ s.bind ≠ 0 ∧ s.bind ≠ 2 ∧ s.place = 0 := (h.asks n (· = true)).trans
    (exists_congr fun o => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => by simp only [bne_iff_ne]; grind)
  have own := q.names n
  unfold needed
  simp only [Bool.or_eq_true,List.contains_iff_mem,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,and_assoc]
  constructor
  · rintro (a | a)
    · obtain ⟨d,hd,e⟩ := own.mpr a
      exact ⟨d,.inl hd,e⟩
    · obtain ⟨e,he,d,hd,eq⟩ := asks.mpr a
      exact ⟨d,.inr ⟨e,he,hd⟩,eq⟩
  · rintro ⟨d,hd | ⟨e,he,hd⟩,eq⟩
    · exact .inl (own.mp ⟨d,hd,eq⟩)
    · exact .inr (asks.mp ⟨e,he,d,hd,eq⟩)

theorem provided_iff (h : Like x es) (q : Asked asked base needs) (n : String) :
    provided x (letters n) = true ↔ ∃ s ∈ base :: es.map Entered.summary, ∃ o ∈ s.offers, o.name = n := by
  simp only [provided,List.any_eq_true,List.mem_range,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨i,lt,s,hs,name,some_⟩
    obtain ⟨t,ht,a,ha,eq,_⟩ := (h.offers n _ some_).mpr ⟨i,lt,s,hs,name,rfl⟩
    exact ⟨t,List.mem_cons_of_mem _ ht,a,ha,eq⟩
  · rintro ⟨s,hs,a,ha,eq⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [q.script] at ha; simp at ha
    · have some_ : a.claim.rank ≠ 0 := by have := claim_rank h hs ha; omega
      obtain ⟨i,lt,s,hs,name,rank⟩ := (h.offers n _ some_).mp ⟨s,hs,a,ha,eq,rfl⟩
      exact ⟨i,lt,s,hs,name,by rwa [rank]⟩

theorem missing_iff (h : Like x es) (q : Asked asked base needs) (n : String) :
    missing asked x (letters n) = true ↔ Choosing.Open base needs es n := by
  unfold missing Choosing.Open
  rw [Bool.and_eq_true,needed_iff h q,Bool.not_eq_true',← Bool.not_eq_true,provided_iff h q,and_comm]
  simp only [not_exists,not_and,ne_eq]

/-- The offers of a name, by strength. -/
theorem offered (h : Like x es) (q : Asked asked base needs) (n : String) (k : Nat) (some_ : k ≠ 0) :
    (∃ e ∈ CoreLink.offersOf (base :: es.map Entered.summary) n, e.2.claim.rank = k) ↔
      ∃ i < x.size, ∃ s ∈ x[i]!.symbols, s.name = letters n ∧ strength x i s = k := by
  rw [← h.offers n k some_]
  constructor
  · rintro ⟨⟨i,a⟩,mem,rank⟩
    obtain ⟨s,hs,ha,eq⟩ := CoreLink.mem_offersOf.mp mem
    rcases List.mem_cons.mp (List.mem_of_getElem? hs) with rfl | hs
    · rw [q.script] at ha; simp at ha
    · exact ⟨s,hs,a,ha,eq,rank⟩
  · rintro ⟨s,hs,a,ha,eq,rank⟩
    obtain ⟨i,hi⟩ := List.getElem?_of_mem (List.mem_cons_of_mem base hs)
    exact ⟨(i,a),CoreLink.mem_offersOf.mpr ⟨s,hi,ha,eq⟩,rank⟩

theorem offered_rank (h : Like x es) (q : Asked asked base needs) {n : String} {e : Nat × Offer Claim}
    (mem : e ∈ CoreLink.offersOf (base :: es.map Entered.summary) n) : e.2.claim.rank = 1 ∨ e.2.claim.rank = 2 ∨ e.2.claim.rank = 3 := by
  obtain ⟨s,hs,ha,_⟩ := CoreLink.mem_offersOf.mp (show (e.1,e.2) ∈ _ from mem)
  rcases List.mem_cons.mp (List.mem_of_getElem? hs) with rfl | hs
  · rw [q.script] at ha; simp at ha
  · exact claim_rank h hs ha

theorem tentative_iff (h : Like x es) (q : Asked asked base needs) {m : Bool} {n : String} {r : Option (CoreLink.Choice Claim)}
    (ok : CoreLink.winner (Claim.join m) n (CoreLink.offersOf (base :: es.map Entered.summary) n) = .ok r) :
    tentative x (letters n) = true ↔ ∃ s a h, Choosing.Leads m base es n (.common s a h) := by
  have has : ∀ k, k ≠ 0 → (((List.range x.size).any fun o => x[o]!.symbols.any fun s => s.name == letters n && strength x o s == k) = true ↔
      ∃ e ∈ CoreLink.offersOf (base :: es.map Entered.summary) n, e.2.claim.rank = k) := fun k some_ => by
    rw [offered h q n k some_]
    simp only [List.any_eq_true,List.mem_range,Array.any_eq_true',Bool.and_eq_true,beq_iff_eq]
  have shape : tentative x (letters n) = true ↔ (∃ e ∈ CoreLink.offersOf (base :: es.map Entered.summary) n, e.2.claim.rank = 2) ∧
      ¬∃ e ∈ CoreLink.offersOf (base :: es.map Entered.summary) n, e.2.claim.rank = 3 := by
    rw [← has 2 (by decide),← has 3 (by decide)]
    simp only [tentative,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]
  rw [shape]
  -- Only libraries change tentative storage.
  have quiet : SystemLink.Quiet (CoreLink.offersOf (base :: es.map Entered.summary) n) := fun e he => by
    have := offered_rank h q he
    cases claim : e.2.claim <;> simp [claim,Claim.rank] at this <;> rfl
  constructor
  · rintro ⟨⟨e,he,two⟩,none_⟩
    cases r with
    | none =>
      have := (CoreLink.winner_some ok)
      simp at this
      rw [this] at he; cases he
    | some c =>
      obtain ⟨before,b,after,split,_,_,rank,order⟩ := (SystemLink.wins_exact ok).first
      obtain ⟨lt,le⟩ := order (.inl quiet)
      have most : e.2.claim.rank ≤ b.2.claim.rank := by
        rw [split] at he
        rcases List.mem_append.mp he with he | he
        · exact Nat.le_of_lt (lt e he)
        · rcases List.mem_cons.mp he with rfl | he
          · exact Nat.le_refl _
          · exact le e he
      have hb : b ∈ CoreLink.offersOf (base :: es.map Entered.summary) n := by rw [split]; simp
      have two : c.claim.rank = 2 := by
        rcases offered_rank h q hb with r | r | r
        · omega
        · omega
        · exact absurd ⟨b,hb,r⟩ none_
      cases hc : c.claim with
      | common s a h => exact ⟨s,a,h,c,ok,hc⟩
      | regular w => cases w <;> simp [hc,Claim.rank] at two
      | shared | assigned => simp [hc,Claim.rank] at two
  · rintro ⟨s,a,_,c,won,claim⟩
    obtain ⟨before,b,after,split,_,_,rank,order⟩ := (SystemLink.wins_exact won).first
    obtain ⟨lt,le⟩ := order (.inl quiet)
    have hb : b ∈ CoreLink.offersOf (base :: es.map Entered.summary) n := by rw [split]; simp
    have two : b.2.claim.rank = 2 := by rw [← rank,claim]; rfl
    refine ⟨⟨b,hb,two⟩,?_⟩
    rintro ⟨e,he,three⟩
    rw [split] at he
    rcases List.mem_append.mp he with he | he
    · have := lt e he; omega
    · rcases List.mem_cons.mp he with rfl | he
      · omega
      · have := le e he; omega

/-! ## When a file is loaded -/

/-- A candidate of the Lean linker for the same file. -/
structure Fits (m : Candidate) (c : SystemLink.Candidate) : Prop where
  shape : ∃ f, c = .object f m.2 (f.summary {}) ∧ Labelled m.1 f

omit [Tag] in
/-- Before it is loaded, a file offers each of its global definitions. -/
theorem SameObject.offer_each (h : SameObject o f) (P : Offer Claim → Prop) :
    (∃ a ∈ (f.summary {}).offers, P a) ↔ ∃ (i : Nat) (s : Symbol), o.symbols[i]? = some s ∧ i ≠ 0 ∧ s.bind ≠ 0 ∧ s.place ≠ 0 ∧
      P ⟨f.symbols[i]!.name,i,f.symbols[i]!.claim⟩ := by
  have gone : ∀ n, (({} : HashSet Nat)).contains n = (fun _ => false) n := fun n => by simp
  have solid : ∀ {i : Nat} {s : Symbol}, o.symbols[i]? = some s → i ≠ 0 → (strong (fun _ => false) s ≠ 0 ↔ s.bind ≠ 0 ∧ s.place ≠ 0) := fun {i s} at_ ne => by
    obtain ⟨_,_,_,same_,_⟩ := h.symbols i s at_ ne
    unfold strong
    rw [same_]
    by_cases b : s.bind = 0 <;> by_cases p : s.place = 0 <;> simp [b,p]
    split
    · decide
    · split <;> decide
  constructor
  · rintro ⟨a,mem,p⟩
    obtain ⟨i,hi,bound,placed,kept,name,same_,claim⟩ := ((f.summary_exact {}).1 a).mp mem
    simp only [List.mem_range'_1] at hi
    have lt : i < o.symbols.size := by have := h.count; omega
    have at_ : o.symbols[i]? = some o.symbols[i] := Array.getElem?_eq_getElem lt
    have := (solid at_ (by omega)).mp ((h.row gone at_ (by omega)).1.mpr ⟨bound,placed,kept⟩)
    rw [SystemLink.definedNames,h.plain i (by omega)] at name
    simp only [List.mem_singleton] at name
    refine ⟨i,_,at_,by omega,this.1,this.2,?_⟩
    subst same_
    rw [← name,← claim]
    exact p
  · rintro ⟨i,s,at_,ne,bound,placed,p⟩
    have lt := (Array.getElem?_eq_some_iff.mp at_).1
    obtain ⟨a,b,c⟩ := (h.row gone at_ ne).1.mp ((solid at_ ne).mpr ⟨bound,placed⟩)
    refine ⟨_,((f.summary_exact {}).1 _).mpr ⟨i,by simp only [List.mem_range'_1]; have := h.count; omega,a,b,c,?_,rfl,rfl⟩,p⟩
    rw [SystemLink.definedNames,h.plain i (by have := h.count; omega)]
    simp

/-- The same names are closed. -/
def SameNames (names : List Name) (closed : List String) : Prop := ∀ n : String, letters n ∈ names ↔ n ∈ closed

/-- Both load the same files at the same moment. -/
theorem wanted_iff {c : Choosing} (h : Like x es) (q : Asked asked base needs) (past : c.History base needs es) {m : Candidate} {d : SystemLink.Candidate}
    (fits : Fits m d) {names : List Name} {closed : List String} (known : SameNames names closed) :
    wanted asked x m names = true ↔ Choosing.search.takes c (d,closed) = true := by
  obtain ⟨f,rfl,same⟩ := fits.shape
  obtain ⟨ds,table,_⟩ := past.table
  have takes : Choosing.search.takes c (.object f m.2 (f.summary {}),closed) = true ↔
      c.initializes (.object f m.2 (f.summary {})) closed = true ∨ c.wants (.object f m.2 (f.summary {})) = true := by
    have fewer : c.initializes (.object f m.2 (f.summary {})) closed = true → c.initializes (.object f m.2 (f.summary {})) = true := by
      simp only [Choosing.initializes,Array.any_eq_true',Bool.and_eq_true,List.contains_nil,Bool.not_false,and_true]
      exact fun ⟨o,ho,⟨a,_⟩,b⟩ => ⟨o,ho,a,b⟩
    simp only [CoreLink.Search.takes,Choosing.search,Bool.and_eq_true,Bool.not_not,Bool.or_eq_true]
    grind
  rw [takes,past.wants_iff,past.initializes_object]
  have open_ := (same.offer_each fun a => Choosing.Open base needs es a.name)
  have first := (same.offer_each fun a => a.claim = .regular false ∧ f.symbols[a.symbol]!.kind ≠ 2 ∧ a.name ∉ closed ∧
    ∃ n b h, Choosing.Leads c.multiple base es a.name (.common n b h))
  show _ ↔ (∃ a ∈ (f.summary {}).offers, _) ∨ (m.2 = true ∨ ∃ a ∈ (f.summary {}).offers, _)
  rw [open_,first]
  have row : ∀ {i : Nat} {s : Symbol}, m.1.symbols[i]? = some s → i ≠ 0 → s.bind ≠ 0 → s.place ≠ 0 →
      ((missing asked x s.name = true ↔ Choosing.Open base needs es f.symbols[i]!.name) ∧
        ((s.bind ≠ 2 ∧ s.common = false ∧ s.kind ≠ 2 ∧ ¬s.name ∈ names ∧ tentative x s.name = true) ↔
          f.symbols[i]!.claim = .regular false ∧ f.symbols[i]!.kind ≠ 2 ∧ f.symbols[i]!.name ∉ closed ∧
          ∃ n b h, Choosing.Leads c.multiple base es f.symbols[i]!.name (.common n b h))) := fun {i s} hi ne bound placed => by
    obtain ⟨name,bind,kind,_,place⟩ := same.symbols i s hi ne
    rw [← name,missing_iff h q,tentative_iff h q (table.chosen _),kind,known]
    refine ⟨Iff.rfl,?_⟩
    have claim : f.symbols[i]!.claim = .regular false ↔ s.bind ≠ 2 ∧ s.common = false := by
      unfold InputSymbol.claim
      rw [bind]
      rcases place with ⟨_,p,_⟩ | ⟨l,_,c,_⟩ | ⟨l,_,c,_⟩ | ⟨l,_,c,_⟩
      · exact absurd p placed
      all_goals simp [l,c]
    rw [claim,and_assoc]
  have list : wanted asked x m names = true ↔ m.2 = true ∨ ∃ s ∈ m.1.symbols, s.bind ≠ 0 ∧ s.place ≠ 0 ∧
      (missing asked x s.name = true ∨ s.bind ≠ 2 ∧ s.common = false ∧ s.kind ≠ 2 ∧ ¬s.name ∈ names ∧ tentative x s.name = true) := by
    simp only [wanted,Bool.or_eq_true,Array.any_eq_true',Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,and_assoc,ne_eq]
  rw [list,same.each fun s => s.place ≠ 0 ∧ _]
  constructor
  · rintro (a | ⟨i,s,hi,ne,b,p,w | w⟩)
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨i,s,hi,ne,b,p,(row hi ne b p).1.mp w⟩)
    · exact .inl ⟨i,s,hi,ne,b,p,(row hi ne b p).2.mp w⟩
  · rintro (⟨i,s,hi,ne,b,p,w⟩ | a | ⟨i,s,hi,ne,b,p,w⟩)
    · exact .inr ⟨i,s,hi,ne,b,p,.inr ((row hi ne b p).2.mpr w)⟩
    · exact .inl a
    · exact .inr ⟨i,s,hi,ne,b,p,.inl ((row hi ne b p).1.mpr w)⟩

/-- Both close the same names of a file. -/
theorem closed_same {c : Choosing} (h : Like x es) (q : Asked asked base needs) (past : c.History base needs es) {m : Candidate} {d : SystemLink.Candidate}
    (fits : Fits m d) : SameNames (closedNames x m.1) (Choosing.search.closed c d) := by
  obtain ⟨f,rfl,same⟩ := fits.shape
  obtain ⟨ds,table,_⟩ := past.table
  intro n
  have solid : ((c.table.find? n).bind (·.chosen)).any (fun d => !(d.claim matches .common ..)) = true ↔
      provided x (letters n) = true ∧ ¬tentative x (letters n) = true := by
    rw [provided_iff h q,← past.chosen_iff,tentative_iff h q (table.chosen _),← past.common_iff]
    cases (c.table.find? n).bind (·.chosen) with
    | none => simp
    | some d => cases e : d.claim <;> simp [e]
  have right : n ∈ Choosing.search.closed c (.object f m.2 (f.summary {})) ↔ ∃ o ∈ (f.summary {}).offers, o.name = n ∧
      provided x (letters n) = true ∧ ¬tentative x (letters n) = true := by
    rw [← solid]
    simp only [Choosing.search,Choosing.closed,List.mem_map,List.mem_filter,Array.mem_toList_iff]
    constructor
    · rintro ⟨o,⟨ho,some_⟩,rfl⟩; exact ⟨o,ho,rfl,some_⟩
    · rintro ⟨o,ho,rfl,some_⟩; exact ⟨o,⟨ho,some_⟩,rfl⟩
  have left : letters n ∈ closedNames x m.1 ↔ ∃ s ∈ m.1.symbols, s.bind ≠ 0 ∧ s.place ≠ 0 ∧ s.name = letters n ∧
      provided x (letters n) = true ∧ ¬tentative x (letters n) = true := by
    simp only [closedNames,List.mem_map,List.mem_filter,Array.mem_toList_iff,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',← Bool.not_eq_true,and_assoc]
    constructor
    · rintro ⟨s,hs,b,p,u,v,e⟩; exact ⟨s,hs,b,p,e,e ▸ u,e ▸ v⟩
    · rintro ⟨s,hs,b,p,e,u,v⟩; exact ⟨s,hs,b,p,e ▸ u,e ▸ v,e⟩
  rw [left,right,same.offer_each,same.each fun s => s.place ≠ 0 ∧ _]
  refine exists_congr fun i => exists_congr fun s => and_congr_right fun at_ => and_congr_right fun ne => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← (same.symbols i s at_ ne).1,letters_eq]

/-- For both, the file asks for something new or not. -/
theorem asks_same {c : Choosing} (h : Like x es) (q : Asked asked base needs) (past : c.History base needs es) {m : Candidate} {d : SystemLink.Candidate}
    (fits : Fits m d) : asksNew asked x m.1 = Choosing.search.grows c d := by
  obtain ⟨f,rfl,same⟩ := fits.shape
  obtain ⟨ds,table,each⟩ := past.table
  -- The table has a name that a file defines, needs or mentions with a weak reference.
  let weakly : String → Prop := fun n => ∃ o ∈ x, ∃ s ∈ o.symbols, s.name = letters n ∧ s.bind = 2 ∧ s.place = 0
  have pulls : ∀ n, (c.table.find? n).any (·.pulls) = true ↔ needed asked x (letters n) = true := fun n => by
    rw [table.pulls,needed_iff h q]; simp only [each]
  have some_ : ∀ n, ((c.table.find? n).bind (·.chosen)).isSome = true ↔ provided x (letters n) = true := fun n => by
    rw [provided_iff h q,past.chosen_iff]
  have there : ∀ n, (c.table.find? n).isSome = true ↔ provided x (letters n) = true ∨ needed asked x (letters n) = true ∨ weakly n := fun n => by
    rw [table.there,some_,needed_iff h q]
    refine or_congr_right ?_
    have weak : (∃ e ∈ es, ∃ d ∈ e.summary.demands, d.name = n ∧ d.pulls = false) ↔ weakly n := (h.asks n (· = false)).trans
      (exists_congr fun o => and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ => by simp only [bne_eq_false_iff_eq]; grind)
    rw [← weak]
    constructor
    · rintro ⟨d,hd,name⟩
      have hd := (each d).mp hd
      cases p : d.pulls with
      | true => exact .inl ⟨d,hd,name,p⟩
      | false =>
        rcases hd with hd | ⟨e,he,hd⟩
        · rw [q.pulls d hd] at p; cases p
        · exact .inr ⟨e,he,d,hd,name,p⟩
    · rintro (⟨d,hd,name,_⟩ | ⟨e,he,d,hd,name,_⟩)
      · exact ⟨d,(each d).mpr hd,name⟩
      · exact ⟨d,(each d).mpr (.inr ⟨e,he,hd⟩),name⟩
  have bare : ∀ n, (c.table.find? n).all (fun g => g.chosen.isNone && !g.pulls) = true ↔ ¬provided x (letters n) = true ∧ ¬needed asked x (letters n) = true := fun n => by
    rw [← some_,← pulls]
    cases c.table.find? n <;> simp
  have none_ : ∀ n, (c.table.find? n).isNone = true ↔ ¬(provided x (letters n) = true ∨ needed asked x (letters n) = true ∨ weakly n) := fun n => by
    rw [← there]; cases c.table.find? n <;> simp
  have right : Choosing.search.grows c (.object f m.2 (f.summary {})) = true ↔
      (∃ d ∈ (f.summary {}).demands, d.pulls = true ∧ ¬provided x (letters d.name) = true ∧ ¬needed asked x (letters d.name) = true) ∨
      ∃ o ∈ (f.summary {}).offers, (∃ n a h, o.claim = .common n a h) ∧
        ¬(provided x (letters o.name) = true ∨ needed asked x (letters o.name) = true ∨ weakly o.name) := by
    have common : ∀ a : Claim, (a matches .common ..) = true ↔ ∃ n b h, a = .common n b h := fun a => by cases a <;> simp
    simp only [Choosing.search,Choosing.grows,Bool.or_eq_true,Array.any_eq_true',Bool.and_eq_true,bare,none_]
    exact or_congr_right (exists_congr fun o => and_congr_right fun _ => and_congr_left fun _ => common o.claim)
  have left : asksNew asked x m.1 = true ↔ ∃ s ∈ m.1.symbols, s.bind ≠ 0 ∧ ¬needed asked x s.name = true ∧ ¬provided x s.name = true ∧
      (s.place = 0 ∧ s.bind ≠ 2 ∨ s.common = true ∧ ¬∃ o ∈ x, ∃ t ∈ o.symbols, t.name = s.name ∧ t.bind = 2 ∧ t.place = 0) := by
    simp only [asksNew,Array.any_eq_true',Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,bne_iff_ne,beq_iff_eq,and_assoc]
  rw [Bool.eq_iff_iff,left,right,same.offer_each,same.demand_each,same.each]
  have claim : ∀ {i : Nat} {s : Symbol}, m.1.symbols[i]? = some s → i ≠ 0 → s.place ≠ 0 →
      ((∃ n a h, f.symbols[i]!.claim = .common n a h) ↔ s.common = true) := fun {i s} at_ ne placed => by
    unfold InputSymbol.claim
    rcases (same.symbols i s at_ ne).2.2.2.2 with ⟨_,p,_⟩ | ⟨l,_,c,_⟩ | ⟨l,_,c,_⟩ | ⟨l,_,c,_⟩
    · exact absurd p placed
    all_goals simp [l,c]
  have storage : ∀ {i : Nat} {s : Symbol}, m.1.symbols[i]? = some s → i ≠ 0 → s.common = true → s.place ≠ 0 := fun {i s} at_ ne some_ => by
    rcases (same.symbols i s at_ ne).2.2.2.2 with ⟨_,_,c,_⟩ | ⟨_,p,_⟩ | ⟨_,p,_⟩ | ⟨_,p,_⟩
    · rw [c] at some_; cases some_
    all_goals exact p
  simp only [bne_iff_ne]
  constructor
  · rintro ⟨i,s,at_,ne,b,u,v,⟨p,w⟩ | ⟨some_,w⟩⟩
    all_goals rw [← (same.symbols i s at_ ne).1] at u v
    · exact .inl ⟨i,s,at_,ne,b,p,w,v,u⟩
    · rw [← (same.symbols i s at_ ne).1] at w
      have p := storage at_ ne some_
      exact .inr ⟨i,s,at_,ne,b,p,(claim at_ ne p).mpr some_,fun e => e.elim v fun e => e.elim u w⟩
  · rintro (⟨i,s,at_,ne,b,p,w,v,u⟩ | ⟨i,s,at_,ne,b,p,some_,w⟩)
    all_goals refine ⟨i,s,at_,ne,b,?_⟩; rw [← (same.symbols i s at_ ne).1]
    · exact ⟨u,v,.inl ⟨p,w⟩⟩
    · exact ⟨fun e => w (.inr (.inl e)),fun e => w (.inl e),.inr ⟨(claim at_ ne p).mp some_,fun e => w (.inr (.inr e))⟩⟩

/-! ## Loading a file -/

omit [Tag] in
theorem tidy_x86 {f : ObjectFile} (m : f.machine = .x86) : SystemLink.Tidy.run f = .ok f := by
  unfold SystemLink.Tidy.run
  simp only [m]
  rfl

theorem Like.push (h : Like x es) {o : Object} {f : ObjectFile} {lost : HashSet Nat} (same : Labelled o f)
    (gone : ∀ n, n ∈ lost ↔ Choosing.Lost (fun s => ∃ e ∈ es, s ∈ e.signatures) f.comdats n) :
    Like (x.push o) (es ++ [.object f f lost]) := by
  have before : ∀ i < x.size, (x.push o)[i]! = x[i]! := fun i lt => by
    rw [getElem!_pos _ i (by simp; omega),getElem!_pos x i lt,Array.getElem_push_lt lt]
  have last : (x.push o)[x.size]! = o := by
    rw [getElem!_pos _ _ (by simp)]; simp
  refine ⟨by simp [h.size],fun i lt => ?_⟩
  simp only [Array.size_push] at lt
  by_cases old : i < x.size
  · obtain ⟨g,l,at_,like,rest⟩ := h.each i old
    refine ⟨g,l,?_,by rw [before i old]; exact like,fun n => ?_⟩
    · rw [List.getElem?_append_left (by have := h.size; omega)]; exact at_
    · rw [rest n]
      unfold dropped
      rw [before i old]
      have : ∀ g : List Nat × List Nat, ((List.range i).any fun p => x[p]!.groups.any (·.1 == g.1)) =
          (List.range i).any fun p => (x.push o)[p]!.groups.any (·.1 == g.1) := fun g => by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true,List.mem_range]
        exact exists_congr fun p => and_congr_right fun hp => by rw [before p (by omega)]
      simp only [this]
  · have eq : i = x.size := by omega
    subst eq
    refine ⟨f,lost,?_,by rw [last]; exact same,fun n => ?_⟩
    · rw [h.size]; simp
    · rw [Bool.eq_iff_iff,HashSet.contains_iff_mem,gone]
      have seen : ∀ sig : String, (∃ e ∈ es, sig ∈ e.signatures) ↔
          ((List.range x.size).any fun p => (x.push o)[p]!.groups.any (·.1 == letters sig)) = true := fun sig => by
        simp only [List.any_eq_true,List.mem_range]
        constructor
        · rintro ⟨e,he,hs⟩
          obtain ⟨p,hp,rfl⟩ := List.getElem_of_mem he
          have hp' : p < x.size := by have := h.size; omega
          obtain ⟨g,l,at_,like,_⟩ := h.each p hp'
          rw [List.getElem?_eq_getElem hp] at at_
          rw [Option.some.inj at_] at hs
          refine ⟨p,hp',?_⟩
          rw [before p hp',like.groups]
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
          exact ⟨(letters c.signature,c.members),List.mem_map_of_mem (f := fun g : SystemLink.Comdat => (letters g.signature,g.members)) hc,beq_iff_eq.mpr rfl⟩
        · rintro ⟨p,hp,g,hg,name⟩
          obtain ⟨k,l,at_,like,_⟩ := h.each p hp
          rw [before p hp,like.groups] at hg
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
          exact ⟨_,List.mem_of_getElem? at_,List.mem_map.mpr ⟨c,hc,letters_eq.mp (eq_of_beq name)⟩⟩
      unfold dropped
      rw [last,same.groups]
      simp only [Choosing.Lost,seen,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true]
      constructor
      · rintro ⟨pre,g,post,eq,mem,old⟩
        refine ⟨((letters g.signature,g.members),pre.length),?_,by simpa using mem,?_⟩
        · rw [List.mem_zipIdx_iff_getElem?,eq]; simp
        · rcases old with old | old
          · exact .inr old
          · refine .inl ?_
            obtain ⟨c,hc,name⟩ := List.mem_map.mp old
            refine ⟨(letters c.signature,c.members),?_,by simp [name]⟩
            rw [eq,List.map_append,List.take_append_of_le_length (Nat.le_of_eq (List.length_map _).symm),List.take_of_length_le (Nat.le_of_eq (List.length_map _))]
            exact List.mem_map_of_mem (f := fun g : SystemLink.Comdat => (letters g.signature,g.members)) hc
      · rintro ⟨⟨g,k⟩,hg,mem,old⟩
        rw [List.mem_zipIdx_iff_getElem?] at hg
        simp only [List.getElem?_map,Option.map_eq_some_iff] at hg
        obtain ⟨c,hc,rfl⟩ := hg
        obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp hc
        refine ⟨f.comdats.take k,f.comdats[k],f.comdats.drop (k+1),by simp,by simpa using mem,?_⟩
        rcases old with ⟨d,hd,name⟩ | old
        · refine .inr ?_
          rw [← List.map_take] at hd
          obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
          exact List.mem_map.mpr ⟨c,hc,letters_eq.mp (eq_of_beq name)⟩
        · exact .inl old

theorem Like.objects (like : Like x es) : (es.filterMap Entered.object?).length = es.length := by
  have only : ∀ e ∈ es, (Entered.object? e).isSome = true := fun e he => by
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
    obtain ⟨f,l,at_,_⟩ := like.each i (by have := like.size; omega)
    rw [List.getElem?_eq_getElem lt] at at_
    rw [Option.some.inj at_]; rfl
  clear like
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (only e List.mem_cons_self)
    rw [List.filterMap_cons_some hv,List.length_cons,List.length_cons,ih fun e he => only e (List.mem_cons_of_mem _ he)]

/-- Without libraries, the files have the numbers in which they came. -/
def Numbered (c : Choosing) : Prop := ∀ i f, c.order[i+1]? = some (.object f) → f = i

omit [Tag] in
theorem load_numbered {c c' : Choosing} {base : Summary Claim} {needs : List Demand} {es : List Entered} (past : c.History base needs es) (size : c.files.size = es.length)
    (h : Numbered c) {f : ObjectFile} {always : Bool} {s : Summary Claim} (ok : c.load (.object f always s) = .ok c') : Numbered c' := by
  unfold Choosing.load at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  intro i g at_
  simp only [Choosing.split,Choosing.release] at at_
  rw [Array.getElem?_push] at at_
  split at at_
  · rename_i e
    cases at_
    have := past.length
    omega
  · exact h i g at_

/-- Where both are after the same steps. -/
def Stands (base : Summary Claim) (needs : List Demand) (x : Inputs) (c : Choosing) : Prop := ∃ es, Like x es ∧ c.History base needs es ∧ Numbered c

theorem load_stands {c c' : Choosing} (h : Stands base needs x c) {m : Candidate} {d : SystemLink.Candidate} (fits : Fits m d)
    (ok : c.load d = .ok c') : Stands base needs (x.push m.1) c' := by
  obtain ⟨es,like,past,numbered⟩ := h
  have count : c.files.size = es.length := by
    have := congrArg List.length past.files
    rw [Array.length_toList,List.length_map] at this
    rw [this]
    exact like.objects
  obtain ⟨f,rfl,same⟩ := fits.shape
  obtain ⟨e,enters,next,_⟩ := Choosing.load_history (supplied := {}) past (show (SystemLink.Candidate.object f m.2 (f.summary {})).Honest {} from rfl) ok
  cases e with
  | shared => cases enters
  | object g tidy lost =>
    cases (show f = g from enters)
    obtain ⟨ran,gone⟩ := next.groups es f tidy lost [] rfl
    cases (tidy_x86 same.machine).symm.trans ran
    exact ⟨_,like.push same gone,next,load_numbered past count numbered ok⟩

/-! ## The search -/

/-- What is left to search is the same too. -/
abbrev Pools := Choosing.Pairs Fits

abbrev Groups := Choosing.Pairs Pools

/-- The files that both look at, with the same closed names. -/
abbrev Looking := Choosing.Pairs fun (m : Candidate × List Name) (l : CoreLink.Search.Look SystemLink.Candidate) => Fits m.1 l.1 ∧ SameNames m.2 l.2

omit [Tag] in
theorem Pairs.length {r : α → β → Prop} {as : List α} {bs : List β} (h : Choosing.Pairs r as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- At the start of a search, no name is closed. -/
theorem Pools.fresh {ms : Pool} {ds : List SystemLink.Candidate} (h : Pools ms ds) : Looking (ms.map (·,[])) (ds.map (·,[])) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨a,fun n => by simp⟩ ih

theorem Looking.pools {ls : Looks} {ds : List (CoreLink.Search.Look SystemLink.Candidate)} (h : Looking ls ds) : Pools (ls.map (·.1)) (ds.map (·.1)) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.1 ih

theorem pass_stands (q : Asked asked base needs) {ds rest : List (CoreLink.Search.Look SystemLink.Candidate)} {c c' : Choosing} {more : Bool}
    (run : CoreLink.Search.Pass Choosing.search c ds c' rest more) : ∀ {ls : Looks} {x : Inputs}, Stands base needs x c → Looking ls ds →
      let r := pass asked x ls; Stands base needs r.1 c' ∧ Looking r.2.1 rest ∧ r.2.2 = more := by
  induction run with
  | done => intro ls x h pools; cases pools; exact ⟨h,.nil,rfl⟩
  | take wants loaded _ ih =>
    intro ls x h pools
    cases pools with
    | cons fits others =>
      obtain ⟨es,like,past,numbered⟩ := h
      unfold pass
      rw [ite_eq_left ((wanted_iff like q past fits.1 fits.2).mpr wants)]
      obtain ⟨a,b,e⟩ := ih (load_stands ⟨es,like,past,numbered⟩ fits.1 loaded) others
      exact ⟨a,b,by dsimp only; rw [e,asks_same like q past fits.1]⟩
  | skip wants _ ih =>
    intro ls x h pools
    cases pools with
    | cons fits others =>
      obtain ⟨es,like,past,numbered⟩ := h
      unfold pass
      rw [ite_eq_right (fun e => by have := (wanted_iff like q past fits.1 fits.2).mp e; exact absurd (this.symm.trans wants) (by simp))]
      obtain ⟨a,b,e⟩ := ih ⟨es,like,past,numbered⟩ others
      exact ⟨a,.cons ⟨fits.1,fun n => by simp only [List.mem_append,fits.2 n,closed_same like q past fits.1 n]⟩ b,e⟩

theorem exhaust_stands (q : Asked asked base needs) {c c' : Choosing} {ds : List (CoreLink.Search.Look SystemLink.Candidate)} {rest : List SystemLink.Candidate}
    {more : Bool} (run : CoreLink.Search.Exhausts Choosing.search c ds c' rest more) : ∀ {n : Nat} {ls : Looks} {x : Inputs}, ds.length < n →
      Stands base needs x c → Looking ls ds → let r := exhaust asked n x ls; Stands base needs r.1 c' ∧ Pools r.2.1 rest ∧ r.2.2 = more := by
  induction run with
  | @stop _ _ _ _ more run last =>
    intro n ls x le h pools
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,b,e⟩ := pass_stands q run h pools
    have quiet : more = false := by
      cases more with
      | false => rfl
      | true => have := last rfl; have := run.fewer.2 rfl; omega
    subst quiet
    unfold exhaust
    dsimp only
    rw [ite_eq_right (by simp [e])]
    exact ⟨a,b.pools,rfl⟩
  | again run less _ ih =>
    intro n ls x le h pools
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,b,e⟩ := pass_stands q run h pools
    unfold exhaust
    dsimp only
    rw [ite_eq_left e]
    obtain ⟨u,v,_⟩ := ih (n := n) (by omega) a b
    exact ⟨u,v,rfl⟩

theorem turn_stands (q : Asked asked base needs) {c c' : Choosing} {ds rest : List (List SystemLink.Candidate)} {more : Bool}
    (run : CoreLink.Search.Rounds Choosing.search c ds c' rest more) : ∀ {g : Group} {x : Inputs}, Stands base needs x c → Groups g ds →
      let r := turn asked x g; Stands base needs r.1 c' ∧ Groups r.2.1 rest ∧ r.2.2 = more := by
  induction run with
  | done => intro g x h pools; cases pools; exact ⟨h,.nil,rfl⟩
  | next first _ ih =>
    intro g x h pools
    cases pools with
    | cons one others =>
      obtain ⟨a,b,e⟩ := exhaust_stands q first (by rw [List.length_map,← Pairs.length one]; exact Nat.lt_succ_self _) h (Pools.fresh one)
      obtain ⟨u,v,e'⟩ := ih a others
      exact ⟨u,.cons b v,by simp only [turn,e,e']⟩

theorem Groups.left {g : Group} {ds : List (List SystemLink.Candidate)} (h : Groups g ds) : (g.map List.length).sum = CoreLink.Search.count ds := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    have := Pairs.length a
    simp only [CoreLink.Search.count,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem settle_stands (q : Asked asked base needs) {c c' : Choosing} {ds rest : List (List SystemLink.Candidate)}
    (run : CoreLink.Search.Settles Choosing.search c ds c' rest) : ∀ {n : Nat} {g : Group} {x : Inputs}, CoreLink.Search.count ds < n →
      Stands base needs x c → Groups g ds → Stands base needs (turns asked n x g) c' := by
  induction run with
  | @stop _ _ _ _ more run last =>
    intro n g x le h pools
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,_,e⟩ := turn_stands q run h pools
    unfold turns
    dsimp only
    rw [ite_eq_right]
    · exact a
    · rw [e,Bool.and_eq_true,decide_eq_true_eq,Pairs.length pools]
      rintro ⟨rfl,many⟩
      have := last rfl many; have := run.fewer.2 rfl; omega
  | again run many less _ ih =>
    intro n g x le h pools
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,b,e⟩ := turn_stands q run h pools
    unfold turns
    dsimp only
    rw [ite_eq_left (by rw [e,Pairs.length pools]; simpa using many)]
    exact ih (by omega) a b

/-- The groups of a command, for both. -/
abbrev Commands := Choosing.Pairs Groups

/-- **The selection.** If the Lean linker's search succeeds, the short rules load the same files in the same order. -/
theorem select_stands (q : Asked asked base needs) {gs : List Group} {ds : List (List (List SystemLink.Candidate))}
    (all : Commands gs ds) : ∀ {x : Inputs} {c c' : Choosing}, Stands base needs x c → Choosing.search.run c ds = .ok c' →
      Stands base needs (select x asked gs) c' := by
  induction all with
  | nil => intro x c c' h run; cases run; exact h
  | cons one _ ih =>
    intro x c c' h run
    unfold CoreLink.Search.run at run
    rw [List.foldlM_cons] at run
    obtain ⟨u,first,run⟩ := bind_ok.mp run
    obtain ⟨⟨v,rest⟩,settled,eq⟩ := bind_ok.mp first
    cases eq
    exact ih (settle_stands q (CoreLink.Search.settles_iff.mp settled) (by rw [Groups.left one]; exact Nat.lt_succ_self _) h one) run

mutual
/-- An input of the Lean linker and the group that stands for it. -/
inductive SameInput : Group → SystemLink.Input → Prop
  | object {o : Object} {f : ObjectFile} : Labelled o f → SameInput [[(o,true)]] (.object f)
  | archive {p : Pool} {ms : Array ObjectFile} {whole : Bool} :
      Choosing.Pairs (fun (m : Candidate) f => m.2 = whole ∧ Labelled m.1 f) p ms.toList → SameInput [p] (.archive ms whole)
  /-- An empty pool tells a group from an archive alone. -/
  | group {g : Group} {items : List SystemLink.Input} : Items g items → SameInput (g ++ [[]]) (.group items)
/-- The pools of a group's items, one after the other. -/
inductive Items : Group → List SystemLink.Input → Prop
  | nil : Items [] []
  | cons {g h : Group} {i : SystemLink.Input} {items : List SystemLink.Input} : SameInput g i → Items h items → Items (g++h) (i::items)
end

omit [Tag] in
theorem pairs_append {r : α → β → Prop} {as cs : List α} {bs ds : List β} (h : Choosing.Pairs r as bs) (k : Choosing.Pairs r cs ds) :
    Choosing.Pairs r (as++cs) (bs++ds) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

/-- The Lean linker looks at the same files in the same pools. -/
theorem SameInput.pools {supplied : SystemLink.Outlook} {g : Group} {i : SystemLink.Input} (h : SameInput g i) : Groups g (i.pools supplied) := by
  induction h using SameInput.rec (motive_2 := fun g items _ => Groups g (SystemLink.Input.pools.go supplied items)) with
  | object same => simp only [SystemLink.Input.pools]; exact .cons (.cons ⟨_,rfl,same⟩ .nil) .nil
  | @archive p ms whole all =>
    simp only [SystemLink.Input.pools]
    refine .cons ?_ .nil
    generalize ms.toList = fs at all
    induction all with
    | nil => exact .nil
    | cons a _ ih => obtain ⟨rfl,same⟩ := a; exact .cons ⟨_,rfl,same⟩ ih
  | group _ ih => simp only [SystemLink.Input.pools]; exact pairs_append ih (.cons .nil .nil)
  | nil => simp only [SystemLink.Input.pools.go]; exact .nil
  | cons _ _ a c => simp only [SystemLink.Input.pools.go]; exact pairs_append a c

/-- **The files of a command.** For inputs that say the same, without a placement script, a successful search of the Lean linker in
GNU ld's order gives the files of `select`, in the same order. -/
theorem reference_selects {r : SystemLink.Request} (plain : r.assigned = []) {asked : List Name} (names : ∀ n : String, letters n ∈ asked ↔ n ∈ r.wanted)
    {gs : List Group} {inputs : List SystemLink.Input} (same : Choosing.Pairs SameInput gs inputs)
    {out : SystemLink.Resolved × Option SystemLink.Scripted.Source} (ok : SystemLink.Resolved.run r inputs = .ok out) :
    let x := select #[] asked gs
    ∃ c es, c.History r.base r.needs es ∧ Numbered c ∧ out = r.finish (r.collect c) ∧ Like x es ∧
      c.files.size = x.size ∧ (∀ i < x.size, Labelled x[i]! c.files[i]!) ∧ c.multiple = r.multiple := by
  simp only [SystemLink.Resolved.run,SystemLink.Request.choose,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,⟨b,start,t,needed,c,ran,rfl⟩,rfl⟩ := ok
  obtain ⟨past,_,_⟩ := SystemLink.Request.begin_history start
  have past : Choosing.History r.base r.needs _ [] := past.need needed
  have q : Asked asked r.base r.needs := ⟨by simp [SystemLink.Request.base,plain],fun n => by
    rw [names]
    simp only [SystemLink.Request.needs,List.mem_map]
    constructor
    · rintro ⟨_,⟨m,hm,rfl⟩,rfl,_⟩; exact hm
    · intro hm; exact ⟨_,⟨n,hm,rfl⟩,rfl,rfl⟩,fun d hd => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd; rfl⟩
  have all : Commands gs (inputs.map (SystemLink.Input.pools r.supplied)) := by
    clear ran
    induction same with
    | nil => exact .nil
    | cons a _ ih => exact .cons a.pools ih
  have first : ∀ {c : Choosing}, c.History r.base r.needs [] → Numbered c := by
    intro c past i f at_
    have one := past.length
    have two := (Array.getElem?_eq_some_iff.mp at_).1
    simp only [List.length_nil] at one
    omega
  obtain ⟨es,like,done,numbered⟩ := select_stands (x := #[]) q all ⟨[],⟨rfl,fun i lt => absurd lt (Nat.not_lt_zero i)⟩,past,first past⟩ ran
  have files : c.files.size = (select #[] asked gs).size ∧ ∀ i < (select #[] asked gs).size, Labelled (select #[] asked gs)[i]! c.files[i]! := by
    have all : ∀ {es : List Entered} {x : Inputs}, Like x es → (es.filterMap Entered.object?).length = x.size ∧
        ∀ i < x.size, ∃ f, ((es.filterMap Entered.object?).map (·.2.1))[i]? = some f ∧ Labelled x[i]! f := fun {es x} h => by
      have only : ∀ e ∈ es, (Entered.object? e).isSome = true := fun e he => by
        obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem he
        obtain ⟨f,l,at_,_⟩ := h.each i (by have := h.size; omega)
        rw [List.getElem?_eq_getElem lt] at at_
        rw [Option.some.inj at_]; rfl
      have whole : (es.filterMap Entered.object?).map some = es.map Entered.object? := by
        clear h
        induction es with
        | nil => rfl
        | cons e es ih =>
          have := only e List.mem_cons_self
          obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp this
          rw [List.filterMap_cons_some hv,List.map_cons,List.map_cons,hv,ih fun e he => only e (List.mem_cons_of_mem _ he)]
      refine ⟨by have := congrArg List.length whole; simpa [h.size] using this,fun i lt => ?_⟩
      obtain ⟨f,l,at_,same,_⟩ := h.each i lt
      refine ⟨f,?_,same⟩
      have here := congrArg (·[i]?) whole
      simp only [List.getElem?_map,at_,Option.map_some] at here
      obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp here
      rw [List.getElem?_map,hv]
      cases Option.some.inj (show some v = some (f,f,l) from eq)
      rfl
    obtain ⟨len,each⟩ := all like
    rw [← List.length_map (f := (·.2.1)),← done.files] at len
    refine ⟨by simpa using len,fun i lt => ?_⟩
    obtain ⟨f,at_,same⟩ := each i lt
    rw [← done.files,Array.getElem?_toList] at at_
    have here : c.files[i]! = f := by rw [getElem!_def,at_]
    rw [here]
    exact same
  have numbered' : Numbered c.arrange := by
    intro i f at_
    unfold Choosing.arrange at at_
    split at at_
    · exact numbered i f at_
    · simp only [Array.getElem?_map,Option.map_eq_some_iff] at at_
      obtain ⟨y,at_,e⟩ := at_
      split at e
      · cases e
      · subst e; exact numbered i f at_
  exact ⟨c.arrange,es,Choosing.arrange_history done,numbered',rfl,like,by rw [c.arrange_same.2.1]; exact files.1,by rw [c.arrange_same.2.1]; exact files.2,by
    obtain ⟨_,chosen,_⟩ := SystemLink.Request.choose_chooses (q := r) (inputs := inputs) (c := c.arrange) (by
      simp only [SystemLink.Request.choose,bind_ok,pure,Except.pure]
      exact ⟨_,start,_,needed,_,ran,rfl⟩)
    exact chosen.settings.1⟩

end Short
