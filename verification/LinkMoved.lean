import LinkFollowed

/-! The reference edits most objects before it links them. The editor writes the tables of
relocations behind all other sections and the markers for debug information between the local
and the global symbols. So sections and symbols get new numbers. `Moved` says which, and what
stays the same. Every edit runs `moved`, which checks this. -/

namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects

/-- The section has the name .eh_frame. -/
def unwinds (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  (f.sections[sectionNames b]?).any fun t =>
    match nameAt b t (number b (number b 40 8 + 64*s.index) 4) with
    | .ok n => LinkObjects.isUnwind n
    | .error _ => false

/-- Section `s` of the old file still has these contents in the new one, as `t`. -/
def keeps (b new : ByteArray) (f g : FileInfo) (s t : Section) : Bool :=
  lasting t && t.kind == s.kind && t.flags == s.flags && t.stride == s.stride && unwinds new g t == unwinds b f s &&
    -- A group lists section numbers, and repeated CIEs are merged.
    (s.kind == 17 || unwinds b f s || (t.size == s.size &&
      (s.kind == 8 || new.extract t.start (t.start+t.size) == b.extract s.start (s.start+s.size) ||
        -- TLS accesses in code get shorter forms.
        (s.flags &&& 4 != 0 && f.sections.toList.any fun r => r.relocations && r.info == s.index))))

/-- The alignment in the header of a section. -/
def alignment (b : ByteArray) (s : Section) : Nat := number b (number b 40 8 + 64*s.index + 48) 8

/-- A symbol with this section number is defined in a section with contents, or its number is reserved. -/
def Lasts (f : FileInfo) (n : Nat) : Prop := 2^32 ≤ n ∨ ∃ c, f.sections[n]? = some c ∧ c.index = n ∧ lasting c = true

/-- The name `foo` of `--wrap=foo`, also with `__wrap_` or `__real_` in front. No other name is touched. -/
def touches (names : List ByteArray) (n : List Nat) : Bool :=
  let ascii := fun s : String => s.toUTF8.toList.map UInt8.toNat
  names.any fun x => [[],ascii "__wrap_",ascii "__real_"].any fun p => n == p ++ x.toList.map UInt8.toNat

/-- A name without its symbol version, which starts with `@`. -/
def base (n : List Nat) : List Nat := n.takeWhile (· != 64)

/-- Its version, for `foo@V` and `foo@@V`. -/
def version (n : List Nat) : List Nat := (n.dropWhile (· != 64)).dropWhile (· == 64)

/-- An edit can turn the name `n` into `t`: it gives a name without a version one, or makes a version the default. So `foo@V1` never becomes `foo`. -/
def Renames (t n : List Nat) : Prop := base t = base n ∧ (version n = [] ∨ version t = version n)

def renames (t n : List Nat) : Bool := base t == base n && (version n == [] || version t == version n)

theorem renames_iff {t n : List Nat} : renames t n = true ↔ Renames t n := by simp [renames,Renames]

@[refl] theorem Renames.refl (n : List Nat) : Renames n n := ⟨rfl,.inr rfl⟩

theorem Renames.trans {t m n : List Nat} (one : Renames m n) (two : Renames t m) : Renames t n := by
  refine ⟨two.1.trans one.1,one.2.elim .inl fun same => ?_⟩
  rcases two.2 with none_ | next
  · exact .inl (same.symm.trans none_)
  · exact .inr (next.trans same)

/-- The name of a group, without a version. -/
def signature (b : ByteArray) (f : FileInfo) (s : Section) : Option (List Nat) :=
  (f.symbols[s.info]?).bind fun x => match LinkObjects.groupName b f x with
    | .ok n => some (base n)
    | .error _ => none

/-- A section of a group has its new number. The editor writes the tables of relocations again, so `place` says nothing about their numbers. -/
def Member (f g : FileInfo) (place : Nat → Nat) (m n : Nat) : Prop :=
  (∀ s, f.sections[m]? = some s → s.index = m → lasting s = true → n = place m) ∧
    ∀ s, f.sections[m]? = some s → s.relocations = true → ∃ t, g.sections[n]? = some t ∧ t.relocations = true ∧ t.info = place s.info

/-- `t` is the group `s` with the new numbers of its sections. -/
structure Regrouped (wrap : List ByteArray) (b new : ByteArray) (f g : FileInfo) (place : Nat → Nat) (s t : Section) : Prop where
  size : t.size = s.size
  flags : number new t.start 4 = number b s.start 4
  members : ∀ j < s.size/4 - 1, Member f g place (number b (s.start+4+j*4) 4) (number new (t.start+4+j*4) 4)
  signature : wrap = [] → signature new g t = signature b f s

/-- A global symbol. -/
def Global (f : FileInfo) (i : Nat) (s : Relr.Elf.Objects.Symbol) : Prop := f.symbols[i]? = some s ∧ s.binding ≠ 0

/-- What an edited object keeps, and the new numbers of its sections and symbols. `wrap` has the names of `--wrap`. -/
structure Moved (wrap : List ByteArray) (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
  /-- Reserved numbers, such as SHN_ABS, stay. -/
  fixed : place 0 = 0 ∧ ∀ n, 2^32 ≤ n → place n = n
  small : ∀ n < 2^32, place n < 2^32
  /-- No other number, also outside the file, becomes that of a section with contents. -/
  own : ∀ s ∈ f.sections.toList, lasting s = true → ∀ n, place n = place s.index → n = s.index
  order : ∀ s ∈ f.sections.toList, ∀ t ∈ f.sections.toList, lasting s = true → lasting t = true → s.index < t.index →
    place s.index < place t.index
  onto : ∀ t ∈ g.sections.toList, lasting t = true → ∃ s ∈ f.sections.toList, lasting s = true ∧ t.index = place s.index
  kept : ∀ s ∈ f.sections.toList, lasting s = true → ∃ t, g.sections[place s.index]? = some t ∧ t.index = place s.index ∧
    keeps b new f g s t = true
  aligned : ∀ s ∈ f.sections.toList, lasting s = true → unwinds b f s = false → ∀ t, g.sections[place s.index]? = some t → alignment new t = alignment b s
  groups : ∀ s ∈ f.sections.toList, lasting s = true → s.kind = 17 → ∀ t, g.sections[place s.index]? = some t → Regrouped wrap b new f g place s t
  /-- No section without relocations gets some. -/
  aimed : ∀ r ∈ g.sections.toList, r.relocations = true → ∃ q ∈ f.sections.toList, q.relocations = true ∧ r.info = place q.info
  symbols : ∀ (i : Nat) (s : Relr.Elf.Objects.Symbol), f.symbols[i]? = some s → ∃ t, g.symbols[symbol i]? = some t ∧
    ((t.info = s.info ∧ t.value = s.value ∧ t.size = s.size ∧
      -- An unused symbol of a table loses its section.
      (s.sect = 0 ∨ Lasts f s.sect → t.sect = place s.sect)) ∨
    -- `--wrap` gives a reference another name. If the file has an entry with that name, one of the two takes the place of the other.
    -- It is strong if one of them is, unless it is a definition.
    (touches wrap s.name = true ∧ ¬ Lasts f s.sect ∧ s.binding ≠ 0 ∧ t.binding ≠ 0 ∧ (¬ Lasts g t.sect → s.binding = 1 → t.binding = 1)))
  /-- A name can get its first version. For the names with `--wrap` see `Named`. -/
  names : wrap = [] → ∀ i s t, Global f i s → g.symbols[symbol i]? = some t → Renames t.name s.name
  rises : wrap = [] → ∀ i j s t, Global f i s → Global f j t → i < j → symbol i < symbol j
  /-- The edits add no global symbol. -/
  onto_symbols : wrap = [] → ∀ k t, Global g k t → ∃ i s, Global f i s ∧ symbol i = k
  follows : wrap = [] → Followed b new f g place symbol

/-! ## The numbers of the editor -/

/-- The new number of each section with contents. These stay in order. All others get 0. -/
def numbers (f g : FileInfo) : Array Nat :=
  ((f.sections.toList.filter lasting).zip (g.sections.toList.filter lasting)).foldl (fun a (s,t) => a.set! s.index t.index)
    (Array.replicate f.sections.size 0)

def placeIn (a : Array Nat) (n : Nat) : Nat := if 2^32 ≤ n then n else a.getD n 0

/-- Local symbols move behind the marker of the file, and global ones behind all markers. -/
def symbolIn (f g : FileInfo) (i : Nat) : Nat :=
  let more := g.symbols.size - f.symbols.size
  if i == 0 then 0 else if (f.symbols[i]?).any (·.binding == 0) then i + min 1 more else i + more

def rising : List Nat → Bool
  | x::y::rest => decide (x < y) && rising (y::rest)
  | _ => true

/-- The part of `movedBy` that is about sections. -/
def sectionsBy (a : Array Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  let place := placeIn a
  let old := f.sections.toList.filter lasting
  let sources := Std.HashSet.ofList ((f.sections.toList.filter (·.relocations)).map fun r => place r.info)
  decide (a.size ≤ 2^32) && place 0 == 0 &&
    (List.range a.size).all (fun n => a.getD n 0 == 0 || (a.getD n 0 < 2^32 && (f.sections[n]?).any fun s => s.index == n && lasting s)) &&
    old.all (fun s => s.index < 2^32 && (g.sections[place s.index]?).any fun t => t.index == place s.index && keeps b new f g s t && (unwinds b f s || alignment new t == alignment b s)) &&
    rising (old.map (·.index)) && rising (old.map fun s => place s.index) &&
    old.map (fun s => place s.index) == (g.sections.toList.filter lasting).map (·.index) &&
    (g.sections.toList.filter (·.relocations)).all (fun r => sources.contains r.info)

def lasts (f : FileInfo) (n : Nat) : Bool := decide (2^32 ≤ n) || (f.sections[n]?).any fun c => c.index == n && lasting c

def globals (f : FileInfo) : List Nat := (List.range f.symbols.size).filter fun i => (f.symbols[i]?).any (·.binding != 0)

def symbolsBy (wrap : List ByteArray) (a : Array Nat) (symbol : Nat → Nat) (f g : FileInfo) : Bool :=
  (List.range f.symbols.size).all fun i => (f.symbols[i]?).all fun s => (g.symbols[symbol i]?).any fun t =>
    (t.info == s.info && t.value == s.value && t.size == s.size && (t.sect == placeIn a s.sect || !(s.sect == 0 || lasts f s.sect))) ||
      (touches wrap s.name && !lasts f s.sect && s.binding != 0 && t.binding != 0 && (lasts g t.sect || s.binding != 1 || t.binding == 1))

def memberBy (f g : FileInfo) (place : Nat → Nat) (m n : Nat) : Bool :=
  (f.sections[m]?).all fun s => (s.index != m || !lasting s || n == place m) &&
    (!s.relocations || (g.sections[n]?).any fun t => t.relocations && t.info == place s.info)

def groupsBy (wrap : List ByteArray) (place : Nat → Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  f.sections.toList.all fun s => !lasting s || s.kind != 17 || (g.sections[place s.index]?).all fun t =>
    t.size == s.size && number new t.start 4 == number b s.start 4 &&
      (List.range (s.size/4 - 1)).all (fun j => memberBy f g place (number b (s.start+4+j*4) 4) (number new (t.start+4+j*4) 4)) &&
      (!wrap.isEmpty || signature new g t == signature b f s)

/-- The global symbols are the same ones in the same order. -/
def globalsBy (symbol : Nat → Nat) (f g : FileInfo) : Bool :=
  (globals f).map symbol == globals g &&
    (globals f).all fun i => (f.symbols[i]?).all fun s => (g.symbols[symbol i]?).all fun t => renames t.name s.name

/-- `a` is the table of new numbers of the sections, and `symbol` gives those of the symbols. -/
def movedBy (wrap : List ByteArray) (a : Array Nat) (symbol : Nat → Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  sectionsBy a b new f g && groupsBy wrap (placeIn a) b new f g && symbolsBy wrap a symbol f g && (!wrap.isEmpty || (globalsBy symbol f g && followsBy (placeIn a) symbol b new f g))

/-- The files in question have 64-bit little-endian words. Bald's claims are about no others. -/
def moved (b new : ByteArray) : Bool :=
  match readInfoAs 8 1 b, readInfoAs 8 1 new with
  | .ok f, .ok g => movedBy [] (numbers f g) (symbolIn f g) b new f g
  | .error _, .ok _ => false
  | _, .error _ => true

/-- The same without the symbols, to say which part of an edit is wrong. -/
def movedSections (b new : ByteArray) : Bool :=
  match readInfoAs 8 1 b, readInfoAs 8 1 new with
  | .ok f, .ok g => sectionsBy (numbers f g) b new f g
  | _, _ => true

theorem rising_pairwise : ∀ {l : List Nat}, rising l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton ..
  | x::y::rest, ok => by
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at ok
    have more := rising_pairwise ok.2
    refine List.pairwise_cons.mpr ⟨fun z mz => ?_,more⟩
    rcases List.mem_cons.mp mz with rfl | mz
    · exact ok.1
    · exact Nat.lt_trans ok.1 ((List.pairwise_cons.mp more).1 z mz)

theorem lasting_index {s : Section} (h : lasting s = true) : s.index ≠ 0 := by
  unfold lasting at h
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  exact h.1.1.1

theorem keeps_lasting {b new f g s t} (h : keeps b new f g s t = true) : lasting t = true := by
  unfold keeps at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- A list that rises twice: the second row is smaller where the first is. -/
theorem rises {α : Type} {p q : α → Nat} : ∀ {l : List α}, (l.map p).Pairwise (· < ·) → (l.map q).Pairwise (· < ·) →
    ∀ x ∈ l, ∀ y ∈ l, p x < p y → q x < q y
  | [], _, _, _, mx, _, _, _ => by cases mx
  | a::l, one, two, x, mx, y, my, less => by
    simp only [List.map_cons,List.pairwise_cons,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at one two
    rcases List.mem_cons.mp mx with rfl | mx' <;> rcases List.mem_cons.mp my with rfl | my'
    · omega
    · exact two.1 y my'
    · have := one.1 x mx'; omega
    · exact rises one.2 two.2 x mx' y my' less

theorem lasts_iff {f : FileInfo} {n : Nat} : lasts f n = true ↔ Lasts f n := by
  unfold lasts Lasts
  simp only [Bool.or_eq_true,decide_eq_true_eq,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq]

theorem globals_iff {f : FileInfo} {i : Nat} : i ∈ globals f ↔ ∃ s, Global f i s := by
  unfold globals Global
  simp only [List.mem_filter,List.mem_range,Option.any_eq_true,bne_iff_ne]
  exact ⟨fun h => h.2,fun ⟨s,at_,g⟩ => ⟨(Array.getElem?_eq_some_iff.mp at_).1,s,at_,g⟩⟩

theorem globals_rise (f : FileInfo) : (globals f).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range

theorem memberBy_sound {f g : FileInfo} {place : Nat → Nat} {m n : Nat} (ok : memberBy f g place m n = true) : Member f g place m n := by
  unfold memberBy at ok
  refine ⟨fun s at_ is ls => ?_,fun s at_ rel => ?_⟩ <;> rw [at_] at ok
  · rw [Option.all_some,Bool.and_eq_true] at ok
    simpa [is,ls] using ok.1
  · rw [Option.all_some,Bool.and_eq_true] at ok
    simpa [rel,Option.any_eq_true] using ok.2

theorem groupsBy_sound {wrap : List ByteArray} {place : Nat → Nat} {b new : ByteArray} {f g : FileInfo} (ok : groupsBy wrap place b new f g = true) :
    ∀ s ∈ f.sections.toList, lasting s = true → s.kind = 17 → ∀ t, g.sections[place s.index]? = some t → Regrouped wrap b new f g place s t := by
  intro s ms ls group t at_
  have := List.all_eq_true.mp ok s ms
  rw [ls,at_,group] at this
  simp only [Bool.not_true,Bool.false_or,bne_self_eq_false,Option.all_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at this
  obtain ⟨⟨⟨one,two⟩,three⟩,four⟩ := this
  exact ⟨one,two,fun j lt => memberBy_sound (three j lt),fun none_ => four.resolve_left fun h => h none_⟩

theorem movedBy_sound {wrap : List ByteArray} {a : Array Nat} {symbol : Nat → Nat} {b new : ByteArray} {f g : FileInfo}
    (ok : movedBy wrap a symbol b new f g = true) : Moved wrap b new f g (placeIn a) symbol := by
  unfold movedBy at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ok,groups⟩,symbols⟩,globals_⟩ := ok
  unfold symbolsBy at symbols
  simp only [Bool.and_eq_true,List.all_eq_true,Option.any_eq_true,Option.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.mem_range] at symbols
  have follows (none_ : wrap = []) : Followed b new f g (placeIn a) symbol := by
    subst none_
    simp only [List.isEmpty_nil,Bool.not_true,Bool.false_or,Bool.and_eq_true] at globals_
    exact followsBy_sound globals_.2
  have globals_ (none_ : wrap = []) : (globals f).map symbol = globals g ∧ ∀ i ∈ globals f, ∀ s, f.symbols[i]? = some s →
      ∀ t, g.symbols[symbol i]? = some t → Renames t.name s.name := by
    subst none_
    rw [List.isEmpty_nil,Bool.not_true,Bool.false_or,Bool.and_eq_true] at globals_
    have globals_ := globals_.1
    unfold globalsBy at globals_
    simpa only [List.isEmpty_nil,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.all_eq_true,renames_iff] using globals_
  unfold sectionsBy at ok
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_filter,Option.any_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_imp,List.mem_range,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨size,zero⟩,only⟩,kept⟩,first⟩,second⟩,onto⟩,aimed⟩ := ok
  have first := rising_pairwise first
  have second := rising_pairwise second
  have some_ : ∀ s ∈ f.sections.toList, lasting s = true → placeIn a s.index ≠ 0 := fun s ms ls => by
    obtain ⟨_,t,_,⟨at_,keep⟩,_⟩ := kept s ms ls
    rw [← at_]
    exact lasting_index (keeps_lasting keep)
  have inside (n : Nat) (lt : n < 2^32) : placeIn a n = a.getD n 0 := by
    unfold placeIn
    exact ite_eq_right (by omega)
  have found (n : Nat) (lt : n < 2^32) : placeIn a n = 0 ∨ (placeIn a n < 2^32 ∧ ∃ s ∈ f.sections.toList, s.index = n ∧ lasting s = true) := by
    rw [inside n lt]
    by_cases here : n < a.size
    · rcases only n here with none_ | ⟨small,s,at_,eq,ls⟩
      · exact .inl none_
      · obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
        exact .inr ⟨small,_,by simp,eq,ls⟩
    · left
      simp [Array.getD,here]
  have order := rises first second
  simp only [List.mem_filter,and_imp] at order
  have small : ∀ n < 2^32, placeIn a n < 2^32 := fun n lt => by
    rcases found n lt with none_ | ⟨small,_⟩
    · omega
    · exact small
  refine ⟨⟨zero,fun n big => ite_eq_left big⟩,small,fun s ms ls n same => ?_,fun s ms t mt ls lt => order s ms ls t mt lt,fun t mt lt => ?_,
    fun s ms ls => ?_,fun s ms ls known t here => ?_,groupsBy_sound groups,fun r mr rel => ?_,fun i s here => ?_,fun none_ i s t here there => ?_,
      fun none_ i j s t gi gj lt => ?_,fun none_ k t here => ?_,follows⟩
  · have most := (kept s ms ls).1
    rcases Nat.lt_or_ge n (2^32) with lt | big
    · rcases found n lt with none_ | ⟨_,t,mt,rfl,lt'⟩
      · exact absurd (same.symm.trans none_) (some_ s ms ls)
      · rcases Nat.lt_trichotomy t.index s.index with less | eq | less
        · have := order t mt lt' s ms ls less; omega
        · exact eq
        · have := order s ms ls t mt lt' less; omega
    · have : placeIn a n = n := ite_eq_left big
      have := small _ most
      omega
  · have : t.index ∈ (g.sections.toList.filter lasting).map (·.index) := List.mem_map_of_mem (List.mem_filter.mpr ⟨mt,lt⟩)
    rw [← onto] at this
    obtain ⟨s,ms,eq⟩ := List.mem_map.mp this
    obtain ⟨ms,ls⟩ := List.mem_filter.mp ms
    exact ⟨s,ms,ls,eq.symm⟩
  · obtain ⟨_,t,here,⟨at_,keep⟩,_⟩ := kept s ms ls
    exact ⟨t,here,at_,keep⟩
  · obtain ⟨_,t',here',_,same⟩ := kept s ms ls
    rw [here] at here'
    cases here'
    exact same.resolve_left (by simp [known])
  · obtain ⟨q,⟨mq,rel'⟩,eq⟩ := aimed r mr rel
    exact ⟨q,mq,rel',eq.symm⟩
  · obtain ⟨t,there,kept⟩ := symbols i (Array.getElem?_eq_some_iff.mp here).1 s here
    refine ⟨t,there,?_⟩
    rcases kept with ⟨⟨⟨a,c⟩,d⟩,e⟩ | ⟨⟨⟨⟨near,none_⟩,x⟩,y⟩,strong⟩
    · refine .inl ⟨a,c,d,fun h => ?_⟩
      rcases e with e | e
      · exact e
      · exfalso
        have yes : (s.sect == 0 || lasts f s.sect) = true := by
          rcases h with h | h
          · simp [h]
          · simp [lasts_iff.mpr h]
        rw [yes] at e
        cases e
    · refine .inr ⟨near,fun h => ?_,by simpa using x,by simpa using y,fun free one => ?_⟩
      · rw [lasts_iff.mpr h] at none_
        cases none_
      · rcases strong with (h | h) | h
        · exact absurd (lasts_iff.mp h) free
        · simp [one] at h
        · exact h
  · exact (globals_ none_).2 i (globals_iff.mpr ⟨s,here⟩) s here.1 t there
  · have order := globals_rise g
    rw [← (globals_ none_).1] at order
    exact rises (p := id) (by simpa using globals_rise f) order i (globals_iff.mpr ⟨s,gi⟩) j (globals_iff.mpr ⟨t,gj⟩) lt
  · have : k ∈ (globals f).map symbol := by rw [(globals_ none_).1]; exact globals_iff.mpr ⟨t,here⟩
    obtain ⟨i,mi,eq⟩ := List.mem_map.mp this
    obtain ⟨s,gi⟩ := globals_iff.mp mi
    exact ⟨i,s,gi,eq⟩

/-- The numbers of an edit, from the two files. -/
def places (f g : FileInfo) : Nat → Nat := placeIn (numbers f g)

theorem moved_sound {b new : ByteArray} {f g : FileInfo} (ok : moved b new = true) (old : readInfoAs 8 1 b = .ok f) (read : readInfoAs 8 1 new = .ok g) :
    Moved [] b new f g (places f g) (symbolIn f g) := by
  unfold moved at ok
  rw [old,read] at ok
  exact movedBy_sound ok

/-- An edit does not make a file readable. -/
theorem moved_reads {b new : ByteArray} {g : FileInfo} (ok : moved b new = true) (read : readInfoAs 8 1 new = .ok g) :
    ∃ f, readInfoAs 8 1 b = .ok f := by
  unfold moved at ok
  rw [read] at ok
  split at ok
  · rename_i old _
    exact ⟨_,old⟩
  · cases ok
  · rename_i bad
    cases bad

/-! ## Several edits -/

/-- Sections with contents stay such, and so do reserved numbers. -/
theorem Moved.lasts {wrap : List ByteArray} {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (m : Moved wrap b new f g place symbol)
    {n : Nat} (h : Lasts f n) : Lasts g (place n) := by
  rcases h with h | ⟨s,at_,rfl,ls⟩
  · exact .inl (by rw [m.fixed.2 _ h]; exact h)
  · obtain ⟨t,there,eq,keep⟩ := m.kept s (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) ls
    exact .inr ⟨t,there,eq,keeps_lasting keep⟩

theorem base_plain : ∀ {n : List Nat}, 64 ∉ n → base n = n
  | [], _ => rfl
  | x :: n, h => by
    rw [List.mem_cons,not_or] at h
    rw [base,List.takeWhile_cons,ite_eq_left (bne_iff_ne.mpr (Ne.symm h.1))]
    exact congrArg (x :: ·) (base_plain h.2)

/-- So names without versions stay. -/
theorem base_same {m n : List Nat} (same : base m = base n) (one : 64 ∉ m) (two : 64 ∉ n) : m = n := by
  rwa [base_plain one,base_plain two] at same

theorem untouched (n : List Nat) : touches [] n = false := by simp [touches]

/-- Without `--wrap` a global symbol stays one. -/
theorem Moved.global {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (m : Moved [] b new f g place symbol) {i : Nat} {s}
    (h : Global f i s) : ∃ t, Global g (symbol i) t ∧ Renames t.name s.name := by
  obtain ⟨t,there,same⟩ := m.symbols i s h.1
  refine ⟨t,⟨there,?_⟩,m.names rfl i s t h there⟩
  rcases same with ⟨info,_⟩ | ⟨no,_⟩
  · rw [Symbol.binding,info]; exact h.2
  · rw [untouched] at no; cases no

private theorem followed_trans {b c d : ByteArray} {f g h : FileInfo} {p q u v : Nat → Nat} (one : Moved [] b c f g p u) (two : Moved [] c d g h q v) :
    Followed b d f h (fun n => q (p n)) (fun n => v (u n)) := by
  have first := one.follows rfl
  have second := two.follows rfl
  have next (s : Section) (ms : s ∈ f.sections.toList) (ls : lasting s = true) : ∃ t ∈ g.sections.toList, lasting t = true ∧
      g.sections[p s.index]? = some t ∧ t.index = p s.index ∧ t.kind = s.kind ∧ t.flags = s.flags := by
    obtain ⟨t,at_,eq,keep⟩ := one.kept s ms ls
    refine ⟨t,?_,keeps_lasting keep,at_,eq,?_⟩
    · rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
    · unfold keeps at keep
      simp only [Bool.and_eq_true,beq_iff_eq] at keep
      exact ⟨keep.1.1.1.1.2,keep.1.1.1.2⟩
  refine ⟨by rw [first.null,second.null],fun some_ x => first.sorted some_ (second.sorted ?_ x),fun x => first.tidy (second.tidy x),fun i s t here there => ?_,fun t mt at_ n mn some_ few => ?_,
    fun w mw aw m mm some_ s here => ?_,fun s ms ls w at_ => ?_,fun s ms ls flag some_ w at_ => ?_,fun s ms ls kind w at_ j lt x => ?_⟩
  · obtain ⟨_,at_,_⟩ := one.symbols 0 _ (Array.getElem?_eq_getElem some_)
    exact Nat.zero_lt_of_lt (Array.getElem?_eq_some_iff.mp at_).choose
  · obtain ⟨m,at_,_⟩ := one.symbols i s here
    have a := first.symbols i s m here at_
    have c := second.symbols _ m t at_ there
    exact ⟨c.1.trans a.1,fun x => a.2 (c.2 x)⟩
  · obtain ⟨r,mr,ar,eq,k,mk,left,few',eq'⟩ := second.uses t mt at_ n mn some_ few
    obtain ⟨w,mw,aw,eq2,m,mm,left',few2,eq3⟩ := first.uses r mr ar k mk left few'
    exact ⟨w,mw,aw,by rw [eq,eq2],m,mm,left',few2,by rw [eq',eq3]⟩
  · obtain ⟨t,at_,_⟩ := one.symbols m s here
    rcases first.used w mw aw m mm some_ s here with call | ⟨r,mr,ar,eq,mk,left⟩
    · exact .inl call
    rcases second.used r mr ar _ mk left t at_ with ⟨call,code⟩ | ⟨t',mt,at',eq',mn,left'⟩
    · refine .inl ⟨(first.symbols m s t here at_).1.symm.trans call,?_⟩
      -- The table was for the same section.
      unfold aims at aw
      simp only [Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at aw
      obtain ⟨_,q,atq,⟨iq,lq⟩,_⟩ := aw
      have mq : q ∈ f.sections.toList := by rw [← Array.getElem?_toList] at atq; exact List.mem_of_getElem? atq
      obtain ⟨v,_,_,atv,_,_,flags⟩ := next q mq lq
      unfold coded at code ⊢
      rw [eq] at code
      rw [atq]
      rw [iq] at atv
      rw [atv] at code
      simpa [flags] using code
    · exact .inr ⟨t',mt,at',by rw [eq',eq],mn,left'⟩
  · obtain ⟨t,mt,lt,at1,is,_,flags⟩ := next s ms ls
    have a := first.sections s ms ls t at1
    have c := second.sections t mt lt w (by rw [is]; exact at_)
    exact ⟨c.1.trans a.1,fun some_ => by rw [c.2 (by rw [flags]; exact some_),a.2 some_]⟩
  · obtain ⟨t,mt,lt,at1,is,_,flags⟩ := next s ms ls
    exact second.owners t mt lt (by rw [flags]; exact flag) (first.owners s ms ls flag some_ t at1) w (by rw [is]; exact at_)
  · obtain ⟨t,mt,lt',at1,is,kinds,_⟩ := next s ms ls
    have size := (one.groups s ms ls kind t at1).size
    exact first.members s ms ls kind t at1 j lt
      (second.members t mt lt' (kinds.trans kind) w (by rw [is]; exact at_) j (by rw [size]; exact lt) x)

theorem Moved.trans {b c d : ByteArray} {f g h : FileInfo} {p q u v : Nat → Nat} {wrap : List ByteArray} (one : Moved wrap b c f g p u) (two : Moved [] c d g h q v) :
    Moved wrap b d f h (fun n => q (p n)) (fun n => v (u n)) := by
  have next : ∀ s ∈ f.sections.toList, lasting s = true → ∃ t ∈ g.sections.toList, lasting t = true ∧ g.sections[p s.index]? = some t ∧ t.index = p s.index ∧
      keeps b c f g s t = true := fun s ms ls => by
    obtain ⟨t,at_,eq,keep⟩ := one.kept s ms ls
    refine ⟨t,?_,keeps_lasting keep,at_,eq,keep⟩
    obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    simp
  refine ⟨⟨by rw [one.fixed.1,two.fixed.1],fun n big => by rw [one.fixed.2 n big,two.fixed.2 n big]⟩,
    fun n lt => two.small _ (one.small n lt),fun s ms ls n same => ?_,fun s ms t mt ls lt less => ?_,fun t mt lt => ?_,fun s ms ls => ?_,fun s ms ls known w at_ => ?_,fun s ms ls group w at_ => ?_,fun r mr rel => ?_,
    fun i s here => ?_,fun none_ i s t gi there => ?_,fun none_ i j s t gi gj lt => ?_,fun none_ k t gk => ?_,fun none_ => ?_⟩
  · obtain ⟨t,mt,lt,_,eq,_⟩ := next s ms ls
    rw [← eq] at same
    exact one.own s ms ls n ((two.own t mt lt _ same).trans eq)
  · obtain ⟨s',ms',ls',_,eq,_⟩ := next s ms ls
    obtain ⟨t',mt',lt',_,eq',_⟩ := next t mt lt
    have := one.order s ms t mt ls lt less
    rw [← eq,← eq'] at this ⊢
    exact two.order s' ms' t' mt' ls' lt' this
  · obtain ⟨m,mm,lm,eq⟩ := two.onto t mt lt
    obtain ⟨s,ms,ls,eq'⟩ := one.onto m mm lm
    exact ⟨s,ms,ls,by rw [eq,eq']⟩
  · obtain ⟨t,mt,lt,_,eq,keep⟩ := next s ms ls
    obtain ⟨w,at_,eq',keep'⟩ := two.kept t mt lt
    refine ⟨w,by rw [← eq]; exact at_,by rw [← eq]; exact eq',?_⟩
    have aim : (g.sections.toList.any fun r => r.relocations && r.info == t.index) = true →
        (f.sections.toList.any fun r => r.relocations && r.info == s.index) = true := fun h => by
      obtain ⟨r,mr,h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨o,mo,rel,info⟩ := one.aimed r mr h.1
      exact List.any_eq_true.mpr ⟨o,mo,by simp only [Bool.and_eq_true,beq_iff_eq]; exact ⟨rel,one.own s ms ls _ (by rw [← info,h.2,eq])⟩⟩
    unfold keeps at keep keep' ⊢
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at keep keep' ⊢
    obtain ⟨⟨⟨⟨⟨_,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩ := keep
    obtain ⟨⟨⟨⟨⟨l,n1⟩,n2⟩,n3⟩,n4⟩,n5⟩ := keep'
    refine ⟨⟨⟨⟨⟨l,n1.trans k1⟩,n2.trans k2⟩,n3.trans k3⟩,n4.trans k4⟩,?_⟩
    rcases k5 with k5 | ⟨k5,k6⟩
    · exact .inl k5
    rcases n5 with (n5 | n5) | ⟨n5,n6⟩
    · exact .inl (.inl (k1 ▸ n5))
    · exact .inl (.inr (k4 ▸ n5))
    refine .inr ⟨n5.trans k5,?_⟩
    rcases k6 with (k6 | k6) | k6
    · exact .inl (.inl k6)
    · rcases n6 with (n6 | n6) | n6
      · exact .inl (.inl (k1 ▸ n6))
      · exact .inl (.inr (n6.trans k6))
      · exact .inr ⟨k2 ▸ n6.1,aim n6.2⟩
    · exact .inr k6
  · obtain ⟨t,mt,lt,at1,is,keep⟩ := next s ms ls
    refine (two.aligned t mt lt ?_ w (by rw [is]; exact at_)).trans (one.aligned s ms ls known t at1)
    unfold keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    exact keep.1.2.trans known
  · obtain ⟨t,mt,lt,at1,is,keep⟩ := next s ms ls
    have first := one.groups s ms ls group t at1
    have kind : t.kind = 17 := by
      unfold keeps at keep
      simp only [Bool.and_eq_true,beq_iff_eq] at keep
      omega
    have second := two.groups t mt lt kind w (by rw [is]; exact at_)
    refine ⟨second.size.trans first.size,second.flags.trans first.flags,fun j small => ?_,fun none_ => (second.signature rfl).trans (first.signature none_)⟩
    have b1 := first.members j small
    have b2 := second.members j (by rw [first.size]; exact small)
    refine ⟨fun x at_ is lx => ?_,fun x at_ rel => ?_⟩
    · have mx : x ∈ f.sections.toList := by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
      obtain ⟨y,_,ly,at1,iy,_⟩ := next x mx lx
      rw [is] at at1 iy
      have eq1 := b1.1 x at_ is lx
      rw [eq1] at b2
      exact b2.1 y at1 iy ly
    · obtain ⟨y,at1,rel1,eq1⟩ := b1.2 x at_ rel
      obtain ⟨z,at2,rel2,eq2⟩ := b2.2 y at1 rel1
      exact ⟨z,at2,rel2,by rw [eq2,eq1]⟩
  · obtain ⟨r',mr',rel',eq⟩ := two.aimed r mr rel
    obtain ⟨o,mo,ro,eq'⟩ := one.aimed r' mr' rel'
    exact ⟨o,mo,ro,by rw [eq,eq']⟩
  · obtain ⟨t,at_,first⟩ := one.symbols i s here
    obtain ⟨w,at',second⟩ := two.symbols _ t at_
    refine ⟨w,at',?_⟩
    rcases first with ⟨a,c,e,sect⟩ | ⟨near,none_,x,y,strong⟩
    · rcases second with ⟨a',c',e',sect'⟩ | ⟨no,_⟩
      · refine .inl ⟨a'.trans a,c'.trans c,e'.trans e,fun h => ?_⟩
        have eq := sect h
        rw [← eq]
        rcases h with h | h
        · exact sect' (.inl (by rw [eq,h]; exact one.fixed.1))
        · exact sect' (.inr (eq ▸ one.lasts h))
      · rw [untouched] at no; cases no
    · rcases second with ⟨a',_,_,sect'⟩ | ⟨no,_⟩
      · refine .inr ⟨near,none_,x,by rw [Symbol.binding,a']; exact y,fun free one_ => ?_⟩
        rw [Symbol.binding,a']
        exact strong (fun h => free (sect' (.inr h) ▸ two.lasts h)) one_
      · rw [untouched] at no; cases no
  · subst none_
    obtain ⟨m,gm,name_⟩ := one.global gi
    exact name_.trans (two.names rfl _ m t gm there)
  · subst none_
    obtain ⟨m,gm,_⟩ := one.global gi
    obtain ⟨m',gm',_⟩ := one.global gj
    exact two.rises rfl _ _ m m' gm gm' (one.rises rfl i j s t gi gj lt)
  · subst none_
    obtain ⟨m,s',gm,eq⟩ := two.onto_symbols rfl k t gk
    obtain ⟨i,s,gi,eq'⟩ := one.onto_symbols rfl m s' gm
    exact ⟨i,s,gi,by rw [eq',eq]⟩
  · subst none_
    exact followed_trans one two

#print axioms moved_sound
#print axioms Moved.trans
end LinkReference.Edited
