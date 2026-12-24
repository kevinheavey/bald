import LinkObjects

/-! The reference edits most objects before it links them. The editor writes the tables of
relocations behind all other sections and the markers for debug information between the local
and the global symbols. So sections and symbols get new numbers. `Moved` says which, and what
stays the same. Every edit runs `moved`, which checks this. -/

/-- Profile hints refer to symbols by table position. They cannot change
the meaning of a link, so the model leaves them out. -/
def LinkEdit.hint (kind : Nat) := [0x6fff4c02,0x6fff4c03,0x6fff4c09].contains kind

namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects

/-- A section that is not a table of relocations, symbols or names, nor a hint for profiles. -/
def lasting (s : Section) : Bool :=
  s.index != 0 && !s.relocations && ![2,3,18].contains s.kind && !LinkEdit.hint s.kind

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

/-- What an edited object keeps, and the new numbers of its sections and symbols. Names of symbols are not
here, because --wrap and symbol versions change them. -/
structure Moved (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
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
  /-- No section without relocations gets some. -/
  aimed : ∀ r ∈ g.sections.toList, r.relocations = true → ∃ q ∈ f.sections.toList, q.relocations = true ∧ r.info = place q.info
  symbols : ∀ (i : Nat) (s : Relr.Elf.Objects.Symbol), f.symbols[i]? = some s → ∃ t, g.symbols[symbol i]? = some t ∧
    t.info = s.info ∧ t.value = s.value ∧ t.size = s.size ∧
    -- An unused symbol of a table loses its section.
    (s.sect = 0 ∨ 2^32 ≤ s.sect ∨ (∃ c, f.sections[s.sect]? = some c ∧ c.index = s.sect ∧ lasting c = true) → t.sect = place s.sect)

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
    old.all (fun s => s.index < 2^32 && (g.sections[place s.index]?).any fun t => t.index == place s.index && keeps b new f g s t) &&
    rising (old.map (·.index)) && rising (old.map fun s => place s.index) &&
    old.map (fun s => place s.index) == (g.sections.toList.filter lasting).map (·.index) &&
    (g.sections.toList.filter (·.relocations)).all (fun r => sources.contains r.info)

/-- `a` is the table of new numbers. -/
def movedBy (a : Array Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  let place := placeIn a
  sectionsBy a b new f g && (List.range f.symbols.size).all fun i => (f.symbols[i]?).all fun s => (g.symbols[symbolIn f g i]?).any fun t =>
      t.info == s.info && t.value == s.value && t.size == s.size && (t.sect == place s.sect ||
        !(s.sect == 0 || decide (2^32 ≤ s.sect) || (f.sections[s.sect]?).any fun c => c.index == s.sect && lasting c))

/-- The files in question have 64-bit little-endian words. Bald's claims are about no others. -/
def moved (b new : ByteArray) : Bool :=
  match readInfoAs 8 1 b, readInfoAs 8 1 new with
  | .ok f, .ok g => movedBy (numbers f g) b new f g
  | _, _ => true

/-- The same without the symbols. `--wrap` adds new ones behind all others and joins those that get the same name. -/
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

theorem movedBy_sound {a : Array Nat} {b new : ByteArray} {f g : FileInfo} (ok : movedBy a b new f g = true) :
    Moved b new f g (placeIn a) (symbolIn f g) := by
  unfold movedBy sectionsBy at ok
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_filter,Option.any_eq_true,Option.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_imp,List.mem_range,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,zero⟩,only⟩,kept⟩,first⟩,second⟩,onto⟩,aimed⟩,symbols⟩ := ok
  have first := rising_pairwise first
  have second := rising_pairwise second
  have some_ : ∀ s ∈ f.sections.toList, lasting s = true → placeIn a s.index ≠ 0 := fun s ms ls => by
    obtain ⟨_,t,_,at_,keep⟩ := kept s ms ls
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
    fun s ms ls => ?_,fun r mr rel => ?_,fun i s here => ?_⟩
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
  · obtain ⟨_,t,here,at_,keep⟩ := kept s ms ls
    exact ⟨t,here,at_,keep⟩
  · obtain ⟨q,⟨mq,rel'⟩,eq⟩ := aimed r mr rel
    exact ⟨q,mq,rel',eq.symm⟩
  · obtain ⟨t,there,⟨⟨a,c⟩,d⟩,e⟩ := symbols i (Array.getElem?_eq_some_iff.mp here).1 s here
    refine ⟨t,there,a,c,d,fun h => ?_⟩
    rcases e with e | e
    · exact e
    · exfalso
      have yes : (s.sect == 0 || decide (2^32 ≤ s.sect) || (f.sections[s.sect]?).any fun c => c.index == s.sect && lasting c) = true := by
        rcases h with h | h | ⟨c,at_,eq,lc⟩
        · simp [h]
        · simp [h]
        · simp [at_,eq,lc]
      rw [yes] at e
      cases e

/-- The numbers of an edit, from the two files. -/
def places (f g : FileInfo) : Nat → Nat := placeIn (numbers f g)

theorem moved_sound {b new : ByteArray} {f g : FileInfo} (ok : moved b new = true) (old : readInfoAs 8 1 b = .ok f) (read : readInfoAs 8 1 new = .ok g) :
    Moved b new f g (places f g) (symbolIn f g) := by
  unfold moved at ok
  rw [old,read] at ok
  exact movedBy_sound ok

/-! ## Several edits -/

theorem Moved.trans {b c d : ByteArray} {f g h : FileInfo} {p q u v : Nat → Nat} (one : Moved b c f g p u) (two : Moved c d g h q v) :
    Moved b d f h (fun n => q (p n)) (fun n => v (u n)) := by
  have next : ∀ s ∈ f.sections.toList, lasting s = true → ∃ t ∈ g.sections.toList, lasting t = true ∧ g.sections[p s.index]? = some t ∧ t.index = p s.index ∧
      keeps b c f g s t = true := fun s ms ls => by
    obtain ⟨t,at_,eq,keep⟩ := one.kept s ms ls
    refine ⟨t,?_,keeps_lasting keep,at_,eq,keep⟩
    obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    simp
  refine ⟨⟨by rw [one.fixed.1,two.fixed.1],fun n big => by rw [one.fixed.2 n big,two.fixed.2 n big]⟩,
    fun n lt => two.small _ (one.small n lt),fun s ms ls n same => ?_,fun s ms t mt ls lt less => ?_,fun t mt lt => ?_,fun s ms ls => ?_,fun r mr rel => ?_,
    fun i s here => ?_⟩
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
  · obtain ⟨r',mr',rel',eq⟩ := two.aimed r mr rel
    obtain ⟨o,mo,ro,eq'⟩ := one.aimed r' mr' rel'
    exact ⟨o,mo,ro,by rw [eq,eq']⟩
  · obtain ⟨t,at_,a,c,e,sect⟩ := one.symbols i s here
    obtain ⟨w,at',a',c',e',sect'⟩ := two.symbols _ t at_
    refine ⟨w,at',a'.trans a,c'.trans c,e'.trans e,fun h => ?_⟩
    have eq := sect h
    rw [← eq]
    refine sect' ?_
    rcases h with h | h | ⟨o,here',is,lo⟩
    · exact .inl (by rw [eq,h]; exact one.fixed.1)
    · exact .inr (.inl (by rw [eq,one.fixed.2 _ h]; exact h))
    · have mo : o ∈ f.sections.toList := by
        obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp here'
        simp
      obtain ⟨t',_,lt,at2,eq2,_⟩ := next o mo lo
      rw [is] at at2 eq2
      exact .inr (.inr ⟨t',by rw [eq]; exact at2,by rw [eq,eq2],lt⟩)

#print axioms moved_sound
#print axioms Moved.trans
end LinkReference.Edited
