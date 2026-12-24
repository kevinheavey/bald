import LinkObjects
import LinkCrel

/-! What section GC follows in an object: relocations, groups and SHF_LINK_ORDER. An edit gives the sections and symbols new
numbers, and `Followed` says that each of these still leads to the same section. -/

/-- Profile hints refer to symbols by table position. They cannot change
the meaning of a link, so the model leaves them out. -/
def LinkEdit.hint (kind : Nat) := [0x6fff4c02,0x6fff4c03,0x6fff4c09].contains kind

namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects

/-- A section that is not a table of relocations, symbols or names, nor a hint for profiles. -/
def lasting (s : Section) : Bool :=
  s.index != 0 && !s.relocations && ![2,3,18].contains s.kind && !LinkEdit.hint s.kind

/-- The numbers of the symbols that a relocation table uses, in any of its three forms. -/
def symbolsOf (b : ByteArray) (t : Section) : List Nat :=
  if t.kind == 4 then (List.range (t.size/24)).map fun j => number b (t.start+j*24+12) 4
  else if t.kind == 9 then (List.range (t.size/16)).map fun j => number b (t.start+j*16+12) 4
  else match LinkCrel.decode (b.extract t.start (t.start+t.size)) with
    | .ok table => table.rows.map (·.symbol)
    | .error _ => []

/-- The name of a section. -/
def called (b : ByteArray) (f : FileInfo) (s : Section) : Option (List Nat) :=
  (f.sections[sectionNames b]?).bind fun t => (nameAt b t (number b (number b 40 8 + 64*s.index) 4)).toOption

/-- A loaded section, one with SHF_LINK_ORDER or SHF_GNU_RETAIN, or a note outside any group. -/
def scanned (s : Section) : Bool := s.flags &&& 0x200082 != 0 || (s.kind == 7 && s.flags &&& 0x200 == 0)

/-- GNU ld does not follow what debug information refers to. -/
def debugging (n : List Nat) : Bool :=
  [".debug",".zdebug",".line",".stab",".gnu.linkonce.wi.",".gnu.debuglto_.debug_"].any fun p => (LinkReserved.ascii p).isPrefixOf n

/-- GNU ld follows the relocations of this section when it keeps it. -/
def followed (b : ByteArray) (f : FileInfo) (s : Section) : Bool := scanned s || (called b f s).any (!debugging ·)

theorem followed_of_scanned {b : ByteArray} {f : FileInfo} {s : Section} (h : scanned s = true) : followed b f s = true := by
  simp [followed,h]

/-- Section GC follows this table. The editor gives other references in debug information. -/
def aims (b : ByteArray) (f : FileInfo) (t : Section) : Bool :=
  t.relocations && (f.sections[t.info]?).any fun s => s.index == t.info && lasting s && followed b f s

/-- A symbol that TLS accesses use: the variable, the start of the module's block, or the function that they call, maybe with a version.
A shorter access does not need them all. -/
def threaded (s : Relr.Elf.Objects.Symbol) : Bool :=
  s.info % 16 == 6 || s.name == LinkReserved.ascii "_TLS_MODULE_BASE_" || (LinkReserved.ascii "__tls_get_addr").isPrefixOf s.name

/-- The table is for loaded code. Only there do TLS accesses get shorter. -/
def coded (f : FileInfo) (t : Section) : Bool := (f.sections[t.info]?).any fun s => s.flags &&& 2 != 0 && s.flags &&& 4 != 0

/-- There is a section with contents and this number. -/
def Has (f : FileInfo) (n : Nat) : Prop := ∃ c, f.sections[n]? = some c ∧ lasting c = true

structure Followed (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
  null : symbol 0 = 0
  /-- If local symbols come first, they did before. -/
  sorted : LinkObjects.orderedBindings g = true → LinkObjects.orderedBindings f = true
  /-- If no section is in two groups, none was. -/
  single : LinkObjects.singleGroups new g = true → LinkObjects.singleGroups b f = true
  symbols : ∀ (i : Nat) s t, f.symbols[i]? = some s → g.symbols[symbol i]? = some t → threaded t = threaded s ∧ (Has g t.sect → Has f s.sect)
  /-- Such a section uses no symbol that it did not use before. -/
  uses : ∀ t ∈ g.sections.toList, aims new g t = true → ∀ n ∈ symbolsOf new t, n ≠ 0 → n < g.symbols.size →
    ∃ q ∈ f.sections.toList, aims b f q = true ∧ t.info = place q.info ∧ ∃ m ∈ symbolsOf b q, m ≠ 0 ∧ m < f.symbols.size ∧ n = symbol m
  /-- It still uses all of them, but for those that a shorter TLS access does not need. -/
  used : ∀ q ∈ f.sections.toList, aims b f q = true → ∀ m ∈ symbolsOf b q, m ≠ 0 → ∀ s, f.symbols[m]? = some s → threaded s = true ∧ coded f q = true ∨
    ∃ t ∈ g.sections.toList, aims new g t = true ∧ t.info = place q.info ∧ symbol m ∈ symbolsOf new t ∧ symbol m ≠ 0
  /-- A section keeps its name, and the section that it belongs to by SHF_LINK_ORDER. -/
  sections : ∀ s ∈ f.sections.toList, lasting s = true → ∀ t, g.sections[place s.index]? = some t → called new g t = called b f s ∧
    (s.flags &&& 0x80 ≠ 0 → t.link = place s.link)
  /-- No member of a group becomes a section with contents. -/
  members : ∀ s ∈ f.sections.toList, lasting s = true → s.kind = 17 → ∀ t, g.sections[place s.index]? = some t → ∀ j < s.size/4 - 1,
    Has g (number new (t.start+4+j*4) 4) → Has f (number b (s.start+4+j*4) 4)

/-! ## The check -/

def has (f : FileInfo) (n : Nat) : Bool := (f.sections[n]?).any lasting

theorem has_iff {f : FileInfo} {n : Nat} : has f n = true ↔ Has f n := by simp [has,Has,Option.any_eq_true]

/-- The sections with the symbols that they use, in new numbers. -/
def usesIn (b : ByteArray) (f : FileInfo) (place symbol : Nat → Nat) (left : Section → Nat → Bool) : List (Nat × Nat) :=
  (f.sections.toList.filter (aims b f)).flatMap fun q =>
    ((symbolsOf b q).filter fun m => m != 0 && decide (m < f.symbols.size) && !left q m).map fun m => (place q.info,symbol m)

def within (xs ys : List (Nat × Nat)) : Bool :=
  xs == ys || (let all := Std.HashSet.ofList ys; xs.all all.contains)

theorem within_sound {xs ys : List (Nat × Nat)} (h : within xs ys = true) : ∀ x ∈ xs, x ∈ ys := by
  unfold within at h
  simp only [Bool.or_eq_true,beq_iff_eq,List.all_eq_true,Std.HashSet.contains_ofList,List.contains_iff_mem] at h
  rcases h with rfl | h
  · exact fun _ h => h
  · exact h

theorem mem_uses {b f place symbol left} {x : Nat × Nat} : x ∈ usesIn b f place symbol left ↔
    ∃ q ∈ f.sections.toList, aims b f q = true ∧ x.1 = place q.info ∧
      ∃ m ∈ symbolsOf b q, m ≠ 0 ∧ m < f.symbols.size ∧ left q m = false ∧ x.2 = symbol m := by
  simp only [usesIn,List.mem_flatMap,List.mem_filter,List.mem_map,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨q,⟨mq,aq⟩,m,⟨mm,⟨some_,few⟩,stays⟩,rfl⟩
    exact ⟨q,mq,aq,rfl,m,mm,some_,few,stays,rfl⟩
  · rintro ⟨q,mq,aq,one,m,mm,some_,few,stays,two⟩
    exact ⟨q,⟨mq,aq⟩,m,⟨mm,⟨some_,few⟩,stays⟩,Prod.ext one.symm two.symm⟩

def followsBy (place symbol : Nat → Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  let brief := fun q m => coded f q && (f.symbols[m]?).any threaded
  let now := usesIn new g id id fun _ _ => false
  symbol 0 == 0 && (!LinkObjects.orderedBindings g || LinkObjects.orderedBindings f) &&
    (!LinkObjects.singleGroups new g || LinkObjects.singleGroups b f) &&
    (List.range f.symbols.size).all (fun i => (f.symbols[i]?).all fun s => (g.symbols[symbol i]?).all fun t =>
      threaded t == threaded s && (!has g t.sect || has f s.sect)) &&
    within now (usesIn b f place symbol fun _ _ => false) && within (usesIn b f place symbol brief) now &&
    f.sections.toList.all fun s => !lasting s || (g.sections[place s.index]?).all fun t =>
      called new g t == called b f s && (s.flags &&& 0x80 == 0 || t.link == place s.link) &&
      (s.kind != 17 || (List.range (s.size/4 - 1)).all fun j => !has g (number new (t.start+4+j*4) 4) || has f (number b (s.start+4+j*4) 4))

theorem followsBy_sound {place symbol : Nat → Nat} {b new : ByteArray} {f g : FileInfo} (ok : followsBy place symbol b new f g = true) :
    Followed b new f g place symbol := by
  unfold followsBy at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨null,sorted⟩,single⟩,symbols⟩,uses⟩,used⟩,sections⟩ := ok
  have each (s : Section) (ms : s ∈ f.sections.toList) (ls : lasting s = true) (t : Section) (at_ : g.sections[place s.index]? = some t) := by
    have := List.all_eq_true.mp sections s ms
    rw [ls,at_] at this
    simp only [Bool.not_true,Bool.false_or,Option.all_some,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,List.mem_range,
      Bool.not_eq_true',has_iff] at this
    exact this
  refine ⟨null,fun h => by simpa [h] using sorted,fun h => by simpa [h] using single,fun i s t at_ there => ?_,fun t mt at_ n mn some_ few => ?_,fun q mq aq m mm some_ s here => ?_,
    fun s ms ls t at_ => ⟨(each s ms ls t at_).1.1,fun some_ => (each s ms ls t at_).1.2.resolve_left some_⟩,
    fun s ms ls kind t at_ j lt h => ?_⟩
  · have := List.all_eq_true.mp symbols i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp at_).1)
    rw [at_,Option.all_some,there,Option.all_some,Bool.and_eq_true] at this
    refine ⟨by simpa using this.1,fun h => has_iff.mp ?_⟩
    simpa [has_iff.mpr h] using this.2
  · obtain ⟨q,mq,aq,one,m,mm,left,few',_,two⟩ := mem_uses.mp (within_sound uses (t.info,n) (mem_uses.mpr ⟨t,mt,at_,rfl,n,mn,some_,few,rfl,rfl⟩))
    exact ⟨q,mq,aq,one,m,mm,left,few',two⟩
  · cases call : coded f q && threaded s with
    | true => rw [Bool.and_eq_true] at call; exact .inl call.symm
    | false =>
      obtain ⟨t,mt,at_,one,n,mn,left,_,_,two⟩ := mem_uses.mp (within_sound used (place q.info,symbol m)
        (mem_uses.mpr ⟨q,mq,aq,rfl,m,mm,some_,(Array.getElem?_eq_some_iff.mp here).1,by simp [here,call],rfl⟩))
      have two : symbol m = n := two
      exact .inr ⟨t,mt,at_,one.symm,two ▸ mn,two ▸ left⟩
  · have := ((each s ms ls t at_).2.resolve_left fun h => h kind) j lt
    rcases this with no | yes
    · rw [has_iff.mpr h] at no; cases no
    · exact yes

end LinkReference.Edited
