import ShortMarksProofs
import SystemLinkOfferProofs

/-! A library defines the same names for a link in both descriptions, and asks for the same ones. -/
namespace Short
open SystemLink (SharedFile SharedSymbol Outlook)
open CoreLink (letters)

/-- A symbol of the Lean linker for each row of a library that others can use, as `library_same` proves it. -/
structure SameLibrary (rows : List NameRow) (lib : SharedFile) : Prop where
  row : ∀ y ∈ lib.symbols, ∃ r ∈ rows, SameShared r y ∧ ¬Private r
  symbol : ∀ r ∈ rows, ¬Private r → ∃ y ∈ lib.symbols, SameShared r y

/-- What linkers write into libraries: symbols are local, global, weak or unique, and the mark for a hidden version is only on definitions. -/
structure UsualRow (r : NameRow) : Prop where
  bind : r.bind ∈ [0,1,2,10]
  open_ : r.place = 0 → r.hidden = false

theorem letters_versioned (n v : String) : letters (n++"@"++v) = versioned (letters n) (letters v) := by
  simp [letters,versioned,String.toList_append]

/-- GNU ld writes a row for each version of a library, with its name. Such a row defines nothing. -/
def VersionRow (r : NameRow) : Prop := r.place = 0xfff1 ∧ r.kind = 1 ∧ r.size = 0 ∧ r.version.map (·.2) = some r.name

/-- A row that others can use defines its names exactly if the Lean linker's symbol does. -/
theorem defines_same {r : NameRow} {y : SharedSymbol} (same : SameShared r y) (usual : UsualRow r) (known : ¬Private r) (small : r.visibility < 4) :
    r.defines = true ↔ y.defined = true := by
  unfold Private at known
  have bind := usual.bind
  simp only [not_or,not_and] at known
  obtain ⟨global,seen,numbered,_⟩ := known
  rw [same.defined]
  unfold NameRow.defines
  simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,Bool.or_eq_true,beq_iff_eq]
  constructor
  · exact fun h => h.1.1.2
  · intro some_
    have := seen some_
    have := numbered some_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bind ⊢
    exact ⟨⟨⟨by omega,some_⟩,by omega⟩,this⟩

private theorem version_name {r : NameRow} {y : SharedSymbol} (same : SameShared r y) {v : String} (at_ : y.version = some v) :
    ∃ w, r.version = some w ∧ w.2 = letters v := by
  have := same.version
  rw [at_] at this
  exact Option.map_eq_some_iff.mp this.symm

private theorem name_version {r : NameRow} {y : SharedSymbol} (same : SameShared r y) {w : Version} (at_ : r.version = some w) :
    ∃ v, y.version = some v ∧ letters v = w.2 := by
  have := same.version
  rw [at_] at this
  exact Option.map_eq_some_iff.mp this

private theorem symbol_at {lib : SharedFile} {y : SharedSymbol} (mem : y ∈ lib.symbols) : ∃ i ∈ List.range' 0 lib.symbols.size, lib.symbols[i]! = y := by
  obtain ⟨i,lt,rfl⟩ := Array.getElem_of_mem mem
  exact ⟨i,by simpa [List.mem_range'_1] using lt,getElem!_pos lib.symbols i lt⟩

private theorem at_symbol {lib : SharedFile} {i : Nat} (mem : i ∈ List.range' 0 lib.symbols.size) : lib.symbols[i]! ∈ lib.symbols := by
  have lt : i < lib.symbols.size := by simpa [List.mem_range'_1] using mem
  rw [getElem!_pos lib.symbols i lt]; exact Array.getElem_mem lt

/-- A symbol that defines a name has a row that does, too. -/
theorem symbol_row {rows : List NameRow} {lib : SharedFile} (same : SameLibrary rows lib) (usual : ∀ r ∈ rows, UsualRow r) (small : ∀ r ∈ rows, r.visibility < 4)
    {y : SharedSymbol} (my : y ∈ lib.symbols) (defined : y.defined = true) {n : String}
    (name : y.hidden = false ∧ n = y.name ∨ ∃ v, y.version = some v ∧ n = y.name++"@"++v) :
    ∃ r ∈ rows, SameShared r y ∧ r.defines = true ∧ letters n ∈ r.names := by
  obtain ⟨r,mr,s,known⟩ := same.row y my
  have some_ := s.defined.mp defined
  refine ⟨r,mr,s,(defines_same s (usual r mr) known (small r mr)).mpr defined,?_⟩
  unfold NameRow.names
  simp only [show (r.place == 0) = false from beq_eq_false_iff_ne.mpr some_,Bool.false_and,Bool.or_false]
  rcases name with ⟨seen,rfl⟩ | ⟨v,version,rfl⟩
  · rw [← s.hidden,seen,s.name]
    exact List.mem_cons_self ..
  · obtain ⟨w,at_,text⟩ := version_name s version
    have full : letters (y.name++"@"++v) ∈ r.version.toList.map fun v => versioned r.name v.2 := by
      rw [at_,letters_versioned,s.name,← text]; simp
    split
    · exact full
    · exact List.mem_cons_of_mem _ full

/-- The names that a library defines for a link, apart from those of versions. -/
theorem library_offers {rows : List NameRow} {lib : SharedFile} (same : SameLibrary rows lib) (usual : ∀ r ∈ rows, UsualRow r) (small : ∀ r ∈ rows, r.visibility < 4)
    {look : Outlook} {n : String} (free : n ∉ look.supplied)
    (plain : ∀ r ∈ rows, VersionRow r → letters n ∉ r.names) :
    (∃ a ∈ (lib.summary look).offers, a.name = n) ↔ ∃ r ∈ rows, r.defines = true ∧ letters n ∈ r.names := by
  constructor
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨i,mi,defined,_,_,name⟩ := ((lib.summary_exact look).1 a).mp mem
    have my := at_symbol mi
    obtain ⟨r,mr,_,def_,has⟩ := symbol_row same usual small my defined (name.imp (fun h => ⟨h.1,h.2.2⟩) id)
    exact ⟨r,mr,def_,has⟩
  · rintro ⟨r,mr,def_,name⟩
    have known : ¬Private r := by
      unfold NameRow.defines at def_
      simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false] at def_
      rintro (h | ⟨_,h⟩ | ⟨_,h⟩ | h)
      · omega
      · omega
      · exact def_.2 h
      · exact plain r mr h name
    obtain ⟨y,my,s⟩ := same.symbol r mr known
    have defined := (defines_same s (usual r mr) known (small r mr)).mp def_
    have some_ := s.defined.mp defined
    obtain ⟨i,mi,at_⟩ := symbol_at my
    have made : ∀ m : String, (y.hidden = false ∧ y.name ∉ look.supplied ∧ m = y.name ∨ ∃ v, y.version = some v ∧ m = y.name++"@"++v) →
        ∃ a ∈ (lib.summary look).offers, a.name = m := fun m h => by
      refine ⟨⟨m,i,.shared (y.meets look.lld)⟩,((lib.summary_exact look).1 _).mpr ⟨i,mi,?_⟩,rfl⟩
      unfold SharedFile.Offers
      rw [at_]
      exact ⟨defined,rfl,rfl,h⟩
    unfold NameRow.names at name
    simp only [show (r.place == 0) = false from beq_eq_false_iff_ne.mpr some_,Bool.false_and,Bool.or_false] at name
    have full : letters n ∈ (r.version.toList.map fun v => versioned r.name v.2) → ∃ a ∈ (lib.summary look).offers, a.name = n := fun mem => by
      obtain ⟨w,mw,text⟩ := List.mem_map.mp mem
      obtain ⟨v,version,same_⟩ := name_version s (Option.mem_toList.mp mw)
      refine made n (.inr ⟨v,version,ascii_inj ?_⟩)
      show letters n = letters _
      rw [letters_versioned,s.name,same_]; exact text.symm
    split at name
    · exact full name
    · rename_i seen
      rcases List.mem_cons.mp name with plain | name
      · have : n = y.name := ascii_inj (show letters n = letters _ by rw [s.name]; exact plain)
        exact made n (.inl ⟨by rw [s.hidden]; simpa using seen,this ▸ free,this⟩)
      · exact full name

/-- The names that a library can't do without. -/
theorem library_asks {rows : List NameRow} {lib : SharedFile} (same : SameLibrary rows lib) (usual : ∀ r ∈ rows, UsualRow r) {look : Outlook} {n : String} :
    (∃ d ∈ (lib.summary look).demands, d.name = n) ↔ ∃ r ∈ rows, r.place = 0 ∧ r.bind ≠ 0 ∧ r.bind ≠ 2 ∧ letters n ∈ r.names := by
  have wanted : ∀ {r : NameRow} {y : SharedSymbol}, UsualRow r → SameShared r y → r.place = 0 → (letters n ∈ r.names ↔ y.wanted = n) := by
    intro r y usual s none_
    unfold NameRow.names SharedSymbol.wanted
    simp only [none_,beq_self_eq_true,Bool.true_and,usual.open_ none_,Bool.false_or]
    cases at_ : r.version with
    | none =>
      have : y.version = none := by have := s.version; rw [at_] at this; simpa using this
      simp only [this,Option.isSome_none,Bool.false_eq_true,ite_false,Option.toList_none,List.map_nil,List.mem_singleton]
      rw [← s.name]
      exact ⟨fun h => (ascii_inj h).symm,fun h => by rw [h]⟩
    | some w =>
      obtain ⟨v,version,text⟩ := name_version s at_
      simp only [version,Option.isSome_some,ite_true,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
      rw [← s.name,← text,← letters_versioned]
      exact ⟨fun h => (ascii_inj h).symm,fun h => by rw [h]⟩
  constructor
  · rintro ⟨d,mem,rfl⟩
    obtain ⟨i,mi,open_,firm,made⟩ := ((lib.summary_exact look).2 d).mp mem
    have my := at_symbol mi
    generalize lib.symbols[i]! = y at *
    obtain ⟨r,mr,s,known⟩ := same.row y my
    have none_ : r.place = 0 := Decidable.byContradiction fun some_ => by have := s.defined.mpr some_; rw [open_] at this; cases this
    refine ⟨r,mr,none_,fun h => known (.inl h),by rw [← s.bind]; exact firm,(wanted (usual r mr) s none_).mpr ?_⟩
    rw [made]
  · rintro ⟨r,mr,none_,global,firm,name⟩
    have known : ¬Private r := by
      rintro (h | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
      · exact global h
      · exact h none_
      · exact h none_
      · rw [none_] at h; cases h
    obtain ⟨y,my,s⟩ := same.symbol r mr known
    obtain ⟨i,mi,at_⟩ := symbol_at my
    refine ⟨⟨y.wanted,i,true,false⟩,((lib.summary_exact look).2 _).mpr ⟨i,mi,?_⟩,(wanted (usual r mr) s none_).mp name⟩
    unfold SharedFile.Asks
    rw [at_]
    refine ⟨?_,by rw [s.bind]; exact firm,rfl⟩
    cases d : y.defined with
    | false => rfl
    | true => exact absurd none_ (s.defined.mp d)

/-- Reading a library gives such symbols. -/
theorem same_library {b : ByteArray} {f : Relr.Elf.Objects.FileInfo} {st strings : Relr.Elf.Objects.Section} (t : LibraryTables b f st strings) (p : Directed b f st strings)
    (once : ((versions b).map (·.number)).Nodup) (first : (nameRow b 0).bind = 0)
    (asks : ∀ i < st.size/24, (nameRow b i).place = 0 → ∀ u ∈ versions b, u.number = (nameRow b i).number → u.library ≠ none)
    {lib : SharedFile} {own : List String} (ok : SharedFile.contents .x86 b f = .ok (lib.symbols,own)) {o : Object} (bytes : o.bytes = b) : SameLibrary o.rows lib := by
  obtain ⟨left,right,_⟩ := library_same t p once asks ok
  rw [object_rows t bytes]
  constructor
  · intro y mem
    obtain ⟨i,_,lt,same,known⟩ := left y mem
    exact ⟨_,List.mem_map_of_mem (List.mem_range.mpr lt),same,known⟩
  · intro r mem known
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
    refine right i (Nat.pos_of_ne_zero fun zero => ?_) (List.mem_range.mp lt) known
    subst zero
    exact known (.inl first)

end Short
