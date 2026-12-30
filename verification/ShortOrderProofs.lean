import ShortFillProofs
import ShortHashProofs
import SystemLinkMeaning

/-! The detailed description of a file with a dynamic section implies what the short one asks of its entries and tables: `Orders`. -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open Relr

/-- A file with a dynamic section, as both descriptions read it. -/
structure Loaded (c : Case) (moves : Bool) : Prop where
  read : View.read c.bytes .x86 none = .ok c.view
  mappable : Mappable moves c.bytes

namespace Loaded
variable {c : Case} {moves : Bool}

theorem allows_access (h : Loaded c moves) {flags a n : Nat} (ok : c.view.allows flags a n = true) {i : Nat} (lt : i < n) :
    access c.bytes (a+i) &&& flags = flags := by
  obtain ⟨g,mem,has,low,high⟩ := allows_header (linked_reads h.read) ok
  unfold access
  rw [covers_only h.mappable mem (covers_inside (by omega) (by omega))]
  exact has

/-- Copies name rows of the file, since the names of each copy are compared with those in the library. -/
theorem rowed (h : Loaded c moves) (ok : c.aliases = true) : Rowed c.bytes c.view := by
  intro e mem code
  have := List.all_eq_true.mp ok e mem
  have copy : c.view.machine.request e.code = some .copy := by rw [(linked_reads h.read).machine,code]; rfl
  simp only [copy,bne_self_eq_false,Bool.false_or] at this
  cases at_ : c.view.symbol c.bytes e.row with
  | none => rw [at_] at this; cases this
  | some s => rfl

theorem apart (h : Loaded c moves) (ok : c.aliases = true) : (entries c.bytes).Pairwise fun e f => e.site+e.width c.bytes ≤ f.site ∨ f.site+f.width c.bytes ≤ e.site :=
  linked_apart h.mappable h.read (h.rowed ok)

/-- DT_TEXTREL is a tag that the short description doesn't know, and DF_TEXTREL is the same as a flag. -/
theorem writable (h : Loaded c moves) (names : c.aliases = true) (ok : c.fillable = true) (none_ : tag c.bytes 22 = none) (flag : (tag c.bytes 30).getD 0 &&& 4 = 0) :
    ∀ e ∈ entries c.bytes, ∀ i < e.width c.bytes, access c.bytes (e.site+i) &&& 2 = 2 := by
  intro f mem i lt
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((linked_entries h.mappable h.read).mem_iff.mpr mem)
  rw [← linked_width h.mappable h.read (h.rowed names) he] at lt
  unfold Case.fillable at ok
  simp only [linked_tag h.read,none_,flag,Option.isSome_none,bne_self_eq_false,Bool.false_or] at ok
  exact h.allows_access (List.all_eq_true.mp ok e he) lt

/-- glibc wants DT_PLTREL to be DT_RELA even if DT_JMPREL is empty. -/
theorem sizes (h : Loaded c moves) (ok : c.hashed = true) (named : c.places.count ≠ 0) (kind : tag c.bytes 2 = some 0 → ∀ n ∈ tag c.bytes 20, n = 7) :
    (∀ t ∈ [(9,24),(11,24),(20,7),(37,8)], ∀ v ∈ tag c.bytes t.1, v = t.2) ∧ ((tag c.bytes 23).isSome = true → (tag c.bytes 20).isSome = true) := by
  obtain ⟨units,jumps,seven,_⟩ := linked_tables h.read
  refine ⟨?_,jumps⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at units ⊢
  refine ⟨units.1,?_,fun n mem => (seven n mem).elim id fun zero => kind zero n mem,units.2⟩
  unfold Case.hashed at ok
  simp only [linked_tag h.read,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,named,or_false,false_and] at ok
  rcases ok with none_ | ⟨ok,_⟩
  · intro v mem
    rw [← linked_tag h.read,show c.view.tags = [] from List.isEmpty_iff.mp none_] at mem
    simp at mem
  · intro v mem
    rw [ok] at mem
    exact (Option.some.inj mem).symm

/-- The tables of entries and names are in memory. -/
theorem inside (h : Loaded c moves) (ok : c.spelled = true) : ∀ t ∈ [(7,8),(23,2),(36,35),(5,10)], ∀ a ∈ tag c.bytes t.1, ∃ n ∈ tag c.bytes t.2, Present c.bytes a n := by
  have rest := (linked_tables h.read).2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at rest ⊢
  refine ⟨rest.1,rest.2.1,rest.2.2,fun a mem => ?_⟩
  unfold Case.spelled at ok
  simp only [linked_tag h.read] at ok
  rcases Bool.or_eq_true_iff.mp ok with none_ | ok
  · rw [← linked_tag h.read,show c.view.tags = [] from List.isEmpty_iff.mp none_] at mem
    simp at mem
  · rw [show tag c.bytes 5 = some a from mem] at ok
    cases size : tag c.bytes 10 with
    | none => rw [size] at ok; cases ok
    | some n =>
      rw [size] at ok
      simp only [Bool.and_eq_true] at ok
      cases near : c.near a n with
      | none => rw [near] at ok; simp at ok
      | some p =>
        have := range_present (linked_reads h.read) (show Mapping.mapRange c.view.segments c.bytes.size a n = some p from near) (start := 0) (size := n) (by omega)
        exact ⟨n,rfl,this⟩

private theorem dups_nodup {l : List Nat} (same : l.eraseDups.length = l.length) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons] at same
    have le : ∀ l : List Nat, l.eraseDups.length ≤ l.length := by
      intro l
      induction h : l.length using Nat.strongRecOn generalizing l with
      | ind n ih =>
        cases l with
        | nil => simp
        | cons b l =>
          rw [List.eraseDups_cons,List.length_cons]
          have f := List.length_filter_le (fun x => !x == b) l
          rw [List.length_cons] at h
          have := ih _ (by omega) (l.filter fun x => !x == b) rfl
          omega
    have f := List.length_filter_le (fun x => !x == a) l
    have e := le (l.filter fun x => !x == a)
    have all : (l.filter fun x => !x == a) = l := List.filter_sublist.eq_of_length (by omega)
    rw [all] at same
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih (by omega)⟩
    rw [← all] at mem
    simpa using (List.mem_filter.mp mem).2

/-- Only DT_NEEDED repeats, if the file has no DT_AUXILIARY. -/
theorem directory (h : Loaded c moves) (understood : ∀ t ∈ tags c.bytes, t.1 ∈ knownTags) : (((tags c.bytes).map (·.1)).filter (· != 1)).Nodup := by
  have one := dups_nodup (linked_single h.read)
  rw [List.filter_map]
  rwa [show (tags c.bytes).filter ((· != 1) ∘ (·.1)) = (tags c.bytes).filter (fun t => t.1 != 1 && t.1 != 0x7ffffffd) from List.filter_congr fun t mem => by
    have : t.1 ≠ 0x7ffffffd := fun same => by have := understood t mem; rw [same] at this; exact absurd this (by decide)
    simp [this]]

/-! ## The hash tables -/

/-- Both tables of the file, as the reader of the detailed description has them. -/
theorem decoded {b : ByteArray} {ss : List Mapping.Segment} {ts : Elf.Tags} {n : Nat} {all : List Dynamic.HashIndex.Table}
    (ok : Dynamic.HashIndex.decodeCounted b ss ts n = .ok all) : 0 < n ∧ 24*n ≤ b.size ∧ ((ts.lookup 4).isSome = true ∨ (ts.lookup 0x6ffffef5).isSome = true) ∧
    (∀ p, ts.lookup 4 = some p → ∃ t ∈ all, Dynamic.HashIndex.readSysv b ss p = .ok t ∧ t.limit = n) ∧
    ∀ p, ts.lookup 0x6ffffef5 = some p → ∃ t ∈ all, Dynamic.HashIndex.readGnu b ss p n = .ok t := by
  unfold Dynamic.HashIndex.decodeCounted at ok
  obtain ⟨_,size,ok⟩ := CoreLink.bind_ok.mp ok
  have size := checked (reason := "dynamic symbol count exceeds image") size
  simp only [Bool.and_eq_true,decide_eq_true_eq] at size
  refine ⟨size.1,size.2,?_⟩
  cases sysv : ts.lookup 4 with
  | none =>
    cases gnu : ts.lookup 0x6ffffef5 with
    | none => simp only [sysv,gnu] at ok; cases ok
    | some q =>
      simp only [sysv,gnu] at ok
      obtain ⟨u,second,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok
      exact ⟨.inr rfl,fun _ no => (by cases no),fun p same => by cases same; exact ⟨u,by simp,second⟩⟩
  | some p =>
    simp only [sysv] at ok
    obtain ⟨t,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,limit,ok⟩ := CoreLink.bind_ok.mp ok
    have limit : t.limit = n := by simpa using checked (reason := "SysV hash disagrees with SHT_DYNSYM") limit
    cases gnu : ts.lookup 0x6ffffef5 with
    | none =>
      simp only [gnu] at ok
      cases ok
      exact ⟨.inl rfl,fun q same => by cases same; exact ⟨t,by simp,first,limit⟩,fun _ no => by cases no⟩
    | some q =>
      simp only [gnu] at ok
      obtain ⟨u,second,ok⟩ := CoreLink.bind_ok.mp ok
      cases ok
      exact ⟨.inl rfl,fun q same => by cases same; exact ⟨t,by simp,first,limit⟩,fun p same => by cases same; exact ⟨u,by simp,second⟩⟩

/-- Row `i` is one that others can look for: a definition, or a function of a library to which the program gives an address. -/
def Known (c : Case) (i : Nat) : Prop := i < c.places.count ∧ (c.view.symbol c.bytes i).any (fun s => s.defined || s.value != 0) = true

private theorem hashes (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) (h : Loaded c moves) (count : c.places.count ≠ 0) (some_ : (∃ j, Known c j) ∨ tables c.bytes ≠ []) :
    ∃ (all : List Dynamic.HashIndex.Table) (names : List Name) (exports : List Nat), Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count = .ok all ∧
      (∀ t ∈ all, t.valid names exports = true) ∧ (∀ i, Known c i → i ∈ exports) ∧ ∀ i s, i < c.places.count → c.view.symbol c.bytes i = some s → names[i]? = some s.name := by
  unfold Case.hashed at ok
  have tagged : c.view.tags.isEmpty = false := by rw [(linked_tags h.read).1]; simpa using tagged
  have named : (c.places.count == 0) = false := by simp [count]
  simp only [tagged,named,Bool.false_and,Bool.false_or,Bool.and_eq_true] at ok
  have listed : ∀ i, Known c i → i ∈ ((List.range c.places.count).map (c.view.symbol c.bytes)).zipIdx.filterMap fun (s,i) => if s.any (fun y => y.defined || y.value != 0) then some i else none := by
    intro i some_
    refine List.mem_filterMap.mpr ⟨(c.view.symbol c.bytes i,i),?_,by simp only [some_.2,ite_true]⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [some_.1]
  have ok := ok.2
  rcases Bool.or_eq_true_iff.mp ok with none_ | ok
  · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,linked_tag h.read] at none_
    rcases some_ with ⟨j,some_⟩ | some_
    · have := listed j some_
      rw [List.isEmpty_iff.mp none_.1.1] at this
      cases this
    · exact absurd (by unfold tables; rw [none_.1.2,none_.2]; rfl) some_
  · cases made : Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count with
    | error e => rw [made] at ok; cases ok
    | ok all =>
      rw [made] at ok
      simp only [Bool.and_eq_true,List.all_eq_true] at ok
      refine ⟨all,_,_,rfl,ok.2,listed,fun i s lt at_ => ?_⟩
      simp [lt,at_]

/-- A search in a hash table stays in memory and ends. -/
theorem searchable (h : Loaded c moves) (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) : Searchable c.bytes := by
  have found : (tag c.bytes 4 = none ∧ tag c.bytes 0x6ffffef5 = none) ∨ ∃ (all : List Dynamic.HashIndex.Table) (names : List Name) (exports : List Nat),
      Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count = .ok all ∧ ∀ t ∈ all, t.valid names exports = true := by
    unfold Case.hashed at ok
    have tagged : c.view.tags.isEmpty = false := by rw [(linked_tags h.read).1]; simpa using tagged
    rw [tagged,Bool.false_or] at ok
    rcases Bool.or_eq_true_iff.mp ok with none_ | ok
    · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,linked_tag h.read] at none_
      exact .inl ⟨none_.1.2,none_.2⟩
    simp only [Bool.and_eq_true] at ok
    rcases Bool.or_eq_true_iff.mp ok.2 with none_ | ok
    · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,linked_tag h.read] at none_
      exact .inl ⟨none_.1.2,none_.2⟩
    · cases made : Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count with
      | error e => rw [made] at ok; cases ok
      | ok all =>
        rw [made] at ok
        simp only [Bool.and_eq_true,List.all_eq_true] at ok
        exact .inr ⟨all,_,_,rfl,ok.2⟩
  rcases found with ⟨sysv,gnu⟩ | ⟨all,names,exports,made,valid⟩
  · constructor
    · intro p mem; rw [gnu] at mem; cases mem
    · intro p mem; rw [sysv] at mem; cases mem
  obtain ⟨_,_,_,sysv,gnu⟩ := decoded made
  constructor
  · intro p mem
    obtain ⟨t,mem,read⟩ := gnu p (by rw [linked_tag h.read]; exact mem)
    exact gnu_searchable h.mappable (linked_reads h.read) read (valid t mem)
  · intro p mem
    obtain ⟨t,mem,read,_⟩ := sysv p (by rw [linked_tag h.read]; exact mem)
    exact sysv_searchable h.mappable (linked_reads h.read) read (valid t mem)

/-- What each table leads to: the rows of a range that have the name. All rows that others can look for are in the range. There is a table if there is such a row. -/
theorem table_rows (h : Loaded c moves) (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) (count : c.places.count ≠ 0) (some_ : (∃ j, Known c j) ∨ tables c.bytes ≠ [])
    (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true) :
    tables c.bytes ≠ [] ∧ ∀ t ∈ tables c.bytes, ∃ first, 0 < first ∧ (∀ i, Known c i → first ≤ i) ∧
      ∀ n i, i ∈ t n ↔ first ≤ i ∧ i < c.places.count ∧ (nameRow c.bytes i).name = n := by
  obtain ⟨all,names,exports,made,valid,listed,named⟩ := hashes ok tagged h count some_
  obtain ⟨_,size,one,sysv,gnu⟩ := decoded made
  simp only [linked_tag h.read] at one sysv gnu
  have named : ∀ i < c.places.count, names[i]? = some (nameRow c.bytes i).name := by
    intro i lt
    obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (readable i lt)
    rw [named i s lt at_]
    have := linked_symbol h.mappable h.read at_
    cases tag6 : tag c.bytes 0x6ffffff0 with
    | none => rw [(this.2 tag6).1]
    | some _ => obtain ⟨_,row⟩ := this.1 (by rw [tag6]; rfl); rw [row.name]
  have range : ∀ t ∈ all, ∀ i ∈ exports, t.first ≤ i ∧ i < t.limit := by
    intro t mem i there
    have := valid t mem
    unfold Dynamic.HashIndex.Table.valid at this
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at this
    exact this.2 i there
  constructor
  · unfold tables
    rcases one with one | one <;> obtain ⟨p,at_⟩ := Option.isSome_iff_exists.mp one <;> simp [at_]
  · intro u mem
    unfold tables at mem
    rcases List.mem_append.mp mem with mem | mem <;> simp only [Option.mem_toList,Option.map_eq_some_iff] at mem <;> obtain ⟨p,at_,rfl⟩ := mem
    · obtain ⟨t,mem,read⟩ := gnu p at_
      have g := gnu_table h.mappable (linked_reads h.read) read
      have last : t.limit = c.places.count := by
        unfold Dynamic.HashIndex.Table.limit
        rcases g.chains with ⟨_,first,none_⟩ | ⟨_,le,all⟩
        · rw [first,none_]; simp
        · rw [all]; simp; omega
      have small : t.chains.size ≤ c.bytes.size := by unfold Dynamic.HashIndex.Table.limit at last; omega
      refine ⟨t.first,?_,fun i some_ => (range t mem i (listed i some_)).1,fun n i => ?_⟩
      · have := g.sizes.2.1
        rcases g.chains with ⟨_,first,_⟩ | ⟨first,_,_⟩ <;> omega
      · rw [gnu_rows g (valid t mem) named small n i,last]
    · obtain ⟨t,mem,read,last⟩ := sysv p at_
      have g := sysv_table h.mappable (linked_reads h.read) read
      have count : numberAt c.bytes (p+4) 4 = c.places.count := by
        rw [← last]
        unfold Dynamic.HashIndex.Table.limit
        have := g.sizes.2
        rw [g.first,g.chains]; simp; omega
      refine ⟨1,by decide,fun i some_ => by have := (range t mem i (listed i some_)).1; rw [g.first] at this; exact this,fun n i => ?_⟩
      rw [sysv_rows g (valid t mem) (by rw [count]; exact named) n i,count]

/-- All tables lead to the same rows, as far as others can look for these. -/
theorem alike (h : Loaded c moves) (ok : c.hashed = true) (tagged : tags c.bytes ≠ []) (count : c.places.count ≠ 0) (some_ : (∃ j, Known c j) ∨ tables c.bytes ≠ [])
    (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true) :
    tables c.bytes ≠ [] ∧ ∀ t ∈ tables c.bytes, ∀ u ∈ tables c.bytes, ∀ n, ∀ i ∈ t n, Known c i → i ∈ u n := by
  obtain ⟨some_,rows⟩ := h.table_rows ok tagged count some_ readable
  refine ⟨some_,fun t ht u hu n i mem known => ?_⟩
  obtain ⟨_,_,_,left⟩ := rows t ht
  obtain ⟨_,_,low,right⟩ := rows u hu
  have := (left n i).mp mem
  exact (right n i).mpr ⟨low i known,this.2.1,this.2.2⟩

end Loaded
end Short
