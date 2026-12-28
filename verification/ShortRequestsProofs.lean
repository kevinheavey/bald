import ShortOrdersProofs

/-! What the file asks the loader for, as both descriptions see it: libraries, versions and names. -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open CoreLink (letters ofLetters)
open Relr

variable {c : Case} {moves : Bool}

namespace Loaded

/-- Both read the same number at an address. -/
theorem number_at (h : Loaded c moves) {a n v : Nat} (at_ : c.number a n = some v) : numberAt c.bytes a n = v := by
  obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp at_
  have := range_stored h.mappable (linked_reads h.read) (show Mapping.mapRange c.view.segments c.bytes.size a n = some p from near) (i := 0) (.inr rfl)
  rw [num_eq]
  unfold numberAt
  rw [show stored c.bytes a = p from this]

/-- The records that the detailed description follows are those of the short one, and the last one has no next. -/
theorem chain_follows (h : Loaded c moves) {link : Nat} : ∀ {n a : Nat} {ps : List Nat}, c.chain link n a = some ps →
    chained c.bytes link n a = ps ∧ ∀ p ∈ ps.getLast?, numberAt c.bytes (p+link) 4 = 0
  | 0, _, _, ok => by simp [Case.chain] at ok
  | 1, a, ps, ok => by
    unfold Case.chain at ok
    split at ok
    · rename_i zero
      cases ok
      have zero := h.number_at (beq_iff_eq.mp zero)
      simp [chained,zero]
    · cases ok
  | n+2, a, ps, ok => by
    unfold Case.chain at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨step,at_,_,some_,qs,rest,rfl⟩ := ok
    have at_ := h.number_at at_
    have some_ : step ≠ 0 := by simpa using some_
    obtain ⟨same,last⟩ := h.chain_follows rest
    constructor
    · rw [chained,at_,ite_eq_right_iff.mpr (fun no => absurd no some_),same]
    · cases qs with
      | nil => rw [chained] at same; cases same
      | cons q qs => simpa using last

/-- A table of versions: its last record, and those that each record leads to. -/
private theorem table_ends (h : Loaded c moves) {table count link names first last : Nat} (next : count = table+1)
    (ok : (match c.view.tags.lookup table, c.view.tags.lookup count with
      | none, none => true
      | some a, some n => (c.chain link n a).any (·.all fun p => (do c.chain last (← c.number (p+names) 2) (p+(← c.number (p+first) 4))).isSome)
      | _, _ => false) = true) :
    (∀ p ∈ (versionTable c.bytes table link).getLast?, numberAt c.bytes (p+link) 4 = 0) ∧ ∀ p ∈ versionTable c.bytes table link,
      ∀ q ∈ (chained c.bytes last (numberAt c.bytes (p+names) 2) (p+numberAt c.bytes (p+first) 4)).getLast?, numberAt c.bytes (q+last) 4 = 0 := by
  subst next
  simp only [linked_tag h.read] at ok
  unfold versionTable
  cases t : tag c.bytes table with
  | none => simp
  | some a =>
    cases n : tag c.bytes (table+1) with
    | none => simp [t,n] at ok
    | some n =>
      simp only [t,n,Option.any_eq_true,List.all_eq_true] at ok
      obtain ⟨ps,follows,ok⟩ := ok
      obtain ⟨same,ends⟩ := h.chain_follows follows
      simp only [Option.elim,Option.getD_some,same]
      refine ⟨ends,fun p mem => ?_⟩
      obtain ⟨qs,inner⟩ := Option.isSome_iff_exists.mp (ok p mem)
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at inner
      obtain ⟨m,m_,f,f_,inner⟩ := inner
      obtain ⟨same,ends⟩ := h.chain_follows inner
      rw [h.number_at m_,h.number_at f_,same]
      exact ends

/-- The name of a version that the file defines is right behind the first 20 bytes of its record, as all linkers write it. -/
def Close (b : ByteArray) : Prop := ∀ a ∈ versionTable b 0x6ffffffc 16, numberAt b (a+12) 4 < 28

/-- All records of versions have the known format, and each list ends where its number says. -/
theorem records (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) :
    let b := c.bytes
    (∀ p ∈ versionTable b 0x6ffffffe 12 ++ versionTable b 0x6ffffffc 16, numberAt b p 2 = 1) ∧ let last := fun (next : Nat) (ps : List Nat) => ∀ p ∈ ps.getLast?, numberAt b (p+next) 4 = 0
      last 12 (versionTable b 0x6ffffffe 12) ∧ last 16 (versionTable b 0x6ffffffc 16) ∧ ∀ p ∈ versionTable b 0x6ffffffe 12, last 12 (neededBy b p) := by
  have same := linked_versions h.mappable h.read close
  unfold Case.versioned at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨needs,defs⟩,_⟩,_⟩,_⟩,_⟩ := ok
  have needs := h.table_ends rfl needs
  have defs := h.table_ends rfl defs
  exact ⟨fun p mem => (List.mem_append.mp mem).elim (fun mem => (same.hashed p mem).1) fun mem => (same.defined p mem).1,needs.1,defs.1,needs.2⟩

/-! ## Strings of the dynamic section -/

/-- The strings of a tag, where the detailed description can read them all. -/
theorem strings_read (h : Loaded c moves) {t : Nat} {ns : List Name} (ok : c.strings t = ns.map some) :
    ((tags c.bytes).filter (·.1 == t)).map (string c.bytes ·.2) = ns := by
  unfold Case.strings at ok
  rw [(linked_tags h.read).1] at ok
  generalize (tags c.bytes).filter (·.1 == t) = ts at ok ⊢
  induction ts generalizing ns with
  | nil => cases ns with
    | nil => rfl
    | cons _ _ => cases ok
  | cons u ts ih => cases ns with
    | nil => cases ok
    | cons n ns =>
      simp only [List.map_cons,List.cons.injEq] at ok ⊢
      exact ⟨(linked_string h.mappable h.read ok.1).symm,ih ok.2⟩

private theorem lookup_filter : ∀ (l : List (Nat × Nat)) (t : Nat), l.lookup t = ((l.filter (·.1 == t)).head?).map (·.2)
  | [], _ => rfl
  | (u,x) :: l, t => by
    rw [List.lookup_cons,List.filter_cons]
    by_cases same : t = u
    · subst same; simp
    · rw [show (t == u) = false from beq_eq_false_iff_ne.mpr same,lookup_filter l t]
      simp [show ¬u = t from fun e => same e.symm]

/-- The string of a tag that is there at most once. -/
theorem string_read (h : Loaded c moves) {t : Nat} {n : Option Name} (ok : c.strings t = n.toList.map some) : (tag c.bytes t).map (string c.bytes) = n := by
  have all := h.strings_read ok
  unfold tag
  rw [lookup_filter,Option.map_map]
  generalize (tags c.bytes).filter (·.1 == t) = ts at all ⊢
  cases n with
  | none => rw [List.map_eq_nil_iff.mp all]; rfl
  | some n =>
    obtain ⟨u,rfl,same⟩ := List.map_eq_singleton_iff.mp all
    simp [same]

private theorem sublist_some : ∀ {ls : List (Option Name)} {ns : List Name}, ls.Sublist (ns.map some) → ∃ ms : List Name, ms.Sublist ns ∧ ls = ms.map some
  | _, [], h => ⟨[],.slnil,by simpa using h⟩
  | ls, n :: ns, h => by
    cases h with
    | cons _ h => obtain ⟨ms,sub,same⟩ := sublist_some h; exact ⟨ms,sub.cons _,same⟩
    | cons_cons _ h => obtain ⟨ms,sub,rfl⟩ := sublist_some h; exact ⟨n :: ms,sub.cons_cons _,rfl⟩

/-- The names of the libraries, in the order of the link. One that `--as-needed` made optional can be missing if it defines nothing that the link uses. -/
theorem needed (h : Loaded c moves) (ok : c.link.source.loads (c.strings 1) = true) :
    let r := c.link.source
    let used := fun l => ∃ g ∈ r.globals, ∃ i, g.owner = .shared l i
    let named := fun (ls : List Nat) => ls.map fun l => letters r.libraries[l]!.soname
    (neededNames c.bytes).Sublist (named (List.range r.libraries.size)) ∧
      ∀ l < r.libraries.size, used l ∨ r.libraries[l]!.optional = false → letters r.libraries[l]!.soname ∈ neededNames c.bytes := by
  unfold SystemLink.Resolved.loads at ok
  simp only [Bool.and_eq_true,List.isSublist_iff_sublist] at ok
  obtain ⟨least,most⟩ := ok
  have most : (c.strings 1).Sublist (((List.range c.link.source.libraries.size).map fun l => letters c.link.source.libraries[l]!.soname).map some) := by
    simpa [Function.comp_def] using most
  obtain ⟨ms,sub,same⟩ := sublist_some most
  have names : neededNames c.bytes = ms := h.strings_read same
  refine ⟨by rw [names]; exact sub,fun l lt some_ => ?_⟩
  have mem := least.subset (List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨List.mem_range.mpr lt,?_⟩,rfl⟩)
  · rw [same,List.mem_map] at mem
    obtain ⟨n,mem,eq⟩ := mem
    rw [names,← Option.some.inj eq]; exact mem
  · rcases some_ with ⟨g,mem,i,own⟩ | must
    · refine Bool.or_eq_true_iff.mpr (.inl ?_)
      rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
      exact List.mem_filterMap.mpr ⟨g,Array.mem_toList_iff.mpr mem,by rw [own]⟩
    · simp [must]

/-! ## The loader -/

/-- Both read the same path of the loader, with a zero behind it. -/
theorem loader (h : Loaded c moves) (heads : ∀ g ∈ headers c.bytes, g.kind = 3 → g.stored = 0 ∨ g.offset+g.stored ≤ c.bytes.size) {n : Name}
    (whole : 0 ∉ n) (ok : c.view.interp = some (n ++ [0])) :
    ∃ g ∈ (headers c.bytes).find? (·.kind == 3), text c.bytes g.offset = n ∧ g.stored = n.length+1 := by
  rw [linked_interp h.read] at ok
  obtain ⟨g,found,same⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨g,found,?_⟩
  have fits := heads g (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)
  have size := congrArg List.length same
  simp only [List.length_map,List.length_range,List.length_append,List.length_singleton] at size
  have size : g.stored = n.length+1 := by omega
  have small : min g.stored c.bytes.size = n.length+1 := by omega
  rw [small] at same
  have at_ : ∀ i (lt : i < n.length+1), byte c.bytes (g.offset+i) = (n ++ [0])[i]'(by simpa using lt) := by
    intro i lt
    have := congrArg (·[i]?) same
    simpa [lt,List.getElem?_eq_getElem] using this
  refine ⟨?_,size⟩
  rw [text_until (last := g.offset+n.length) (by rw [at_ _ (by omega)]; simp) (by omega) fun i low high zero => by
    have := at_ (i-g.offset) (by omega)
    rw [show g.offset+(i-g.offset) = i by omega,zero,List.getElem_append_left (by omega)] at this
    exact whole (this ▸ List.getElem_mem _)]
  rw [show g.offset+n.length-g.offset = n.length by omega]
  refine List.ext_getElem (by simp) fun i low high => ?_
  simp only [List.getElem_map,List.getElem_range]
  rw [at_ i (by omega),List.getElem_append_left]

/-- PT_PHDR has the place of the program headers. -/
theorem located (h : Loaded c moves) (ok : c.headers = true) : ∀ g ∈ headers c.bytes, g.kind = 6 → g.stored ≠ 0 → stored c.bytes g.address = num c.bytes 32 8 := by
  intro g mem kind some_
  unfold Case.headers at ok
  simp only [Bool.and_eq_true] at ok
  have r := linked_reads h.read
  have := List.all_eq_true.mp ok.2 (g.segment,g.flags,g.align) (by rw [r.access]; exact List.mem_map_of_mem mem)
  simp only [Bool.and_eq_true] at this
  have near := this.1.1.1.1.1.2
  have place := this.1.1.1.2
  simp only [Header.segment,kind,num_eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at near place
  have near : c.near g.address g.stored = some g.offset := by simpa [some_] using near
  have := range_stored h.mappable r (show Mapping.mapRange c.view.segments c.bytes.size g.address g.stored = some g.offset from near) (i := 0) (.inr rfl)
  simp only [Nat.add_zero] at this
  rw [this]; exact place.1

/-! ## Rows and versions -/

private theorem two_bit {x : Nat} (bit : x / 2 % 2 = 1) : x &&& 2 = 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 2 = 2^1 by decide,Nat.testBit_two_pow]
  by_cases one : 1 = i
  · subst one
    simp [Nat.testBit_eq_decide_div_mod_eq,bit]
  · simp [one]

-- Keep version lookups and byte reads folded when comparing row fields.
attribute [local irreducible] versions string numberAt tag

/-- Each version that the file needs is one of a library that it asks for. That library has it, unless a record with its number says that it can be missing. -/
theorem version_libraries (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) : ∀ v ∈ versions c.bytes, ∀ l ∈ v.library, some l ∈ c.strings 1 ∧
    ((∃ u ∈ versions c.bytes, u.library.isSome = true ∧ u.number = v.number ∧ u.flags &&& 2 = 2) ∨
      ∃ lib ∈ c.link.source.libraries, letters lib.soname = l ∧ ∃ n ∈ lib.versions, letters n = v.version.2) := by
  have same := linked_versions h.mappable h.read close
  have made : ∀ a ∈ versionTable c.bytes 0x6ffffffe 12, ∀ q ∈ neededBy c.bytes a,
      (⟨numberAt c.bytes (q+6) 2 % 2^15,(numberAt c.bytes q 4,string c.bytes (numberAt c.bytes (q+8) 4)),some (string c.bytes (numberAt c.bytes (a+4) 4)),
        numberAt c.bytes (q+4) 2⟩ : Tagged) ∈ versions c.bytes := fun a ma q mq => by
    unfold versions
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨q,mq,rfl⟩⟩)
  unfold Case.versioned at ok
  simp only [Bool.and_eq_true] at ok
  have all := List.all_eq_true.mp ok.1.1.2
  intro v mem l lib
  unfold versions at mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a,ma,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
    cases lib
    have := all _ ((same.needed _ _ _).mpr ⟨a,ma,q,mq,rfl,rfl,rfl⟩)
    simp only [Bool.and_eq_true,Bool.or_eq_true,Array.any_eq_true',List.any_eq_true,beq_iff_eq] at this
    refine ⟨List.contains_iff_mem.mp this.1,this.2.imp (fun weak => ?_) id⟩
    obtain ⟨a',ma',q',mq',bit,number⟩ := (same.optional _).mp (List.contains_iff_mem.mp weak)
    refine ⟨_,made a' ma' q' mq',rfl,by dsimp only; rw [number],?_⟩
    dsimp only
    exact two_bit bit
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases lib

/-- glibc only accepts packed entries from a file that asks for this version, if the file asks its C library for versions at all. -/
theorem packed (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) :
    (tag c.bytes 36).isSome = true → ∀ v ∈ versions c.bytes, v.library = some (ascii "libc.so.6") →
      ∃ w ∈ versions c.bytes, w.library = v.library ∧ w.version.2 = ascii "GLIBC_ABI_DT_RELR" := by
  have same := linked_versions h.mappable h.read close
  have libraries := h.version_libraries ok close
  unfold Case.versioned at ok
  simp only [Bool.and_eq_true,linked_tag h.read] at ok
  intro relr v mem lib
  have there := (libraries v mem _ lib).1
  have ok := ok.1.2
  simp only [Bool.or_eq_true,Option.isNone_iff_eq_none,Bool.not_eq_true',List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (none_ | no) | ⟨⟨w,l,n⟩,mem,rfl,rfl⟩
  · rw [none_] at relr; cases relr
  · rw [show (c.strings 1).contains (some (letters "libc.so.6")) = true from List.contains_iff_mem.mpr there] at no; cases no
  · obtain ⟨a,ma,q,mq,_,l,n⟩ := (same.needed _ _ _).mp mem
    refine ⟨⟨numberAt c.bytes (q+6) 2 % 2^15,(numberAt c.bytes q 4,string c.bytes (numberAt c.bytes (q+8) 4)),some (string c.bytes (numberAt c.bytes (a+4) 4)),
      numberAt c.bytes (q+4) 2⟩,?_,?_,?_⟩
    · unfold versions
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨q,mq,rfl⟩⟩)
    · rw [lib,← l]; rfl
    · exact n.symm

/-- Some library of the link defines the name, with this version if there is one, and else so that a request without a version finds it. -/
theorem provided_from {n : Name} {w : Option (List Nat × List Nat)} (ok : c.provided.contains (n,w) = true) :
    ∃ l ∈ c.link.source.libraries, ∃ y ∈ l.symbols, y.defined = true ∧ letters y.name = n ∧ (∀ v ∈ w, y.version.map (fun u => (letters l.soname,letters u)) = some v) ∧
      (w = none → y.hidden = false) := by
  unfold Case.provided at ok
  let Known := fun (s : Std.HashSet (List Nat × Option (List Nat × List Nat))) => ∀ q, s.contains q = true → ∃ l ∈ c.link.source.libraries, ∃ y ∈ l.symbols,
    y.defined = true ∧ letters y.name = q.1 ∧ (∀ v ∈ q.2, y.version.map (fun u => (letters l.soname,letters u)) = some v) ∧ (q.2 = none → y.hidden = false)
  suffices Known (c.link.source.libraries.foldl (init := {}) fun all l => l.symbols.foldl (init := all) fun all y =>
      if !y.defined then all else
        let all := if y.hidden then all else all.insert (letters y.name,none)
        y.version.elim all fun v => all.insert (letters y.name,some (letters l.soname,letters v))) from this _ ok
  rw [← Array.foldl_toList]
  refine List.foldlRecOn (motive := Known) _ _ (fun q no => by simp at no) fun all known l ml => ?_
  rw [← Array.foldl_toList]
  refine List.foldlRecOn (motive := Known) _ _ known fun all known y my => ?_
  have ml := Array.mem_toList_iff.mp ml
  have my := Array.mem_toList_iff.mp my
  split
  · exact known
  · rename_i defined
    have defined : y.defined = true := by simpa using defined
    intro q mem
    have plain : (if y.hidden then all else all.insert (letters y.name,none)).contains q = true → ∃ l ∈ c.link.source.libraries, ∃ y ∈ l.symbols,
        y.defined = true ∧ letters y.name = q.1 ∧ (∀ v ∈ q.2, y.version.map (fun u => (letters l.soname,letters u)) = some v) ∧ (q.2 = none → y.hidden = false) := by
      intro mem
      split at mem
      · exact known q mem
      rename_i open_
      rw [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq] at mem
      rcases mem with rfl | mem
      · exact ⟨l,ml,y,my,defined,rfl,by simp,fun _ => by simpa using open_⟩
      · exact known q mem
    cases version : y.version with
    | none => simp only [version,Option.elim] at mem; exact plain mem
    | some v =>
      simp only [version,Option.elim] at mem
      rw [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq] at mem
      rcases mem with rfl | mem
      · exact ⟨l,ml,y,my,defined,rfl,by simp [version]⟩
      · exact plain mem

/-- An object insists on the name, which leads to this version. -/
def Firm (c : Case) (w : Option (List Nat × List Nat)) (n : String) : Prop := ∃ k ∈ c.link.source.index[n]?, c.link.source.globals[k]!.firm = true ∧ c.version k = w

private theorem rows_asked {es : List SystemLink.Entry} {e : SystemLink.Entry} (mem : e ∈ es) :
    (es.foldl (fun s e => s.insert e.row) (∅ : Std.HashSet Nat)).contains e.row = true := by
  have : ∀ (es : List SystemLink.Entry) (s : Std.HashSet Nat), (s.contains e.row = true ∨ e ∈ es) → (es.foldl (fun s e => s.insert e.row) s).contains e.row = true := by
    intro es
    induction es with
    | nil => intro s h; simpa using h
    | cons f es ih =>
      intro s h
      refine ih _ ?_
      rcases h with h | h
      · exact .inl (by simp [h])
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (by simp)
        · exact .inr h
  exact this es _ (.inr mem)

/-- The rows that the loader needs at the start, as `Case.requests` lists them, leave out late calls only. -/
private theorem rows_late {late : SystemLink.Entry → Prop} [DecidablePred late] {es : List SystemLink.Entry} {e : SystemLink.Entry} (mem : e ∈ es)
    (no : (es.foldl (fun s e => if late e then s else s.insert e.row) (∅ : Std.HashSet Nat)).contains e.row = false) : late e := by
  by_cases h : late e
  · exact h
  · exfalso
    have : ∀ (es : List SystemLink.Entry) (s : Std.HashSet Nat), (s.contains e.row = true ∨ e ∈ es) →
        (es.foldl (fun s e => if late e then s else s.insert e.row) s).contains e.row = true := by
      intro es
      induction es with
      | nil => intro s h; simpa using h
      | cons x es ih =>
        intro s known
        refine ih _ ?_
        rcases known with known | known
        · left; dsimp only; split
          · exact known
          · simp [known]
        · rcases List.mem_cons.mp known with rfl | known
          · left; simp [h]
          · exact .inr known
    rw [this es _ (.inr mem)] at no; cases no

/-- What the loader looks for elsewhere: it insists on a name exactly if an object does. A program only insists on names that some
library has, that the linker let pass, or that a library asks for, too, if the entry is a late call. -/
theorem requested (h : Loaded c moves) (ok : c.requests = true) (loaded : c.loaded = true) {e : Fixup} (mem : e ∈ entries c.bytes) (some_ : e.symbol ≠ 0)
    (inside : e.symbol < c.places.count) (open_ : (nameRow c.bytes e.symbol).place = 0) :
    ∃ s, c.view.symbol c.bytes e.symbol = some s ∧ s.name = (nameRow c.bytes e.symbol).name ∧
      let firm := ∃ n ∈ ofLetters s.name :: s.version.toList.map (fun v => ofLetters s.name++"@"++ofLetters v.2), Firm c s.version n
      ((nameRow c.bytes e.symbol).bind = 2 ∧ ¬firm ∨ (nameRow c.bytes e.symbol).bind ≠ 2 ∧ firm ∧ (c.shared = true ∧ c.options.defs = false ∧ s.version = none ∧ 64 ∉ s.name ∨
        s.version = none ∧ (∃ k ∈ c.link.source.index[ofLetters s.name]?, c.link.source.globals[k]!.excused = true ∨
          c.link.source.globals[k]!.wanted = true ∧ (nameRow c.bytes e.symbol).value = 0 ∧ c.view.machine.request e.kind = some .jump ∧ c.view.eager = false) ∨
        c.provided.contains (s.name,s.version) = true)) ∧ (nameRow c.bytes e.symbol).visibility = 0 ∧ ((nameRow c.bytes e.symbol).bind = 1 ∨ (nameRow c.bytes e.symbol).bind = 2) := by
  obtain ⟨f,mf,rfl⟩ := h.entry_of mem
  simp only [asFixup] at some_ inside open_ ⊢
  unfold Case.requests at ok
  simp only [loaded,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
  have ok := List.all_eq_true.mp ok.2 (f.row-1) (List.mem_range.mpr (by omega))
  simp only [show f.row-1+1 = f.row by omega] at ok
  cases at_ : c.view.symbol c.bytes f.row with
  | none => simp [at_] at ok
  | some s =>
    cases attributes : c.view.attributes c.bytes f.row with
    | none => simp [at_,attributes] at ok
    | some a =>
      obtain ⟨info,other,size⟩ := a
      obtain ⟨bind,_,seen,_⟩ := linked_attributes h.mappable h.read attributes
      have row_ : s.name = (nameRow c.bytes f.row).name ∧ (s.defined = true ↔ (nameRow c.bytes f.row).place ≠ 0) ∧ s.value = (nameRow c.bytes f.row).value := by
        have := linked_symbol h.mappable h.read at_
        cases tag6 : tag c.bytes 0x6ffffff0 with
        | none => have := this.2 tag6; exact ⟨this.1,this.2.1,this.2.2.1⟩
        | some _ => obtain ⟨_,r⟩ := this.1 (by rw [tag6]; rfl); exact ⟨r.name,r.defined,r.value⟩
      have away : s.defined = false := by
        cases d : s.defined with
        | false => rfl
        | true => exact absurd open_ (row_.2.1.mp d)
      refine ⟨s,rfl,row_.1,?_⟩
      simp only [at_,attributes,away,Bool.false_eq_true,ite_false,rows_asked mf,Bool.not_true,Bool.and_eq_true] at ok
      have ok := ok.2
      rw [bind,seen]
      have firm : ((ofLetters s.name :: s.version.toList.map fun (_,v) => ofLetters s.name ++ "@" ++ ofLetters v).any fun n =>
          (c.link.source.index[n]?).any fun k => c.link.source.globals[k]!.firm && c.version k == s.version) = true ↔
          ∃ n ∈ ofLetters s.name :: s.version.toList.map (fun v => ofLetters s.name++"@"++ofLetters v.2), Firm c s.version n := by
        simp only [List.any_eq_true,Option.any_eq_true,Firm,Bool.and_eq_true,beq_iff_eq]
        rfl
      by_cases strong : ∃ n ∈ ofLetters s.name :: s.version.toList.map (fun v => ofLetters s.name++"@"++ofLetters v.2), Firm c s.version n
      · rw [firm.mpr strong] at ok
        simp only [Bool.bne_true,Bool.not_eq_true',beq_eq_false_iff_ne,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,Option.isNone_iff_eq_none,
          List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Bool.and_eq_true] at ok
        refine ⟨.inr ⟨ok.1.2,strong,?_⟩,ok.1.1.2,ok.1.1.1⟩
        rcases ok.2 with ((two | excused) | given) | shared
        · exact absurd two ok.1.2
        · obtain ⟨none_,k,at_k,why⟩ := excused
          refine .inr (.inl ⟨none_,k,at_k,why.imp_right fun ⟨⟨wants,zero⟩,no⟩ => ⟨wants,row_.2.2.symm.trans zero,?_⟩⟩)
          exact rows_late mf no
        · exact .inr (.inr given)
        · exact .inl (by simpa [and_assoc] using shared)
      · rw [Bool.eq_false_iff.mpr fun yes => strong (firm.mp yes)] at ok
        simp only [Bool.bne_false,beq_iff_eq,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ok
        exact ⟨.inl ⟨ok.1.2,strong⟩,ok.1.1.2,ok.1.1.1⟩

end Loaded
end Short
