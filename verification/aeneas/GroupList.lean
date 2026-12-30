import GroupCopies

/-! All section groups of an object. The parser reads the groups that `places`
lists, with their words from the file or from `copies`. They are the groups of
the reference, in the same order. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The words that `read_group` sees are those of the section. -/
theorem words_of (layouts : Layouts σ) {o : Object (σ := σ)} {lld ids} {ps : Slice Place} {words : Std.Usize} {kept : Slice Std.U32}
    (fits : ∀ x ∈ o.headers.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ o.headers.data.val.length)
    (groups : ∀ id ∈ ids, ∀ x, o.headers.sections.val[id.val]? = some x → x.sh_type.val = 17)
    (placed : Listing o.headers.data.val o.headers.sections.val lld ids ps.val words.val)
    (copied : copies (σ := σ) o.storage o.headers ps words = ok kept) {p x w} (mem : p ∈ ps.val)
    (here : o.headers.sections.val[p.section.val]? = some x) (h : group_words o x p kept = ok (.Ok w)) : Words o.headers.data x w := by
  obtain ⟨size,right⟩ := copies_ok fits groups placed copied
  have chosen : p.section ∈ ids := by
    have : p.section ∈ ps.val.map (·.section) := List.mem_map_of_mem mem
    rw [placed.sections] at this
    exact (List.mem_filter.mp this).1
  refine words_ok layouts (fits x (List.mem_of_getElem? here) (groups _ chosen x here)) (fun start e => ?_) (fun start e stop w total cut => ?_) h
  · obtain ⟨x',here',_,top,_⟩ := right p mem start e
    cases here.symm.trans here'
    omega
  · obtain ⟨x',here',inside,top,each_⟩ := right p mem start e
    cases here.symm.trans here'
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
    split at cut
    case isFalse => simp at cut
    have shape : w.val = (kept.val.take stop.val).drop start.val := by
      rw [← same cut]
      simp [List.slice,List.drop_take]
    have length : w.val.length = x.sh_size.val/4 := by
      rw [shape,List.length_drop,List.length_take]; omega
    refine ⟨length,⟨by rw [length]; exact inside,fun i v get => ?_⟩⟩
    have lt : i < x.sh_size.val/4 := by rw [← length]; exact (List.getElem?_eq_some_iff.mp get).1
    obtain ⟨v',there,is⟩ := each_ i lt
    rw [shape,List.getElem?_drop,List.getElem?_take,ite_eq_left (by omega),there] at get
    cases get
    exact is

/-- The positions of the elements that pass a test, beside those elements. -/
theorem positions {T : Type} (q : T → Bool) (l : List T) :
    List.Forall₂ (fun i x => l[i]? = some x) ((List.range l.length).filter fun i => (l[i]?).any q) (l.filter q) := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l x ih =>
    have low : ((List.range l.length).filter fun i => ((l ++ [x])[i]?).any q) = (List.range l.length).filter fun i => (l[i]?).any q :=
      List.filter_congr fun i mem => by rw [List.getElem?_append_left (List.mem_range.mp mem)]
    rw [List.length_append,List.length_singleton,List.range_succ,List.filter_append,List.filter_append,low]
    have old : List.Forall₂ (fun i y => (l ++ [x])[i]? = some y) ((List.range l.length).filter fun i => (l[i]?).any q) (l.filter q) :=
      ih.imp fun i y get => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]; exact get
    refine List.rel_append old ?_
    by_cases yes : q x <;> simp [yes]

omit [Calls σ] in
/-- The walk over the sections lists those that the reference takes for groups. -/
theorem found_of {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)} (ob : ObjectOf d hs scan t a)
    (tables : LinkObjects.Tables (bytes d.val) f) (small : d.val.length < 4294967296) :
    scan.groups.val.map (·.val) = (List.range f.sections.toList.length).filter fun i => (f.sections.toList[i]?).any (·.kind == 17) := by
  have count : a.sections.val.length = f.sections.toList.length := by
    rw [← ob.repaired.length_eq,(rows_agree ob.headers tables).1,Array.length_toList]
  rw [ob.seen.groups (by
    rw [← ob.repaired.length_eq]
    have := ob.headers.sections.fits
    omega),count]
  refine List.filter_congr fun i mem => ?_
  have lt : i < a.sections.val.length := by rw [count]; exact List.mem_range.mp mem
  obtain ⟨x,s,r,there,_,row⟩ := section_read ob tables (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem lt,Array.getElem?_toList,there]
  simp only [Option.any_some]
  rw [(same_kind r).2.1,row.kind]

omit [Calls σ] in
/-- Bald's header and the section of the reference with the same number agree, so each group section lies in the file and each listed section is a group. -/
theorem group_headers {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)} (ob : ObjectOf d hs scan t a)
    (ok : Relr.Elf.Objects.readInfoAs 8 1 (bytes d.val) = .ok f) (small : d.val.length < 4294967296) :
    (∀ x ∈ a.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ d.val.length) ∧
    ∀ id ∈ scan.groups.val, ∀ x, a.sections.val[id.val]? = some x → x.sh_type.val = 17 := by
  have tables := LinkObjects.tables ok
  obtain ⟨_,_,inside⟩ := header_of ok
  have found := found_of ob tables small
  have pair {i : Nat} {x} (get : a.sections.val[i]? = some x) :
      ∃ s, f.sections.toList[i]? = some s ∧ x.sh_type.val = s.kind ∧ x.sh_size.val = s.size := by
    obtain ⟨x0,s,r,there,_,row⟩ := section_read ob tables get
    obtain ⟨_,kind,_,_,size,_⟩ := same_kind r
    exact ⟨s,by rw [Array.getElem?_toList]; exact there,by rw [kind]; exact row.kind,by rw [size]; exact row.size⟩
  refine ⟨fun x mem kind => ?_,fun id mem x get => ?_⟩
  · obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨s,there,kind',size⟩ := pair get
    have := (inside s (List.mem_of_getElem? there)).2
    rw [bytes_size] at this
    omega
  · obtain ⟨s,there,kind,_⟩ := pair get
    have : id.val ∈ scan.groups.val.map (·.val) := List.mem_map_of_mem mem
    rw [found] at this
    have := (List.mem_filter.mp this).2
    rw [there] at this
    rw [kind]
    simpa using this

/-- If all groups are read, the list has the same ones in both modes: LLD keeps a group without a word in the list, but then refuses the object. -/
theorem listing_same (layouts : Layouts σ) (ids_ : Ids σ) {o : Object (σ := σ)} {lld ids} {ps : alloc.vec.Vec Place} {words : Std.Usize} {kept : Slice Std.U32} {gs}
    (few : o.headers.sections.val.length < 4294967296)
    (fits : ∀ x ∈ o.headers.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ o.headers.data.val.length)
    (groups : ∀ id ∈ ids, ∀ x, o.headers.sections.val[id.val]? = some x → x.sh_type.val = 17)
    (placed : Listing o.headers.data.val o.headers.sections.val lld ids ps.val words.val)
    (copied : copies (σ := σ) o.storage o.headers (alloc.vec.Vec.deref ps) words = ok kept)
    (each_ : List.Forall₂ (fun p g => ∃ n row, ps.val[Std.UScalar.val n]? = some p ∧ read_group o n p kept = ok (.Ok (g,row))) ps.val gs) :
    Listing o.headers.data.val o.headers.sections.val false ids ps.val words.val := by
  have plain : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
  refine ⟨?_,placed.spaced,placed.stored⟩
  rw [placed.sections]
  refine List.filter_congr fun id mem => ?_
  cases lld with
  | false => rfl
  | true =>
    have there : id ∈ ps.val.map (·.section) := by
      rw [placed.sections]; exact List.mem_filter.mpr ⟨mem,rfl⟩
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp there
    obtain ⟨i,lt,is⟩ := List.mem_iff_getElem.mp inside
    rw [List.forall₂_iff_get] at each_
    obtain ⟨n,row,_,run⟩ := each_.2 i lt (by rw [← each_.1]; exact lt)
    simp only [List.get_eq_getElem,is] at run
    obtain ⟨j,x,w,number_,at_,read,keep⟩ := read_group_ok ids_ few run
    rw [number_ok number_] at at_
    have words_ := words_of (ps := alloc.vec.Vec.deref ps) layouts fits groups (by rw [plain]; exact placed) copied (by rw [plain]; exact inside) at_ read
    obtain ⟨v,first,_⟩ := keep.flag
    have some_ : 0 < w.val.length := (List.getElem?_eq_some_iff.mp first).1
    have count := words_.1
    simp only [wordsIn,at_,Option.map_some,Option.getD_some,Bool.true_or,Bool.false_or]
    symm
    simp only [bne_iff_ne]
    omega

/-- Bald keeps the groups that the reference reads, in the same order, in either mode. `each_` stands for the loop of `comdat_tables`. -/
theorem groups_same {look : BaldStage.Lookup} {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} {o : Object (σ := σ)} (layouts : Layouts σ) (ids_ : Ids σ) (law : Names look o.keys) (ob : ObjectOf d hs scan t a)
    (same_ : Carried a u.file) (reads : BaldStage.ReadsTables u (bytes d.val) f) (small : d.val.length < 4294967296) (feeds : Feeds o d a t)
    {lld} {ids : Slice SectionId} {ps words kept gs}
    (walked : ids.val = scan.groups.val)
    (roomy : ids.val.length * d.val.length ≤ Std.Usize.max)
    (listed : places (σ := σ) o.headers ids lld = ok (ps,words))
    (copied : copies (σ := σ) o.storage o.headers (alloc.vec.Vec.deref ps) words = ok kept)
    (cached : ∀ (n : Std.Usize) id x, (wanted o.headers.sections.val false ids.val)[n.val]? = some id → o.headers.sections.val[id.val]? = some x →
      Cached o n (UScalar.cast .Usize x.sh_info))
    (each_ : List.Forall₂ (fun p g => ∃ n row, ps.val[Std.UScalar.val n]? = some p ∧ read_group o n p kept = ok (.Ok (g,row))) ps.val gs) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (gs.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  have tables := LinkObjects.tables reads.read
  obtain ⟨_,_,inside⟩ := header_of reads.read
  have found := found_of ob tables small
  rw [← walked] at found
  -- A header of Bald and the section of the reference with the same number.
  have pair {i : Nat} {x} (get : o.headers.sections.val[i]? = some x) :
      ∃ s, f.sections.toList[i]? = some s ∧ x.sh_type.val = s.kind ∧ x.sh_size.val = s.size := by
    rw [feeds.sections] at get
    obtain ⟨x0,s,r,there,_,row⟩ := section_read ob tables get
    obtain ⟨_,kind,_,_,size,_⟩ := same_kind r
    exact ⟨s,by rw [Array.getElem?_toList]; exact there,by rw [kind]; exact row.kind,by rw [size]; exact row.size⟩
  obtain ⟨fits,groups⟩ := group_headers ob reads.read small
  rw [← feeds.sections,← feeds.data] at fits
  rw [← walked,← feeds.sections] at groups
  have few : o.headers.sections.val.length < 4294967296 := by
    rw [feeds.sections,← ob.repaired.length_eq]
    have := ob.headers.sections.fits
    omega
  have placed := listing_same layouts ids_ few fits groups (places_ok fits groups (by rw [feeds.data]; exact roomy) listed) copied each_
  have count : o.headers.sections.val.length = f.sections.toList.length := by
    rw [feeds.sections,← ob.repaired.length_eq,(rows_agree ob.headers tables).1,Array.length_toList]
  have numbers : ps.val.map (·.section.val) =
      (List.range f.sections.toList.length).filter fun i => (f.sections.toList[i]?).any fun s => s.kind == 17 && decide (4 ≤ s.size) := by
    rw [show ps.val.map (·.section.val) = (ps.val.map (·.section)).map (·.val) by simp,placed.sections]
    unfold wanted
    have moved : (ids.val.filter fun id => false || wordsIn o.headers.sections.val id != 0).map (·.val) =
        (ids.val.map (·.val)).filter fun i => (f.sections.toList[i]?).any fun s => decide (4 ≤ s.size) := by
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun id mem => ?_)
      have : id.val ∈ ids.val.map (·.val) := List.mem_map_of_mem mem
      rw [found] at this
      have lt : id.val < o.headers.sections.val.length := by rw [count]; exact List.mem_range.mp (List.mem_filter.mp this).1
      obtain ⟨s,there,_,size⟩ := pair (List.getElem?_eq_getElem lt)
      simp only [Function.comp,there,Option.any_some,wordsIn,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some,size,Bool.false_or]
      by_cases big : 4 ≤ s.size
      · have : s.size/4 ≠ 0 := by omega
        simp [big,this]
      · have : s.size/4 = 0 := by omega
        simp [big,this]
    rw [moved,found,List.filter_filter]
    refine List.filter_congr fun i mem => ?_
    rw [List.getElem?_eq_getElem (List.mem_range.mp mem)]
    simp [Bool.and_comm]
  have beside := positions (fun s => s.kind == 17 && decide (4 ≤ s.size)) f.sections.toList
  rw [← numbers] at beside
  rw [List.forall₂_map_left_iff] at beside ⊢
  -- Join the groups with the sections through their places.
  rw [List.forall₂_iff_get] at beside each_ ⊢
  refine ⟨each_.1.symm.trans beside.1,fun i lt rt => ?_⟩
  have lt' : i < ps.val.length := by rw [each_.1]; exact lt
  obtain ⟨n,row,nth,run⟩ := each_.2 i lt' lt
  have there := beside.2 i lt' rt
  simp only [List.get_eq_getElem] at run nth there ⊢
  have mem : ps.val[i] ∈ ps.val := List.getElem_mem lt'
  obtain ⟨j,x,w,number_,at_,_⟩ := read_group_ok ids_ few run
  have j_ := number_ok number_
  refine group_same ids_ law ob same_ reads small feeds run number_ (by rw [j_,← Array.getElem?_toList]; exact there)
    (fun x get => cached n _ x (by rw [← placed.sections,List.getElem?_map,nth]; rfl) (by rw [← j_]; exact get)) fun x w get read => ?_
  rw [j_] at get
  have plain : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
  have := words_of (ps := alloc.vec.Vec.deref ps) layouts fits groups (by rw [plain]; exact placed) copied (p := ps.val[i]) (by rw [plain]; exact mem) get read
  rwa [feeds.data] at this

#print axioms groups_same
end bald_input_parse
