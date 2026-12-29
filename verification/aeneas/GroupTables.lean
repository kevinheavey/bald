import GroupFill
import GroupList

/-! `comdat_tables` and the section groups of the object that the parser
returns. They are the groups that the reference reads. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open bald_elf_abi (Sym)
open bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ] {τ : Type} [bald_output_apply_types.Foreign τ]

omit [bald_output_apply_types.Foreign τ] in
/-- `group` returns the first part of what `read_group` returns. -/
theorem group_read {o : Object (σ := σ)} {n p kept g} (h : group (σ := σ) o n p kept = ok (.Ok g)) :
    ∃ row, read_group o n p kept = ok (.Ok (g,row)) := by
  unfold group at h
  peel h with r run
  pass h with v e
  subst e
  obtain ⟨g',row⟩ := v
  cases same h
  exact ⟨row,run⟩

/-- The loop reads group `i` from place `i`. -/
theorem listed_ok {o : Object (σ := σ)} {ps : alloc.vec.Vec Place} {kept : Slice Std.U32} {gs copy_}
    (h : bald_input_storage.LinkStorage.try_fill (σ := σ) copy_
      comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError o.storage (alloc.vec.Vec.len ps) (o,ps,kept) = ok (.Ok gs)) :
    List.Forall₂ (fun p g => ∃ n row, ps.val[Std.UScalar.val n]? = some p ∧ read_group o n p kept = ok (.Ok (g,row))) ps.val gs.val := by
  obtain ⟨len,made⟩ := filled (fun i r g call => by
    simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
    peel call with p at_
    peel call with r run
    cases same call
    rfl) h
  refine List.forall₂_iff_get.mpr ⟨by rw [len]; simp,fun i lt rt => ?_⟩
  obtain ⟨n,is,call⟩ := made i _ (List.getElem?_eq_getElem rt)
  simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
  peel call with p at_
  peel call with r run
  obtain ⟨rfl,_⟩ := Prod.mk.inj (same call)
  obtain ⟨row,run⟩ := group_read run
  have place : ps.val[i]? = some p := by
    simp only [alloc.vec.Vec.index] at at_
    have := at_ok at_
    rw [is] at this
    rwa [alloc.vec.Vec.val]
  have first := place
  rw [List.getElem?_eq_getElem lt] at place
  simp only [List.get_eq_getElem,Option.some.inj place]
  exact ⟨n,row,by rw [is]; exact first,run⟩

/-- For each group that is kept, the cache has no row, or the one that the parser computes without the cache. -/
def AllCached (o : Object (σ := σ)) (ids : Slice SectionId) : Prop :=
  ∀ (n : Std.Usize) id x, (wanted o.headers.sections.val false ids.val)[n.val]? = some id →
    o.headers.sections.val[id.val]? = some x → Cached o n (UScalar.cast .Usize x.sh_info)

/-- Each group of the tables is one that was read, unless there is none. -/
theorem comdats_read_any {o : Object (σ := σ)} {ids : Slice SectionId} {record ct}
    (h : comdat_tables o ids record = ok (.Ok ct)) :
    (ids.val = [] ∧ ct.groups.val = []) ∨ ∃ lld ps words kept, bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok lld ∧ places (σ := σ) o.headers ids lld = ok (ps,words) ∧
      copies (σ := σ) o.storage o.headers (alloc.vec.Vec.deref ps) words = ok kept ∧
      List.Forall₂ (fun p g => ∃ n row, ps.val[Std.UScalar.val n]? = some p ∧ read_group o n p kept = ok (.Ok (g,row))) ps.val ct.groups.val := by
  unfold comdat_tables at h
  peel h with b none_
  obtain ⟨yes,h⟩ | ⟨_,h⟩ := tested h
  · refine .inl ⟨?_,?_⟩
    · have := same none_
      rw [← this] at yes
      simpa using yes
    · peel h with s e
      peel h with s1 e1
      peel h with s2 e2
      cases same h
      rw [← same e]
      simp [Std.Array.empty]
  · peel h with lld flag
    peel h with r listed
    obtain ⟨ps,words⟩ := r
    peel h with kept copied
    peel h with r run
    pass h with gs e
    subst e
    have done_ : ct.groups = gs := by
      obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
      · peel h with r _r
        pass h with rows e
        peel h with r _r
        cases same h
        rfl
      · peel h with r _r
        peel h with r _r
        cases same h
        rfl
    exact .inr ⟨lld,ps,words,kept,flag,listed,copied,by rw [done_]; exact listed_ok run⟩

/-- The same in GNU mode, where the list has no group without a word. -/
theorem comdats_read {o : Object (σ := σ)} {ids : Slice SectionId} {record ct}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok false)
    (h : comdat_tables o ids record = ok (.Ok ct)) :
    (ids.val = [] ∧ ct.groups.val = []) ∨ ∃ ps words kept, places (σ := σ) o.headers ids false = ok (ps,words) ∧
      copies (σ := σ) o.storage o.headers (alloc.vec.Vec.deref ps) words = ok kept ∧
      List.Forall₂ (fun p g => ∃ n row, ps.val[Std.UScalar.val n]? = some p ∧ read_group o n p kept = ok (.Ok (g,row))) ps.val ct.groups.val := by
  refine (comdats_read_any h).imp id fun ⟨lld,ps,words,kept,flag,rest⟩ => ?_
  cases same (flag.symm.trans gnu)
  exact ⟨ps,words,kept,rest⟩

/-- The groups that `comdat_tables` returns are those of the reference, in the same order. -/
theorem comdats_same {look : BaldStage.Lookup} {d : Slice Std.U8} {hs f scan t} {a : bald_input_types.ObjectFile (σ := σ)}
    {u : BaldStage.Parsed τ} {o : Object (σ := σ)} (layouts : Layouts σ) (ids_ : Ids σ) (law : Names look o.keys) (ob : ObjectOf d hs scan t a)
    (same_ : Carried a u.file) (reads : BaldStage.ReadsTables u (bytes d.val) f) (small : d.val.length < 4294967296) (feeds : Feeds o d a t)
    {ids : Slice SectionId} {record ct} (cached : AllCached o ids)
    (walked : ids.val = scan.groups.val)
    (roomy : ids.val.length * d.val.length ≤ Std.Usize.max)
    (h : comdat_tables o ids record = ok (.Ok ct)) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (ct.groups.val.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  obtain ⟨empty,none'⟩ | ⟨_,ps,words,kept,_,listed,copied,each_⟩ := comdats_read_any h
  · have found := found_of ob (LinkObjects.tables reads.read) small
    rw [← walked,empty] at found
    have none_ : f.sections.toList.filter (fun s => s.kind == 17 && decide (4 ≤ s.size)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s mem yes
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      have : i ∈ (List.range f.sections.toList.length).filter fun i => (f.sections.toList[i]?).any (·.kind == 17) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr lt,by
          rw [List.getElem?_eq_getElem lt]
          simp only [Bool.and_eq_true] at yes
          simpa using yes.1⟩
      rw [← found] at this
      simp at this
    rw [none_,none']
    exact .nil
  · exact groups_same layouts ids_ law ob same_ reads small feeds walked roomy listed copied
      cached each_

/-- The parser reads the groups of the object `a` from these tables. -/
structure Tabled (o : Object (σ := σ)) (keys : bald_input_name.NameHashKeys) (d : Slice Std.U8) (t : bald_input_parse_tables.SymbolTables)
    (a : bald_input_types.ObjectFile (σ := σ)) (globals : Slice bald_input_facts.member.GsymMeta) : Prop where
  keys : o.keys = keys
  data : o.headers.data = d
  sections : o.headers.sections = a.sections
  shstrtab : o.headers.shstrtab = a.shstrtab
  symbols : o.symbols = t
  globals : o.globals = globals

/-- The rows `c` are right for a file with the bytes `d`: each has the hash of the name that the parser reads there. It says nothing about a file that the
reference doesn't read. -/
structure Fit (σ : Type) [Foreign σ] [Calls σ] (keys : bald_input_name.NameHashKeys) (d : Slice Std.U8) (c : bald_input_cache_format.CachedTables) : Prop where
  globals : ∀ {f hs scan t} {a : bald_input_types.ObjectFile (σ := σ)}, readInfoAs 8 1 (bytes d.val) = .ok f → ObjectOf d hs scan t a →
    List.Forall₂ (fun x m => Hashed keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) c.globals.val
  signatures : ∀ {f hs scan t} {a : bald_input_types.ObjectFile (σ := σ)} {o : Object (σ := σ)}, readInfoAs 8 1 (bytes d.val) = .ok f →
    ObjectOf d hs scan t a → Tabled o keys d t a c.globals → d.val.length < 4294967296 → d.val.length * d.val.length ≤ Std.Usize.max →
    ∀ (n : Nat) m id x, c.comdat_signatures.val[n]? = some m → (wanted a.sections.val false scan.groups.val)[n]? = some id →
      a.sections.val[id.val]? = some x → Known o (UScalar.cast .Usize x.sh_info : Std.Usize).val m

/-- What the parser relies on if a relink cache has rows for the object `a`: they are right for its bytes.
`cache_holds` in CacheJoin derives this from what the cache's code does and from one assumption about files (`OneFile`). -/
def CacheHolds (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (a : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∀ {hs t r c keys}, KeysOf storage keys → hs.data = a.data → Asked options hs t r → r.tables = some c → Fit σ keys a.data c

/-- A link without a relink cache relies on nothing. -/
theorem CacheHolds.keyless {storage options} {a : bald_input_types.ObjectFile (σ := σ)} (none_ : options.cache_key = none) : CacheHolds storage options a :=
  fun _ _ asked there => by rw [asked.none none_] at there; cases there

/-- What the scan of an archive measured for a member: the hash of the name of each global. -/
def ScanHolds (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (a : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∀ keys m, KeysOf storage keys → options.prehashed_globals = some m → m.val.length = (a.symbols.val.drop a.first_global.val).length →
    List.Forall₂ (fun x m => Hashed keys a.strtab (Sym.st_name x) m) (a.symbols.val.drop a.first_global.val) m.val

/-- An object that comes from no archive relies on nothing either. -/
theorem ScanHolds.unscanned {storage options} {a : bald_input_types.ObjectFile (σ := σ)} (none_ : options.prehashed_globals = none) :
    ScanHolds storage options a := fun _ _ _ there => by rw [none_] at there; cases there

/-- Each global has the hash of its name, wherever the rows come from. -/
theorem rows_hashed {storage options} {d : Slice Std.U8} {f hs scan t keys lookup o record ct} {a : bald_input_types.ObjectFile (σ := σ)}
    (fit : ∀ c, lookup.tables = some c → Fit σ keys d c) (before : ScanHolds storage options a) (ob : ObjectOf d hs scan t a)
    (metas : Metas keys t lookup options.prehashed_globals a.gsym_meta) (g : GroupsOf storage d scan t keys lookup a o record ct)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (fun x m => Hashed keys t.strtab (Sym.st_name x) m) (t.symbols.val.drop t.first_global.val) a.gsym_meta.val := by
  cases metas with
  | cached there eq => rw [eq]; exact (fit _ there).globals ok ob
  | scanned _ there len =>
    have := before keys _ g.hashing there (by rw [ob.symbols,ob.first_global]; exact len)
    rwa [ob.symbols,ob.first_global,ob.strtab] at this
  | fresh _ rows => exact rows

/-- The rows that the group reader takes from a cache are right if the cache's rows are. -/
theorem groups_cached {storage} {options : ParseOptions (σ := σ)} {d : Slice Std.U8} {f hs scan t keys lookup o record ct} {a : bald_input_types.ObjectFile (σ := σ)}
    (fit : ∀ c, lookup.tables = some c → Fit σ keys d c) (ob : ObjectOf d hs scan t a)
    (metas : Metas keys t lookup options.prehashed_globals a.gsym_meta) (g : GroupsOf storage d scan t keys lookup a o record ct)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) (small : d.val.length < 4294967296) (roomy : d.val.length * d.val.length ≤ Std.Usize.max) :
    AllCached o (alloc.vec.Vec.deref scan.groups) := by
  have plain : (alloc.vec.Vec.deref scan.groups).val = scan.groups.val := by simp [alloc.vec.Vec.deref]
  have known := g.cached
  unfold cached_signatures at known
  cases tables : lookup.tables with
  | none =>
    rw [tables] at known
    have none_ : o.cached = none := (same known).symm
    intro _ _ _ _ _ c _ some_
    rw [none_] at some_
    cases some_
  | some c =>
    rw [tables] at known
    simp only [core.option.Option.map,cached_signatures.closure.Insts.CoreOpsFunctionFnOnceTupleCachedTablesShared1SliceGsymMeta.call_once] at known
    peel known with rows e
    cases same e
    have some_ : o.cached = some c.comdat_signatures := (same known).symm
    have fit := fit c tables
    have globals : a.gsym_meta = c.globals := by
      cases metas with
      | cached there eq => rw [tables] at there; cases there; exact eq
      | scanned none_ => rw [tables] at none_; cases none_
      | fresh which rows =>
        have none_ := which.resolve_left (by rw [tables]; simp)
        have kept := fit.globals ok ob
        rw [none_] at rows kept
        have left := List.forall₂_nil_left_iff.mp rows
        have right := List.forall₂_nil_left_iff.mp kept
        exact Slice.ext _ _ (left.trans right.symm)
    intro n id x nth at_ c' m some' get
    rw [some_] at some'
    cases some'
    rw [g.sections,plain] at nth
    rw [g.sections] at at_
    exact fit.signatures ok ob ⟨g.keys,g.data,g.sections,g.shstrtab,g.symbols,g.globals.trans globals⟩ small roomy _ _ _ _ get nth at_

/-- The cache's rows for this object are right. -/
theorem CacheHolds.fit {storage options} {d : Slice Std.U8} {hs scan t keys lookup o record ct} {a : bald_input_types.ObjectFile (σ := σ)}
    (cache : CacheHolds storage options a) (ob : ObjectOf d hs scan t a) (g : GroupsOf storage d scan t keys lookup a o record ct)
    (looked : Asked options o.headers t lookup) (c) (there : lookup.tables = some c) : Fit σ keys d c := by
  have := cache g.hashing (g.data.trans ob.data.symm) looked there
  rwa [ob.data] at this

/-- Bald keeps the section groups that the reference reads, with its names and in its order. In LLD mode this is about objects without
versions in their names, as in `object_file_reads_any`. -/
theorem object_file_groups_any {look : BaldStage.Lookup} (layouts : Layouts σ) (ids_ : Ids σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (mode : options.lld = true → a.versioned_globals = false)
    (law : ∀ keys, KeysOf (σ := σ) storage keys → Names look keys)
    (cache : CacheHolds storage options a) (before : ScanHolds storage options a)
    (small : d.val.length < 4294967296) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (a.comdat_groups.val.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,metas,g,looked,_⟩ := object_stores_any layouts mode run ok
  have reads := reads_of ob same_ ok
  have fit := cache.fit ob g looked
  have rows := rows_hashed fit before ob metas g ok
  rw [g.groups]
  have found : scan.groups.val.map (·.val) = (List.range a.sections.val.length).filter fun i => (a.sections.val[i]?).any (·.sh_type.val == 17) :=
    ob.seen.groups (by
      rw [← ob.repaired.length_eq]
      have := ob.headers.sections.fits
      omega)
  have fits : scan.groups.val.length ≤ d.val.length := by
    rw [← List.length_map (·.val),found]
    have := ob.headers.sections.fits
    have := ob.repaired.length_eq
    refine Nat.le_trans ((List.length_filter_le _ _).trans (by simp)) (?_ : a.sections.val.length ≤ _)
    omega
  have plain : (alloc.vec.Vec.deref scan.groups).val = scan.groups.val := by simp [alloc.vec.Vec.deref]
  refine comdats_same layouts ids_ (law _ (by rw [g.keys]; exact g.hashing)) ob same_ reads small ⟨g.data,g.sections,g.shstrtab,g.symbols,?_⟩ ?_
    plain (Nat.le_trans (Nat.mul_le_mul_right _ (by rw [plain]; exact fits)) roomy) g.run
  · rw [g.keys,g.globals]
    exact rows
  · exact groups_cached fit ob metas g ok small roomy

/-- Bald keeps the section groups that the reference reads, with its names and in its order, with any options except lld's. -/
theorem object_file_groups {look : BaldStage.Lookup} (layouts : Layouts σ) (ids_ : Ids σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} {u : BaldStage.Parsed τ} (gnu : options.lld = false)
    (law : ∀ keys, KeysOf (σ := σ) storage keys → Names look keys)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (cache : CacheHolds storage options a) (before : ScanHolds storage options a)
    (small : d.val.length < 4294967296) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (same_ : Carried a u.file)
    (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    List.Forall₂ (BaldStage.SameGroup look (bytes d.val) f) (a.comdat_groups.val.map groupRow)
      (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) :=
  have _ := gnu_
  object_file_groups_any layouts ids_ (fun yes => by rw [gnu] at yes; cases yes) law cache before small roomy run same_ ok

#print axioms object_file_groups
#print axioms object_file_groups_any
end bald_input_parse
