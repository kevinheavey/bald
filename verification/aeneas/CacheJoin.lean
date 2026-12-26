import ObjectNames

/-! Why the rows that a relink cache returns for an object are those that the parser would compute.

`kept_fit` goes through the links that wrote the cache: whatever a link recorded for a file is right for the bytes that it read, whether it hashed the names itself
or took them from the cache of the link before it. `cache_holds` adds the step to this link. It needs two things:

* `CacheAnswers`, about Bald's code between the two links. The relink catalog proves the steps one by one: an entry is only used for the same path, size, times and
  symbols (`lookup_exact` in CacheAnswer), and a cache file reads back as it was written or is refused (CacheClaims, CacheStage, ImageWritten).
* `OneFile`, about files. This one can't be proved. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf.Objects (readInfoAs)
open bald_elf_abi (Sym Shdr)
open bald_input_parse_groups
open bald_input_types (SectionId)
open bald_input_cache_format (Key CachedTables)
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ### Two runs on the same bytes -/

private theorem unique {T : Type} {n : Nat} {R : List Std.U8 → T → Prop} {d : List Std.U8} {p : Nat} {s t : List T} (one : ∀ l x y, R l x → R l y → x = y)
    (a : Table n R d p s) (b : Table n R d p t) {i : Nat} (hs : i < s.length) (ht : i < t.length) : s[i]? = t[i]? := by
  rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht]
  exact congrArg some (one _ _ _ (a.row i _ (List.getElem?_eq_getElem hs)) (b.row i _ (List.getElem?_eq_getElem ht)))

private theorem unique_all {T : Type} {n : Nat} {R : List Std.U8 → T → Prop} {d : List Std.U8} {p : Nat} {s t : List T} (one : ∀ l x y, R l x → R l y → x = y)
    (a : Table n R d p s) (b : Table n R d p t) (len : s.length = t.length) : s = t := by
  refine List.ext_getElem? fun i => ?_
  by_cases lt : i < s.length
  · exact unique one a b lt (by omega)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

private theorem sym_one (l : List Std.U8) (x y : Sym) (a : SymOf l x) (b : SymOf l y) : x = y := by
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := b
  cases x; cases y
  simp only [bald_elf_abi.Sym.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply UScalar.eq_of_val_eq <;> simp_all

private theorem shdr_one {l : List Std.U8} {x y : Shdr} (a : ShdrOf l x) (b : ShdrOf l y) : x.sh_name = y.sh_name ∧ x.sh_size = y.sh_size ∧ x.sh_info = y.sh_info :=
  ⟨UScalar.eq_of_val_eq (a.label.trans b.label.symm),UScalar.eq_of_val_eq (a.size.trans b.size.symm),UScalar.eq_of_val_eq (a.info.trans b.info.symm)⟩

private theorem strings_one {l a b : List Std.U8} {n : Nat} (len : n = 0 → l = [])
    (x : (a = l ∧ Bounded a) ∨ n = 0 ∧ a = [0#u8]) (y : (b = l ∧ Bounded b) ∨ n = 0 ∧ b = [0#u8]) : a = b := by
  rcases x with ⟨rfl,x⟩ | ⟨zero,rfl⟩ <;> rcases y with ⟨rfl,y⟩ | ⟨zero',rfl⟩
  · rfl
  · rw [len zero'] at x; simp [Bounded] at x
  · rw [len zero] at y; simp [Bounded] at y
  · rfl

/-- What two runs on the same bytes agree on. Alignments and places of copies may differ. -/
structure Twin (t t' : bald_input_parse_tables.SymbolTables) (a a' : bald_input_types.ObjectFile (σ := σ)) : Prop where
  symbols : t'.symbols = t.symbols
  rest : t.symbols.val = [] ∨ (t'.strtab = t.strtab ∧ t'.first_global = t.first_global ∧ ∀ i, i < t.symbols.val.length → t'.shndx_ext.val[i]? = t.shndx_ext.val[i]?)
  many : a'.sections.val.length = a.sections.val.length
  sections : ∀ {i : Nat} {x' x : Shdr}, a'.sections.val[i]? = some x' → a.sections.val[i]? = some x →
    x'.sh_name = x.sh_name ∧ x'.sh_size = x.sh_size ∧ x'.sh_info = x.sh_info
  shstrtab : a'.shstrtab = a.shstrtab

omit [Calls σ] in
theorem Twin.of {d : Slice Std.U8} {f hs hs' scan scan' t t'} {a a' : bald_input_types.ObjectFile (σ := σ)} (ok : readInfoAs 8 1 (bytes d.val) = .ok f)
    (ob : ObjectOf d hs scan t a) (ob' : ObjectOf d hs' scan' t' a') : Twin t t' a a' := by
  have tables := LinkObjects.tables ok
  obtain ⟨_,chosen,_⟩ := header_of ok
  have count : hs'.sections.val.length = hs.sections.val.length := ob'.headers.count.trans ob.headers.count.symm
  have names : hs'.shstrtab.val = hs.shstrtab.val := by
    have x := ob'.headers.names
    have y := ob.headers.names
    unfold NamesAt at x y
    split at x
    · rename_i zero; rw [ite_eq_left zero] at y; exact x.trans y.symm
    · rename_i zero; rw [ite_eq_right zero] at y; exact x.2.2.2.1.trans y.2.2.2.1.symm
  have many : a'.sections.val.length = a.sections.val.length := by
    rw [← ob'.repaired.length_eq,← ob.repaired.length_eq,count]
  have sections {i : Nat} {x' x : Shdr} (h' : a'.sections.val[i]? = some x') (h : a.sections.val[i]? = some x) :
      x'.sh_name = x.sh_name ∧ x'.sh_size = x.sh_size ∧ x'.sh_info = x.sh_info := by
    obtain ⟨lt',rfl⟩ := List.getElem?_eq_some_iff.mp h'
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
    have r' : i < hs'.sections.val.length := by rw [ob'.repaired.length_eq]; exact lt'
    have r : i < hs.sections.val.length := by rw [ob.repaired.length_eq]; exact lt
    have k' := same_kind ((List.forall₂_iff_get.mp ob'.repaired).2 i r' lt')
    have k := same_kind ((List.forall₂_iff_get.mp ob.repaired).2 i r lt)
    simp only [List.get_eq_getElem] at k k'
    obtain ⟨h1,h2,h3⟩ := shdr_one (ob'.headers.sections.row i _ (List.getElem?_eq_getElem r')) (ob.headers.sections.row i _ (List.getElem?_eq_getElem r))
    exact ⟨k'.1.trans (h1.trans k.1.symm),k'.2.2.2.2.1.trans (h2.trans k.2.2.2.2.1.symm),k'.2.2.2.2.2.2.1.trans (h3.trans k.2.2.2.2.2.2.1.symm)⟩
  suffices h : t'.symbols = t.symbols ∧ (t.symbols.val = [] ∨ (t'.strtab = t.strtab ∧ t'.first_global = t.first_global ∧
      ∀ i, i < t.symbols.val.length → t'.shndx_ext.val[i]? = t.shndx_ext.val[i]?)) from
    ⟨h.1,h.2,many,sections,by rw [ob'.shstrtab,ob.shstrtab]; exact Slice.ext _ _ names⟩
  rcases chosen with ⟨st,only_,index,extra,more⟩ | ⟨free,_,_⟩
  · obtain ⟨_,_,raw,p⟩ := paired ob tables only_ index more
    obtain ⟨_,_,raw',p'⟩ := paired ob' tables only_ index more
    have same_ : raw' = raw := unique_all sym_one p'.rows p.rows (p'.many.trans p.many.symm)
    have symbols : t'.symbols = t.symbols := by
      refine Slice.ext _ _ ?_
      rw [← ob'.symbols,← ob.symbols,p'.symbols,p.symbols,same_]
    refine ⟨symbols,.inr ⟨?_,?_,?_⟩⟩
    · obtain ⟨s,at_,_,x⟩ := p.strings
      obtain ⟨s',at',_,y⟩ := p'.strings
      cases at_.symm.trans at'
      rw [← ob'.strtab,← ob.strtab]
      exact Slice.ext _ _ (strings_one (fun zero => by rw [zero]; simp [Stub.field]) y x)
    · rw [← ob'.first_global,← ob.first_global]
      exact UScalar.eq_of_val_eq (p'.first.trans p.first.symm)
    · intro i lt
      cases extra with
      | some w =>
        obtain ⟨le,rows⟩ := p.extended w rfl
        obtain ⟨le',rows'⟩ := p'.extended w rfl
        rw [← ob.symbols,p.symbols,List.length_map] at lt
        rw [← ob'.shndx_ext,← ob.shndx_ext]
        exact unique (fun _ x y h k => UScalar.eq_of_val_eq (h.trans k.symm)) rows' rows (by rw [same_] at le'; omega) (by omega)
      | none =>
        have bare {hs scan t} {a : bald_input_types.ObjectFile (σ := σ)} (ob : ObjectOf d hs scan t a) : t.shndx_ext.val = [] := by
          have none_ : scan.shndx_ext = none := by
            cases e : scan.shndx_ext with
            | none => rfl
            | some q =>
              obtain ⟨j,n⟩ := q
              obtain ⟨_,z,there,kz,_⟩ := ob.seen.extra _ _ e
              obtain ⟨_,s,r,get,_,row⟩ := section_read ob tables there
              have : s ∈ f.sections.toList.filter (·.kind == 18) := by
                refine List.mem_filter.mpr ⟨List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact get),?_⟩
                rw [(same_kind r).2.1,row.kind] at kz
                simp [kz]
              rw [no_extra more] at this
              cases this
          cases e : scan.symtab with
          | none => exact (ob.tables.none_ e).2
          | some i =>
            obtain ⟨_,_,_,_,_,_,no,_⟩ := ob.tables.some_ i e
            exact no none_
        rw [bare ob,bare ob']
  · have empty {hs scan t} {a : bald_input_types.ObjectFile (σ := σ)} (ob : ObjectOf d hs scan t a) : t.symbols.val = [] := by
      refine (ob.tables.none_ ?_).1
      cases e : scan.symtab with
      | none => rfl
      | some i =>
        obtain ⟨_,y,here,ky⟩ := ob.seen.table i e
        obtain ⟨x,s,r,get,_,row⟩ := section_read ob tables here
        have := List.all_eq_true.mp free s (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact get))
        rw [(same_kind r).2.1,row.kind] at ky
        simp [Relr.Elf.Objects.symbolIndependent,ky] at this
    exact ⟨Slice.ext _ _ ((empty ob').trans (empty ob).symm),.inl (empty ob)⟩

omit [Calls σ] in
/-- The hash of a group's name that one run finds is the one that the other finds. -/
theorem Twin.known {t t'} {a a' : bald_input_types.ObjectFile (σ := σ)} (w : Twin t t' a a') {o o' : Object (σ := σ)} {keys d d' g}
    (x : Tabled o keys d t a g) (y : Tabled o' keys d' t' a' g) {i : Nat} {m} (k : Known o' i m) : Known o i m := by
  obtain ⟨s,at_,inside,which⟩ := k
  rw [y.symbols] at at_ inside which
  rw [w.symbols] at at_
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨names,first,extra⟩ := w.rest.resolve_left fun e => by rw [e] at lt; cases lt
  have same_ (q : Shdr → Prop) (r : Shdr → Prop) (l : ∀ {j : Nat} {u v : Shdr}, a'.sections.val[j]? = some u → a.sections.val[j]? = some v → q u → r v) :
      (∃ y, Named o' i s y ∧ q y) → ∃ y, Named o i s y ∧ r y := by
    rintro ⟨u,⟨kind,zero,k,e,there⟩,qu⟩
    rw [y.symbols] at zero e
    rw [y.sections] at there
    have ltk : k < a.sections.val.length := by rw [← w.many]; exact (List.getElem?_eq_some_iff.mp there).1
    have here := List.getElem?_eq_getElem ltk
    refine ⟨_,⟨kind,?_,k,?_,?_⟩,l there here qu⟩
    · rw [x.symbols,← names]; exact zero
    · rw [x.symbols,← extra i lt]; exact e
    · rw [x.sections]; exact here
  refine ⟨s,by rw [x.symbols]; exact at_,by rw [x.symbols,← names]; exact inside,?_⟩
  rw [x.symbols]
  rcases which with ⟨le,g',known⟩ | named | ⟨no,hash⟩
  · refine .inl ⟨by rw [← first]; exact le,g',?_⟩
    rw [x.globals,← first,← y.globals]
    exact known
  · refine .inr (.inl (same_ _ _ (fun {j u v} at' at_ h => ?_) named))
    rw [x.keys,x.shstrtab,← w.shstrtab,← (w.sections at' at_).1,← y.keys,← y.shstrtab]
    exact h
  · refine .inr (.inr ⟨fun ⟨v,⟨kind,zero,k,e,there⟩⟩ => no ?_,by rw [x.keys,← names,← y.keys]; exact hash⟩)
    rw [x.symbols] at zero e
    rw [x.sections] at there
    have ltk : k < a'.sections.val.length := by rw [w.many]; exact (List.getElem?_eq_some_iff.mp there).1
    exact ⟨_,kind,by rw [y.symbols,names]; exact zero,k,by rw [y.symbols,extra i lt]; exact e,by rw [y.sections]; exact List.getElem?_eq_getElem ltk⟩

omit [Calls σ] in
theorem Twin.kept_groups {t t'} {a a' : bald_input_types.ObjectFile (σ := σ)} (w : Twin t t' a a') (ids : List SectionId) :
    wanted a'.sections.val false ids = wanted a.sections.val false ids := by
  unfold wanted
  refine List.filter_congr fun id _ => ?_
  have : wordsIn a'.sections.val id = wordsIn a.sections.val id := by
    unfold wordsIn
    by_cases lt : id.val < a.sections.val.length
    · have lt' : id.val < a'.sections.val.length := by rw [w.many]; exact lt
      have := w.sections (List.getElem?_eq_getElem lt') (List.getElem?_eq_getElem lt)
      rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt']
      simp only [Option.map_some,this.2.1]
    · rw [List.getElem?_eq_none (by have := w.many; omega),List.getElem?_eq_none (by omega)]
  rw [this]

/-! ### The links that wrote the cache -/

/-- The tables that a record keeps. -/
def tablesOf (r : bald_input_cache_store.ParsedFileRecord) : CachedTables := ⟨r.meta,r.sig,r.seclens⟩

/-- The parser read a file with the bytes `r.data` and gave the record `r` to the cache, after the cache had answered with `served`. The scan of an archive, if there
was one, had measured the names of this file. Nothing is said about a file that the reference doesn't read. `object_gives` shows this for each run of `object_file`. -/
def Gave (σ : Type) [Foreign σ] [Calls σ] (keys : bald_input_name.NameHashKeys) (served : Option CachedTables) (r : bald_input_cache_store.ParsedFileRecord) : Prop :=
  ∀ f, readInfoAs 8 1 (bytes r.data.val) = .ok f →
    ∃ (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (a : bald_input_types.ObjectFile (σ := σ)) (hs : _) (scan : _) (t : _)
        (lookup : CacheLookup) (o : Object (σ := σ)) (ct : ComdatTables),
      ObjectOf r.data hs scan t a ∧ Metas keys t lookup options.prehashed_globals a.gsym_meta ∧ GroupsOf storage r.data scan t keys lookup a o true ct ∧
      ScanHolds storage options a ∧ bald_input_storage.LinkStorage.lld_input_validation storage = ok false ∧
      lookup.tables = served ∧ r.meta = a.gsym_meta ∧ r.sig = ct.signatures

/-- The rows for `d` are right for `e` too. It holds if the bytes are the same. A relink that patches an object renews the times of its entry, too, but only if the
section headers and the string table have the same hashes as before. -/
def SameNames (σ : Type) [Foreign σ] [Calls σ] (keys : bald_input_name.NameHashKeys) (d e : Slice Std.U8) : Prop := ∀ c, Fit σ keys d c → Fit σ keys e c

/-- A run of the parser on a file with a key either gives the cache nothing, or a record of this kind with the key and the bytes of the file. -/
theorem object_gives (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f key} (gnu : options.lld = false)
    (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false) (before : ScanHolds storage options a)
    (keyed : options.cache_key = some key)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok : readInfoAs 8 1 (bytes d.val) = .ok f) :
    ∃ hs t lookup, hs.data = d ∧ Asked options hs t lookup ∧ (usable_cache_key options t = .ok none ∨
      ∃ keys r id, KeysOf storage keys ∧ r.key = key ∧ r.data = d ∧ Gave σ keys lookup.tables r ∧
        bald_input_cache_store.record (σ := σ) options.cache r = .ok id) := by
  obtain ⟨hs,scan,t,ob,_,keys,lookup,o,record,ct,metas,g,looked,cache,key',lens,id,is_,which,_,stored⟩ := object_stores layouts gnu run ok
  refine ⟨o.headers,t,lookup,g.data,looked,?_⟩
  rw [keyed] at is_
  obtain rfl : record = true := is_
  rcases usable_same which with rfl | e
  · exact .inl which
  · rw [keyed] at e
    subst e
    unfold record_tables at stored
    peel stored with cf e
    cases same e
    peel stored with i1 _1
    peel stored with i2 _2
    peel stored with i4 _4
    refine .inr ⟨keys,_,id,g.hashing,?_,?_,?_,stored⟩
    · rfl
    · exact g.data
    · intro f' _
      have e : o.headers.data = d := g.data
      refine ⟨storage,options,a,hs,scan,t,lookup,o,ct,?_,metas,?_,before,gnu_,rfl,rfl,rfl⟩
      · show ObjectOf o.headers.data hs scan t a
        rw [e]; exact ob
      · show GroupsOf storage o.headers.data scan t keys lookup a o true ct
        rw [e]; exact g

/-- If the rows that the cache served were right for the file, so are those that the parser records for it. -/
theorem gave_fit (ids_ : Ids σ) {keys served r} (gave : Gave σ keys served r) (right : ∀ c, served = some c → Fit σ keys r.data c) : Fit σ keys r.data (tablesOf r) := by
  constructor
  · intro f hs' scan' t' a' ok ob'
    obtain ⟨storage,options,a,hs,scan,t,lookup,o,ct,ob,metas,g,before,gnu_,rfl,globals,_⟩ := gave f ok
    have rows := rows_hashed right before ob metas g ok
    have w := Twin.of ok ob ob'
    show List.Forall₂ _ _ r.meta.val
    rw [globals,w.symbols]
    rcases w.rest with none_ | ⟨names,first,_⟩
    · rw [none_,List.drop_nil] at rows ⊢
      rw [List.forall₂_nil_left_iff.mp rows]
      exact .nil
    · rw [names,first]; exact rows
  · intro f hs' scan' t' a' o' ok ob' tabled small roomy n m id x get nth here
    obtain ⟨storage,options,a,hs,scan,t,lookup,o,ct,ob,metas,g,before,gnu_,rfl,globals,sigs⟩ := gave f ok
    have w := Twin.of ok ob' ob
    have tables := LinkObjects.tables ok
    have lists : scan.groups.val = scan'.groups.val :=
      (List.map_injective_iff.mpr fun _ _ e => UScalar.eq_of_val_eq e) ((found_of ob tables small).trans (found_of ob' tables small).symm)
    have plain : (alloc.vec.Vec.deref scan.groups).val = scan.groups.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨fits,groups⟩ := group_headers ob ok small
    rw [← w.kept_groups,← lists] at nth
    have lt' : id.val < a.sections.val.length := by rw [w.many]; exact (List.getElem?_eq_some_iff.mp here).1
    have here' := List.getElem?_eq_getElem lt'
    have many : a.sections.val.length < 4294967296 := by
      rw [← ob.repaired.length_eq]
      have := ob.headers.sections.fits
      omega
    have few : scan.groups.val.length ≤ r.data.val.length := by
      rw [← List.length_map (·.val),ob.seen.groups (by omega)]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range,← ob.repaired.length_eq]
      have := ob.headers.sections.fits
      omega
    have known := recorded ids_ (by rw [g.sections]; exact many) (g.storage ▸ gnu_) (by rw [g.sections,g.data]; exact fits)
      (by rw [g.sections,plain]; exact groups) (by rw [g.data,plain]; exact (Nat.mul_le_mul_right _ few).trans roomy)
      (groups_cached right ob metas g ok small roomy) g.run (by rw [← sigs]; exact get) (by rw [g.sections,plain]; exact nth) (by rw [g.sections]; exact here')
    rw [(w.sections here' here).2.2] at known
    exact w.known tabled ⟨g.keys,g.data,g.sections,g.shstrtab,g.symbols,g.globals.trans globals.symm⟩ known

/-- The records that links with the hash keys `keys` gave to the cache. A link may have taken the rows from the record of an earlier one, for the same names. -/
inductive Entered (σ : Type) [Foreign σ] [Calls σ] (keys : bald_input_name.NameHashKeys) : bald_input_cache_store.ParsedFileRecord → Prop
  | link {served r} (gave : Gave σ keys served r) (old : CachedTables → bald_input_cache_store.ParsedFileRecord)
      (entered : ∀ c, served = some c → Entered σ keys (old c))
      (same : ∀ c, served = some c → tablesOf (old c) = c ∧ SameNames σ keys (old c).data r.data) : Entered σ keys r

/-- **Each record is right for the bytes that its link read.** -/
theorem kept_fit (ids_ : Ids σ) {keys r} (h : Entered σ keys r) : Fit σ keys r.data (tablesOf r) := by
  induction h with
  | link gave old _ same ih =>
    refine gave_fit ids_ gave fun c there => ?_
    have := (same c there).2 _ (ih c there)
    rwa [(same c there).1] at this

/-! ### This link -/

/-- Two keys name the same file, as far as the cache can tell. -/
structure SameFile (k k' : Key) (d d' : Slice Std.U8) : Prop where
  path : k.path = k'.path
  mtime : k.mtime_ns = k'.mtime_ns
  stamp : k.stamp = k'.stamp
  size : d.val.length = d'.val.length

/-- **What is assumed about Bald's cache:** rows come from a record, and a link found the bytes `d'` under a key like this one, for which the record is right. That is the link that
gave the record, or a relink that found the file unchanged or patched it, and renewed the times. -/
def CacheAnswers (opened : Key → Slice Std.U8 → Prop) (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (d : Slice Std.U8) : Prop :=
  ∀ {hs t r c keys key}, KeysOf storage keys → hs.data = d → options.cache_key = some key → Asked options hs t r → r.tables = some c →
    key.racy = false ∧ ∃ old key' d', Entered σ keys old ∧ tablesOf old = c ∧ SameNames σ keys old.data d' ∧ opened key' d' ∧ SameFile key' key d' d

/-- **What is assumed about files:** two links that open a file with the same path, size, modification time and stamp (inode and change time) read the same bytes, if the later link
didn't find that it had changed just now (`racy`). `opened k d` says that a link opened a file with the key `k` and read `d`.

An ordinary rewrite moves the times, and one within the clock tick of the last change makes the key racy. The assumption excludes two cases, and Bald can take old rows there:
* a program holds the file in a shared mapping, a link reads it, and the program then writes on. Linux doesn't move the times for a page that is already dirty.
* the file is on a server whose clock is behind, so that a new file looks old, and it is rewritten with the same size within a tick of that server.
The cache also compares a hash of the symbols and section names. The assumption doesn't use it, since the hash leaves out the string table. -/
def OneFile (opened : Key → Slice Std.U8 → Prop) : Prop :=
  ∀ {k k' d d'}, opened k d → opened k' d' → k'.racy = false → SameFile k k' d d' → d = d'

/-- **The rows from a relink cache are right for the object that this link reads.** -/
theorem cache_holds (ids_ : Ids σ) {opened storage options} {a : bald_input_types.ObjectFile (σ := σ)} (answers : CacheAnswers opened storage options a.data)
    (files : OneFile opened) (read : ∀ key, options.cache_key = some key → opened key a.data) : CacheHolds storage options a := by
  intro hs t r c keys hashing data asked there
  cases keyed : options.cache_key with
  | none => rw [asked.none keyed] at there; cases there
  | some key =>
    obtain ⟨calm,old,key',d',entered,rfl,alike,found,same_⟩ := answers hashing data keyed asked there
    have := alike _ (kept_fit ids_ entered)
    rwa [files found (read key keyed) calm same_] at this

#print axioms object_gives
#print axioms kept_fit
#print axioms cache_holds
end bald_input_parse
