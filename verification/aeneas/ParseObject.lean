import ParseNames

/-! The whole parser: what object_file returns about the sections, symbols
and names of an x86-64 object. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf (number)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The tables of a parsed object. `hs` holds the headers before the parser
repairs their alignments. -/
structure ObjectOf (d : Slice Std.U8) (hs : Headers) (scan : SectionScan) (t : SymbolTables)
    (u : bald_input_types.ObjectFile (σ := σ)) : Prop where
  headers : HeadersOf d hs
  repaired : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val u.sections.val
  seen : Seen u.sections.val u.sections.val.length scan
  tables : SymbolsOf d u.sections.val scan t
  data : u.data = d
  shstrtab : u.shstrtab = hs.shstrtab
  symbols : u.symbols = t.symbols
  strtab : u.strtab = t.strtab
  shndx_ext : u.shndx_ext = t.shndx_ext
  first_global : u.first_global = t.first_global

theorem same_kind {x y : Shdr} (h : y = x ∨ Repaired x y) :
    y.sh_name = x.sh_name ∧ y.sh_type = x.sh_type ∧ y.sh_flags = x.sh_flags ∧ y.sh_offset = x.sh_offset ∧
      y.sh_size = x.sh_size ∧ y.sh_link = x.sh_link ∧ y.sh_info = x.sh_info ∧ y.sh_entsize = x.sh_entsize := by
  rcases h with rfl | h
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · unfold Repaired at h
    subst h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The keys for hashing names, which a link keeps for all its objects. -/
def KeysOf (storage : bald_input_storage.LinkStorage (σ := σ)) (keys : bald_input_name.NameHashKeys) : Prop :=
  ∃ owner hashing, bald_input_storage.LinkStorage.Insts.CoreOpsDerefDerefStorageOwner.deref storage = ok owner ∧
    bald_arena_core.StorageOwner.name_hash owner = ok hashing ∧ bald_input_name.NameHashContext.keys hashing = ok keys

/-- How the parser read the section groups of the object `u`. -/
structure GroupsOf (storage : bald_input_storage.LinkStorage (σ := σ)) (d : Slice Std.U8) (scan : SectionScan) (t : SymbolTables)
    (keys : bald_input_name.NameHashKeys) (lookup : CacheLookup) (u : bald_input_types.ObjectFile (σ := σ))
    (o : bald_input_parse_groups.Object (σ := σ)) (record : Bool) (ct : bald_input_parse_groups.ComdatTables) : Prop where
  hashing : KeysOf storage keys
  storage : o.storage = storage
  keys : o.keys = keys
  data : o.headers.data = d
  sections : o.headers.sections = u.sections
  shstrtab : o.headers.shstrtab = u.shstrtab
  symbols : o.symbols = t
  globals : o.globals = u.gsym_meta
  cached : cached_signatures lookup = ok o.cached
  run : bald_input_parse_groups.comdat_tables o (alloc.vec.Vec.deref scan.groups) record = ok (.Ok ct)
  groups : u.comdat_groups = ct.groups

/-- What the reader of the relocations returned for the object `u`, with LLD's rules or without. -/
def RelocsBy (lld : Bool) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) (nm : Str) (d : Slice Std.U8) (scan : SectionScan)
    (t : SymbolTables) (u : bald_input_types.ObjectFile (σ := σ)) : Prop :=
  ∃ p, bald_input_relocations.parse_with_mode (σ := σ) par storage nm d u.sections (t.symbols.len,scan.symtab) scan.relocation_tables lld =
    ok (.Ok p) ∧ u.relas = p.relas ∧ u.lazy_relas = p.lazy

/-- The same in GNU mode. -/
abbrev RelocsOf (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ)) (nm : Str) (d : Slice Std.U8) (scan : SectionScan)
    (t : SymbolTables) (u : bald_input_types.ObjectFile (σ := σ)) : Prop := RelocsBy false par storage nm d scan t u

/-- What the parser got from the relink cache. Without a key for the file it does not ask. -/
def Asked (options : ParseOptions (σ := σ)) (hs : Headers) (t : SymbolTables) (lookup : CacheLookup) : Prop :=
  ∃ cache key, (options.cache_key = none → key = none) ∧ lookup_cache (σ := σ) cache hs t key = ok lookup

/-- What the parser gives to a relink cache, for a file with a key: the tables that it returns, with the hash for which it asked the cache. -/
def Handed (options : ParseOptions (σ := σ)) (hs : Headers) (t : SymbolTables) (lookup : CacheLookup) (globals : Slice bald_input_facts.member.GsymMeta)
    (record : Bool) (ct : bald_input_parse_groups.ComdatTables) : Prop :=
  ∃ cache key lens id, record = options.cache_key.isSome ∧ usable_cache_key options t = ok key ∧
    lookup_cache (σ := σ) cache hs t key = ok lookup ∧
    record_tables (σ := σ) options.cache key hs t lookup ⟨globals,ct.signatures,lens⟩ = ok id

theorem Asked.none {options : ParseOptions (σ := σ)} {hs t lookup} (h : Asked options hs t lookup) (keyless : options.cache_key = none) : lookup.tables = none := by
  obtain ⟨_,key,same_,run⟩ := h
  rw [same_ keyless] at run
  unfold lookup_cache at run
  cases same run
  rfl

omit [Calls σ] in
theorem usable_keyless {options : ParseOptions (σ := σ)} {t key} (run : usable_cache_key options t = ok key) (keyless : options.cache_key = none) : key = none := by
  unfold usable_cache_key at run
  rw [keyless] at run
  exact (same run).symm

omit [Calls σ] in
theorem usable_same {options : ParseOptions (σ := σ)} {t key} (run : usable_cache_key options t = ok key) : key = none ∨ key = options.cache_key := by
  unfold usable_cache_key core.option.Option.filter at run
  cases e : options.cache_key with
  | none => rw [e] at run; exact .inl (same run).symm
  | some k =>
    rw [e] at run
    dsimp only at run
    peel run with b _b
    cases b <;> cases same run
    · exact .inl rfl
    · exact .inr rfl

set_option maxHeartbeats 1000000 in
theorem object_any (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {u}
    (mode : options.lld = true → u.versioned_globals = false) (plain : Plain (bytes d.val))
    (sections : ∀ hs, HeadersOf d hs → OneExtra hs.sections.val ∧
      ∀ x ∈ hs.sections.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ d.val.length)
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok (some u))) :
    ∃ hs scan t, ObjectOf d hs scan t u ∧ RelocsBy options.lld par storage nm d scan t u ∧
      ∃ keys lookup o record ct, Metas keys t lookup options.prehashed_globals u.gsym_meta ∧
        GroupsOf storage d scan t keys lookup u o record ct ∧ Asked options o.headers t lookup ∧ Handed options o.headers t lookup u.gsym_meta record ct := by
  unfold object_file at h
  peel h with b _b
  skip h with _b
  peel h with owner deref_
  peel h with hashing hash_
  peel h with keys keys_
  peel h with r parse
  pass h with hs e
  subst e
  have headers := headers_ok layouts plain parse
  obtain ⟨one,fits⟩ := sections hs headers
  peel h with probe _p
  peel h with r scan_
  obtain ⟨r,hs'⟩ := r
  pass h with walk e
  subst e
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object scan =>
    obtain ⟨⟨l,eq,repaired⟩,seen,_⟩ := scan_ok one scan_
    subst eq
    -- LLD's rules only refuse a table of versions without symbols here.
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    case' inl =>
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      case' inl =>
        peel h with r _r
        pass h with u0 e
    all_goals
      peel h with r tables
      pass h with t e
      subst e
      have size : 64 ≤ d.val.length := by
        have := headers.sections.fits
        have : hs.sections.val.length ≠ 0 := by rw [headers.count]; exact plain.count
        omega
      peel h with slim _s
      peel h with r _r
      pass h with v e
      peel h with r relocs
      pass h with p e
      subst e
      peel h with sf _f
      peel h with i1 _i
      peel h with r _r
      pass h with dec e
      peel h with key key_
      peel h with cr _c
      peel h with lookup found
      peel h with on _o
      peel h with lens _l
      peel h with cached _c
      peel h with meta_ named
      peel h with codes _v
      peel h with sigs known
      peel h with r listed
      pass h with ct e
      subst e
      peel h with r _r
      pass h with c e
      peel h with i2 _i
      peel h with n0 _n
      peel h with n1 _n
      peel h with n2 _n
      peel h with n3 _n
      peel h with n4 _n
      peel h with cb _b
      peel h with rec stored
      peel h with i3 _i
      peel h with o _o
      peel h with nn _n
      peel h with o1 _o
      peel h with s1 _s
      peel h with s2 _s
      peel h with t1 _t
      peel h with s3 _s
      peel h with t2 _t
      peel h with s4 _s
      cases same h
      have tables := tables_any layouts (by
        dsimp only
        rw [headers.ehdr.machine,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by omega)]
        exact plain.machine) (by
        intro y mem kind
        obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
        have lt' : j < hs.sections.val.length := by rw [repaired.length_eq]; exact lt
        have same_ := same_kind ((List.forall₂_iff_get.mp repaired).2 j lt' lt)
        simp only [List.get_eq_getElem] at same_
        dsimp only at kind ⊢
        rw [same_.2.1] at kind
        rw [same_.2.2.2.2.1,headers.data]
        exact fits _ (List.getElem_mem lt') kind) seen (fun on => .inl (mode on)) tables
      exact ⟨hs,scan,t,⟨headers,repaired,seen,headers.data ▸ tables,headers.data,rfl,rfl,rfl,rfl,rfl⟩,⟨p,by rw [← headers.data]; exact relocs,rfl,rfl⟩,_,_,_,_,ct,metas_ok named,
        ⟨⟨_,_,deref_,hash_,keys_⟩,rfl,rfl,headers.data,rfl,rfl,rfl,rfl,known,listed,rfl⟩,⟨_,_,usable_keyless key_,found⟩,_,_,_,_,(by cases options.cache_key <;> rfl),key_,found,stored⟩

theorem object_ok (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {u}
    (gnu : options.lld = false) (plain : Plain (bytes d.val))
    (sections : ∀ hs, HeadersOf d hs → OneExtra hs.sections.val ∧
      ∀ x ∈ hs.sections.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ d.val.length)
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok (some u))) :
    ∃ hs scan t, ObjectOf d hs scan t u ∧ RelocsOf par storage nm d scan t u ∧
      ∃ keys lookup o record ct, Metas keys t lookup options.prehashed_globals u.gsym_meta ∧
        GroupsOf storage d scan t keys lookup u o record ct ∧ Asked options o.headers t lookup ∧ Handed options o.headers t lookup u.gsym_meta record ct := by
  obtain ⟨hs,scan,t,o,relocs,rest⟩ := object_any layouts (fun yes => by rw [gnu] at yes; cases yes) plain sections h
  exact ⟨hs,scan,t,o,by rw [gnu] at relocs; exact relocs,rest⟩

end bald_input_parse
