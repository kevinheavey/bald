import ParseSections
import Aeneas.Std.IteratorTrace

/-! The symbol table, its names and its extended section indices. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Large COMMON symbols become ordinary ones. -/
def common (s : Sym) : Sym := if s.st_shndx.val = 0xff02 then {s with st_shndx := 0xfff2#u16} else s

theorem mapped_all {T U F : Type} {fn : core.ops.function.FnMut F T U} {f : F} {g : T → U}
    (call : ∀ x, fn.call_mut f x = ok (g x,f)) {I} {it : core.iter.traits.iterator.Iterator I T} {i xs}
    (h : it.Yields i xs) : (core.iter.traits.iterator.IteratorMap it fn).Yields ⟨i,f⟩ (xs.map g) := by
  induction h with
  | @nil s t stop =>
    refine .nil (t := ⟨t,f⟩) ?_
    simp [core.iter.adapters.map.Map.next,stop]
  | cons step _ ih =>
    refine .cons ?_ ih
    simp [core.iter.adapters.map.Map.next,step,call]

omit [Calls σ] in
theorem common_ok {storage} {l m : Slice Sym} (h : bald_input_parse_tables.normalize.normalize_large_commons (σ := σ) storage l = ok m) :
    m.val = l.val.map common := by
  unfold bald_input_parse_tables.normalize.normalize_large_commons bald_input_parse_tables.normalize.normalize_index at h
  peel h with so _s
  peel h with i iter
  cases same iter
  peel h with mp made
  cases same made
  peel h with v all
  peel h with v1 kept
  cases same kept
  cases same h
  have run := mapped_all (fn := bald_input_parse_tables.normalize.normalize_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1SymSym)
    (f := (65282#u16,bald_elf_types.SHN_COMMON)) (g := common) (by
      intro x
      simp only [bald_input_parse_tables.normalize.normalize_index.closure.Insts.CoreOpsFunctionFnMutTupleShared1SymSym.call_mut,common]
      have : (x.st_shndx = 65282#u16) ↔ x.st_shndx.val = 0xff02 :=
        ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq (h.trans rfl)⟩
      show (if x.st_shndx = 65282#u16 then ok (_,_) else ok (_,_)) = _
      split
      · rename_i eq
        rw [ite_eq_left (this.mp eq)]
        simp [bald_elf_types.SHN_COMMON]
      · rename_i eq
        rw [ite_eq_right (fun h => eq (this.mpr h))])
    (core.iter.traits.iterator.Iterator.Yields.ofSlice l 0)
  obtain ⟨w,eq,val⟩ := run.collect (by simp)
  rw [eq] at all
  cases same all
  simpa [alloc.vec.Vec.deref] using val

/-- The string table of the symbols. -/
def StringsAt (d : Slice Std.U8) (sections : List Shdr) (link : Nat) (s : Slice Std.U8) : Prop :=
  ∃ x, sections[link]? = some x ∧ x.sh_type.val = 3 ∧ x.sh_offset.val + x.sh_size.val ≤ d.val.length ∧
    ((s.val = field d.val x.sh_offset.val x.sh_size.val ∧ Bounded s.val) ∨ (x.sh_size.val = 0 ∧ s.val = [0#u8]))

theorem got {T : Type} {l : Slice T} {i : Std.Usize} {o}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) l i = ok o) : o = l.val[i.val]? := by
  simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using h

theorem at_ok {T : Type} {l : Slice T} {i : Std.Usize} {x} (h : Slice.index_usize l i = ok x) : l.val[i.val]? = some x := by
  have lt : i.val < l.val.length := by
    by_contra no
    simp [Slice.index_usize,no] at h
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem lt] at h
  rw [List.getElem?_eq_getElem lt,same h]

theorem strings_ok {nm : Str} {hs i s} (h : symbol_names nm hs i = ok (.Ok s)) :
    StringsAt hs.data hs.sections.val i.val s := by
  unfold symbol_names at h
  peel h with o get
  cases got get
  cases here : hs.sections.val[i.val]? with
  | none => rw [here] at h; reject h
  | some x =>
    rw [here] at h
    dsimp only at h
    skip h with kind
    peel h with r data
    pass h with v e
    subst e
    unfold bald_input_decompress.section_data at data
    skip data with small
    peel data with y index
    have := (at_ok index).symm.trans here
    cases this
    have kind : x.sh_type.val = 3 := by
      have : x.sh_type = bald_elf_types.SHT_STRTAB := by simpa only [bne_iff_ne,ne_eq,not_not] using kind
      rw [this]; simp [bald_elf_types.SHT_STRTAB]
    rcases tested data with ⟨no,_⟩ | ⟨_,data⟩
    · rw [no] at kind; simp [bald_elf_types.SHT_NOBITS] at kind
    peel data with o cut
    cases o with
    | none => cases same data
    | some w =>
      cases same data
      obtain ⟨fits,eq⟩ := slice64_ok cut
      refine ⟨x,here,kind,fits,?_⟩
      unfold bald_elf_string_table.validate_elf_string_table at h
      peel h with b ends
      rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
      · cases same h
        rw [yes] at ends
        exact .inl ⟨eq,bounded_ok ends⟩
      peel h with e empty
      need h with yes
      cases same h
      right
      have none_ : v.val = [] := by
        rw [yes] at empty
        simpa [core.slice.Slice.is_empty] using empty
      constructor
      · have := congrArg List.length eq
        rw [none_] at this
        simp [field] at this
        omega
      · simp [bald_binary_read.nul_strings.EMPTY_NAMES]

/-- Extended section indices, one for each symbol. -/
structure IndicesAt (d : List Std.U8) (x : Shdr) (count : Nat) (t : List Std.U32) : Prop where
  stride : x.sh_entsize.val = 4
  whole : t.length * 4 = x.sh_size.val
  many : count ≤ t.length
  rows : Table 4 (fun l x => x.val = unsigned l) d x.sh_offset.val t

theorem narrowed {x : Std.U64} (h : x.val ≤ Std.Usize.max) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem indices_ok (layouts : Layouts σ) {storage} {nm : Str} {hs x n t} (fits : x.sh_size.val ≤ hs.data.val.length)
    (h : extended_indices (σ := σ) storage nm hs x n = ok (.Ok t)) : IndicesAt hs.data.val x n.val t.val := by
  unfold extended_indices at h
  skip h with stride
  peel h with m rem
  need h with whole
  peel h with q quot
  peel h with c cast
  cases same cast
  peel h with r rows
  peel h with r1 kept
  pass h with v e
  subst e
  skip h with many
  cases same h
  obtain rfl := mapped kept
  obtain ⟨len,table⟩ := aligned_ok layouts.word rows (by decide)
  obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := 4#u64) (by decide)
  rw [eq] at quot
  cases same quot
  have zero : x.sh_size.val % (4#u64 : Std.U64).val = 0 := by
    rw [← same rem] at whole
    exact beq_iff_eq.mp whole
  have four : (4#u64 : Std.U64).val = 4 := rfl
  have room := hs.data.property
  rw [four] at times zero
  rw [narrowed (by omega)] at len
  refine ⟨?_,by omega,?_,table⟩
  · have : x.sh_entsize = 4#u64 := by simpa only [bne_iff_ne,ne_eq,not_not] using stride
    rw [this]; rfl
  · have : ¬t.len.val < n.val := many
    simpa using this

/-- What the walk over the symbols remembers. -/
structure Marked (l : List Sym) (k : Nat) (f : SymbolFacts) : Prop where
  other : f.lds = false
  large : ∀ (j : Nat) x, j < k → l[j]? = some x → x.st_shndx.val = 0xff02 → f.large_common = true

theorem noted {rules : SymbolRules} {i x} {f g : SymbolFacts} (machine : rules.machine.val = 62)
    (h : SymbolRules.note rules i x f = ok g) : g.lds = f.lds ∧ (f.large_common = true → g.large_common = true) ∧
      (x.st_shndx.val = 0xff02 → g.large_common = true) := by
  unfold SymbolRules.note at h
  peel h with f1 first
  have : f1.lds = f.lds ∧ (f.large_common = true → f1.large_common = true) ∧
      (x.st_shndx.val = 0xff02 → f1.large_common = true) := by
    rcases tested first with ⟨_,first⟩ | ⟨low,first⟩
    · peel first with b big
      peel first with b1 other
      cases same first
      have : b1 = false := by
        rcases tested other with ⟨_,other⟩ | ⟨_,other⟩
        · rw [← same other,decide_eq_false_iff_not]
          intro eq
          rw [eq] at machine
          simp [bald_elf_types.EM_AMDGPU] at machine
        · exact (same other).symm
      subst this
      refine ⟨by simp,fun h => by simp [h],fun h => ?_⟩
      unfold SymbolRules.large_common at big
      rcases tested big with ⟨_,big⟩ | ⟨no,_⟩
      · rw [← same big]
        have : rules.machine = bald_elf_types.EM_X86_64 := UScalar.eq_of_val_eq (by rw [machine]; simp [bald_elf_types.EM_X86_64])
        simp [this]
      · exact (no (UScalar.eq_of_val_eq (h.trans rfl))).elim
    · cases same first
      refine ⟨rfl,id,fun h => (low ?_).elim⟩
      show (bald_elf_types.SHN_LORESERVE).val ≤ x.st_shndx.val
      rw [h]; simp [bald_elf_types.SHN_LORESERVE]
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · cases same h; exact this
  peel h with t _t
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with o _o
    peel h with b _b
    cases same h
    exact this
  · cases same h; exact this

/-- The short check established both bounds before the merge-name lookup. -/
theorem ordinary_symbol {rules : SymbolRules} {i x}
    (h : SymbolRules.ordinary rules i x = ok true) :
    x.st_shndx.val < 0xff00 ∧ x.st_info.val % 16 ≤ 4 ∧ x.st_name.val < rules.strtab.val.length := by
  unfold SymbolRules.ordinary at h
  peel h with b _binding
  need h with _ordinary
  peel h with t kind
  need h with small
  peel h with _v _op
  need h with _value
  need h with low
  peel h with _cast _is
  need h with _inside
  peel h with n offset
  need h with here
  refine ⟨?_,?_,?_⟩
  · rw [bald_elf_types.SHN_LORESERVE] at low
    exact low
  · have val : (x.st_info &&& 15#u8).val = x.st_info.val % 16 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have eq : t = x.st_info &&& 15#u8 := (same kind).symm
    rw [eq,bald_elf_types.STT_FILE] at small
    rw [← val]
    exact small
  · rw [← same offset] at here
    have : (UScalar.cast .Usize x.st_name : Std.Usize).val < rules.strtab.val.length := here
    rwa [widened] at this

/-- A symbol admitted by the short check has an ordinary section
index and type. Only the fact about named merge data may change. -/
theorem check_path {lld : Bool} {rules : SymbolRules} {nm : Str} {i x} {f g : SymbolFacts} {r}
    (h : SymbolRules.check (σ := σ) lld rules nm i x f = ok (r,g)) :
    ((∃ u, r = .Ok u) ∧ g.lds = f.lds ∧ g.large_common = f.large_common ∧
      g.features = f.features ∧ x.st_shndx.val < 0xff00 ∧ x.st_info.val % 16 ≤ 4) ∨
    SymbolRules.check_special lld rules nm i x f = ok (r,g) := by
  unfold SymbolRules.check at h
  peel h with yes run
  obtain ⟨eq,body⟩ | ⟨_,body⟩ := tested h
  case inr => exact .inr body
  clear h
  subst yes
  revert body
  intro h
  obtain ⟨small,ty,_⟩ := ordinary_symbol run
  repeat' first
    | (cases same h; exact .inl ⟨⟨_,rfl⟩,rfl,rfl,rfl,small,ty⟩)
    | (replace h := ParseRun.bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h

theorem checked {lld : Bool} {rules : SymbolRules} {nm : Str} {i x} {f g : SymbolFacts} {u} (machine : rules.machine.val = 62)
    (h : SymbolRules.check (σ := σ) lld rules nm i x f = ok (.Ok u,g)) : g.lds = f.lds ∧
      (f.large_common = true → g.large_common = true) ∧ (x.st_shndx.val = 0xff02 → g.large_common = true) := by
  obtain ⟨_,lds,common,_,small,_⟩ | h := check_path h
  · exact ⟨lds,fun yes => common.trans yes,by omega⟩
  unfold SymbolRules.check_special at h
  -- LLD's rules only refuse more symbols.
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  case' inl =>
    peel h with r _r
    peel h with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case' inr => peel h with r bad; cases same h; exact (residual bad).elim
  all_goals
    peel h with sf _sf
    peel h with b _b
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
    peel h with n _n
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
    peel h with b1 _b1
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
    peel h with b2 _b2
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
    peel h with g1 note
    cases same h
    have := noted machine note
    exact this

theorem symbols_step {lld : Bool} {nm : Str} {names ext fg i m bits it f y} {l : Slice Sym} {k} (machine : m.val = 62)
    (at_ : Before l k it) (seen : Marked l.val k f)
    (h : parse_symbol_tables_loop0.body (σ := σ) lld nm names ext fg i m bits it f = ok y) :
    (∃ it' f', y = .cont (it',f') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ Marked l.val (k+1) f') ∨
    ∃ g o, y = .done (g,o) ∧ (∀ t, o ≠ some (.Ok t)) ∧ (o = none → Marked l.val l.val.length g) := by
  unfold parse_symbol_tables_loop0.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨i,x,rfl,pos,here,at'⟩ := next_ok at_ step
  · cases same h
    refine .inr ⟨_,_,rfl,by simp,fun _ => ⟨seen.other,fun j x lt => seen.large j x (by omega)⟩⟩
  · peel h with r check
    obtain ⟨r,f1⟩ := r
    peel h with c go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same h
      obtain ⟨a,b,c⟩ := checked machine check
      refine .inl ⟨_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at',a.trans seen.other,?_⟩
      intro j y lt get big
      by_cases eq : j = k
      · rw [eq,here] at get
        cases get
        exact c big
      · exact b (seen.large j y (by omega) get big)
    · peel h with r bad
      cases same h
      refine .inr ⟨_,_,rfl,?_,by simp⟩
      intro t eq
      cases eq
      exact residual bad

theorem symbols_seen {lld : Bool} {nm : Str} {names ext fg i m bits it f g} {l : Slice Sym} (machine : m.val = 62)
    (at_ : Before l 0 it) (seen : Marked l.val 0 f) {o}
    (h : parse_symbol_tables_loop0 (σ := σ) lld it nm names ext f fg i m bits = ok (g,o)) :
    (∀ t, o ≠ some (.Ok t)) ∧ (o = none → Marked l.val l.val.length g) := by
  unfold parse_symbol_tables_loop0 at h
  refine loop_ok
    (fun p => ∃ k, Before l k p.1 ∧ Marked l.val k p.2)
    (fun p => l.val.length - p.1.count.val)
    (fun z => (∀ t, z.2 ≠ some (.Ok t)) ∧ (z.2 = none → Marked l.val l.val.length z.1))
    ?_ ?_ _ _ ⟨0,at_,seen⟩ h
  · rintro ⟨it,f⟩ y ⟨k,at_,seen⟩ step
    obtain ⟨it',f',e,lt,at',rest⟩ | ⟨_,_,e,_⟩ := symbols_step machine at_ seen step
    · cases e
      refine ⟨⟨k+1,at',rest⟩,?_⟩
      have a : it.count.val = k := at_.2
      have b : it'.count.val = k+1 := at'.2
      dsimp only
      omega
    · cases e
  · rintro ⟨it,f⟩ y ⟨k,at_,seen⟩ step
    obtain ⟨_,_,e,_⟩ | ⟨_,_,e,rest⟩ := symbols_step machine at_ seen step
    · cases e
    · cases e
      exact rest

/-- What the parser returns for the symbols of an object. -/
structure SymbolsOf (d : Slice Std.U8) (sections : List Shdr) (scan : SectionScan) (t : SymbolTables) : Prop where
  none_ : scan.symtab = none → t.symbols.val = [] ∧ t.shndx_ext.val = []
  some_ : ∀ i, scan.symtab = some i → ∃ x, sections[i.val]? = some x ∧ x.sh_entsize.val = 24 ∧
    (∃ raw : List Sym, raw.length * 24 = x.sh_size.val ∧ Table 24 SymOf d.val x.sh_offset.val raw ∧
      t.symbols.val = raw.map common) ∧
    t.first_global.val = x.sh_info.val ∧ StringsAt d sections x.sh_link.val t.strtab ∧
    (scan.shndx_ext = none → t.shndx_ext.val = []) ∧
    ∀ p, scan.shndx_ext = some p → ∃ y, sections[p.1.val]? = some y ∧
      IndicesAt d.val y t.symbols.val.length t.shndx_ext.val
  first : t.first_global.val ≤ t.symbols.val.length

private theorem plain {l : List Sym} (h : ∀ (j : Nat) x, j < l.length → l[j]? = some x → x.st_shndx.val ≠ 0xff02) :
    l = l.map common := by
  refine (List.map_id l).symm.trans (List.map_congr_left ?_)
  intro x mem
  obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  simp only [id,common]
  rw [ite_eq_right (h j _ lt (List.getElem?_eq_getElem lt))]

omit [Calls σ] in
/-- The step after the walk replaces the large COMMON symbols. -/
theorem replaced {storage} {l m : Slice Sym} {f : SymbolFacts} {sf} (seen : Marked l.val l.val.length f)
    (h : (if f.large_common = true then do
        let symbols2 ← bald_input_parse_tables.normalize.normalize_large_commons (σ := σ) storage l
        let sf1 ← observe_common f.features symbols2
        ok (symbols2,sf1)
      else do
        let s ← if f.lds = true then
            bald_input_parse_tables.normalize.normalize_index storage l bald_elf_amdgpu.SHN_AMDGPU_LDS bald_elf_types.SHN_ABS
          else ok l
        ok (s,f.features)) = ok (m,sf)) : m.val = l.val.map common := by
  rcases tested h with ⟨_,h⟩ | ⟨no,h⟩
  · peel h with s all
    peel h with g _g
    cases same h
    exact common_ok all
  · rw [seen.other] at h
    peel h with s kept
    cases same kept
    cases same h
    exact plain fun j x lt get big => no (seen.large j x lt get big)

/-- No name of a symbol has a version, so far as the search tells. LLD mode shortens such names. -/
def Unversioned (nm : Str) (hs : Headers) : Prop :=
  ∀ s : Slice Std.U8, s.val = [] ∨ (∃ i, symbol_names nm hs i = ok (.Ok s)) → bald_byte_search.find (σ := σ) 64#u8 s = ok none

theorem unchanged {storage} {l : Slice Sym} {s} (none_ : bald_byte_search.find (σ := σ) 64#u8 s = ok none) :
    bald_input_parse_tables.normalize.lld_reference_names (σ := σ) storage l s = ok (l,s) := by
  unfold bald_input_parse_tables.normalize.lld_reference_names
  exact bind_ok.mpr ⟨none,none_,by simp [core.option.Option.is_none]⟩

omit [Foreign σ] [Calls σ] in
/-- The end of the parser. It only changes a table with versions in its names, and only for LLD. -/
theorem unnamed {lld named : Bool} {a : Result (core.result.Result SymbolTables anyhow.Error)} {x t : SymbolTables} (plain : lld = true → t.versioned_globals = false ∨ a = ok (.Ok x))
    (h : (if lld then if named then a else ok (.Ok x) else ok (.Ok x)) = ok (.Ok t))
    (keeps : a = ok (.Ok t) → t.versioned_globals = named) : (ok (.Ok x) : Result (core.result.Result SymbolTables anyhow.Error)) = ok (.Ok t) := by
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨some_,h⟩ | ⟨_,h⟩
    · obtain off | same_ := plain yes
      · have := (keeps h).symm.trans off; rw [some_] at this; cases this
      · exact same_.symm.trans h
    · exact h
  · exact h

set_option maxHeartbeats 1000000 in
theorem parsed_ok {lld : Bool} (layouts : Layouts σ) {par storage} {nm : Str} {hs scan rows t} (machine : hs.ehdr.e_machine.val = 62)
    (fits : ∀ x ∈ hs.sections.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ hs.data.val.length)
    (seen : Seen hs.sections.val hs.sections.val.length scan)
    (plain : lld = true → t.versioned_globals = false ∨ Unversioned (σ := σ) nm hs)
    (h : parse_symbol_tables (σ := σ) lld par storage nm hs scan rows = ok (.Ok t)) :
    SymbolsOf hs.data hs.sections.val scan t := by
  unfold parse_symbol_tables at h
  peel h with e1 _1
  cases same _1
  peel h with e2 _2
  cases same _2
  peel h with e3 _3
  cases same _3
  peel h with found start
  have first {l : List Sym} {b} : Marked l 0 {found with merge_symbol := b} := by
    unfold SymbolFacts.Insts.CoreDefaultDefault.default at start
    peel start with a _a
    peel start with b no
    cases same no
    cases same start
    exact ⟨rfl,by intro j x lt; omega⟩
  cases table : scan.symtab with
  | none =>
    rw [table] at h
    dsimp only at h
    peel h with r all
    obtain ⟨l,sf⟩ := r
    have all := replaced (l := (Std.Array.empty Sym).to_slice) (m := l) ⟨(first (l := []) (b := false)).other,by simp [Std.Array.to_slice,Std.Array.empty]⟩ all
    peel h with v _v
    replace h := unnamed (fun on => (plain on).imp_right fun free => by rw [unchanged (free _ (.inl rfl))]; simp) h fun h => by
      peel h with r _r
      cases same h; rfl
    cases same h
    exact ⟨fun _ => ⟨by simpa [Std.Array.to_slice,Std.Array.empty] using all,by simp [Std.Array.to_slice,Std.Array.empty]⟩,
      by simp [table],by simp⟩
  | some i =>
    rw [table] at h
    dsimp only at h
    peel h with x at_
    have here := at_ok at_
    have mem := List.mem_of_getElem? here
    obtain ⟨_,z,get,kind⟩ := seen.table i table
    cases here.symm.trans get
    have fit := fits x mem (.inl kind)
    peel h with n size
    have size := layouts.sym.size n size
    have wide : (UScalar.cast .U64 n : Std.U64).val = 24 := by rw [widened64,size]
    peel h with n1 cast
    cases same cast
    skip h with stride
    have stride : x.sh_entsize.val = 24 := by
      have : x.sh_entsize = UScalar.cast .U64 n := by simpa only [bne_iff_ne,ne_eq,not_not] using stride
      rw [this,wide]
    peel h with n1 cast
    cases same cast
    peel h with b whole
    need h with yes
    subst yes
    have whole : x.sh_size.val % 24 = 0 := by
      have := same whole
      rw [wide] at this
      simpa using this
    peel h with n1 cast
    cases same cast
    peel h with q quot
    obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := UScalar.cast .U64 n) (by rw [wide]; decide)
    rw [eq] at quot
    cases same quot
    rw [wide] at times
    have room := hs.data.property
    peel h with c cast
    cases same cast
    peel h with r rows
    peel h with r1 kept
    pass h with raw e
    subst e
    obtain rfl := mapped kept
    obtain ⟨len,tab⟩ := aligned_ok layouts.sym rows (by decide)
    rw [narrowed (by omega)] at len
    peel h with fg cast
    cases same cast
    skip h with few
    have few : x.sh_info.val ≤ raw.val.length := by
      have few : ¬(UScalar.cast .Usize q : Std.Usize).val < (UScalar.cast .Usize x.sh_info : Std.Usize).val := few
      rw [widened,narrowed (by omega)] at few
      omega
    have finish {names m ext : _} {t : SymbolTables} (moved : m = raw.val.map common)
        (a : t.symbols.val = m) (b : t.first_global.val = x.sh_info.val) (c : t.strtab = names)
        (strings : StringsAt hs.data hs.sections.val x.sh_link.val names)
        (d : t.shndx_ext.val = ext)
        (none_ : scan.shndx_ext = none → ext = [])
        (some_ : ∀ p, scan.shndx_ext = some p → ∃ y, hs.sections.val[p.1.val]? = some y ∧
          IndicesAt hs.data.val y raw.val.length ext) : SymbolsOf hs.data hs.sections.val scan t := by
      refine ⟨fun e => (by rw [table] at e; cases e),?_,by rw [b,a,moved,List.length_map]; exact few⟩
      intro j e
      cases table.symm.trans e
      refine ⟨x,here,stride,⟨raw.val,by omega,tab,a.trans moved⟩,b,c ▸ strings,fun e => d.trans (none_ e),?_⟩
      intro p e
      rw [a,moved,List.length_map,d]
      exact some_ p e
    cases more : scan.shndx_ext with
    | none =>
      rw [more] at h
      dsimp only at h
      peel h with ln cast
      cases same cast
      peel h with r str
      pass h with names e
      subst e
      have strings := strings_ok str
      rw [widened] at strings
      peel h with bits _b
      peel h with b1 _b1
      peel h with it iter
      cases same iter
      peel h with it begin
      cases same begin
      peel h with r walk
      obtain ⟨g,o⟩ := r
      obtain ⟨no,marked⟩ := symbols_seen machine ⟨rfl,rfl⟩ first walk
      cases o with
      | some r => exact (no t (congrArg some (same h))).elim
      | none =>
        have marked := marked rfl
        peel h with b2 _b2
        peel h with r all
        obtain ⟨m,sf⟩ := r
        have moved := replaced marked all
        peel h with v _v
        replace h := unnamed (fun on => (plain on).imp_right fun free => by rw [unchanged (free _ (.inr ⟨_,str⟩))]; simp) h fun h => by
          peel h with r _r
          cases same h; rfl
        cases same h
        refine finish moved rfl (widened _) rfl strings rfl (fun _ => by simp [Std.Array.to_slice,Std.Array.empty]) ?_
        intro p e; rw [more] at e; cases e
    | some p =>
      obtain ⟨j,link⟩ := p
      rw [more] at h
      dsimp only at h
      peel h with y at_
      have there := at_ok at_
      obtain ⟨_,z,get,kind,_⟩ := seen.extra j link more
      cases there.symm.trans get
      peel h with r str
      pass h with ext e
      subst e
      have indices := indices_ok layouts (fits y (List.mem_of_getElem? there) (.inr kind)) str
      peel h with ln cast
      cases same cast
      peel h with r str
      pass h with names e
      subst e
      have strings := strings_ok str
      rw [widened] at strings
      peel h with bits _b
      peel h with b1 _b1
      peel h with it iter
      cases same iter
      peel h with it begin
      cases same begin
      peel h with r walk
      obtain ⟨g,o⟩ := r
      obtain ⟨no,marked⟩ := symbols_seen machine ⟨rfl,rfl⟩ first (show parse_symbol_tables_loop0 (σ := σ) _ _ _ _ _ _ _ _ _ _ = _ from walk)
      cases o with
      | some r => exact (no t (congrArg some (same h))).elim
      | none =>
        have marked := marked rfl
        peel h with b2 _b2
        peel h with r all
        obtain ⟨m,sf⟩ := r
        have moved := replaced marked all
        peel h with v _v
        replace h := unnamed (fun on => (plain on).imp_right fun free => by rw [unchanged (free _ (.inr ⟨_,str⟩))]; simp) h fun h => by
          peel h with r _r
          cases same h; rfl
        cases same h
        refine finish moved rfl (widened _) rfl strings rfl (fun e => by rw [more] at e; cases e) ?_
        intro p e
        cases more.symm.trans e
        exact ⟨y,there,indices⟩

/-- What both modes read in the symbol table. LLD's rules rewrite references to a default version (`f@@V`), so they need a table without versions, or one in which the search finds none. -/
theorem tables_any (layouts : Layouts σ) {par storage} {nm : Str} {hs scan rows t} {lld : Bool} (machine : hs.ehdr.e_machine.val = 62)
    (fits : ∀ x ∈ hs.sections.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ hs.data.val.length)
    (seen : Seen hs.sections.val hs.sections.val.length scan)
    (plain : lld = true → t.versioned_globals = false ∨ Unversioned (σ := σ) nm hs)
    (h : symbol_tables (σ := σ) par storage nm hs scan lld rows = ok (.Ok t)) : SymbolsOf hs.data hs.sections.val scan t := by
  unfold symbol_tables at h
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · exact parsed_ok layouts machine fits seen (fun _ => plain yes) h
  · exact parsed_ok layouts machine fits seen (fun no => by cases no) h

theorem tables_ok (layouts : Layouts σ) {par storage} {nm : Str} {hs scan rows t} (machine : hs.ehdr.e_machine.val = 62)
    (fits : ∀ x ∈ hs.sections.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 → x.sh_size.val ≤ hs.data.val.length)
    (seen : Seen hs.sections.val hs.sections.val.length scan)
    (h : symbol_tables (σ := σ) par storage nm hs scan false rows = ok (.Ok t)) :
    SymbolsOf hs.data hs.sections.val scan t := tables_any layouts machine fits seen (fun no => by cases no) h

#print axioms tables_any
#print axioms tables_ok

end bald_input_parse
