import ArchiveRows

/-! What the scan of an archive passes to the parser for a member: `scan_native_symbols` reads the same names from the same symbol table. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo)
open LinkObjects (Tables SectionRow)
open bald_elf_abi (Sym)
open bald_input_facts.member (GsymMeta)

variable {σ : Type} [Foreign σ] [Calls σ]

/-! # Changes of flags -/

/-- The rows differ only in their flags. -/
def Flagged (a b : List GsymMeta) : Prop := List.Forall₂ (fun x y => x.len = y.len ∧ x.h = y.h ∧ x.c = y.c) a b

theorem Flagged.rfl {a : List GsymMeta} : Flagged a a := List.forall₂_same.mpr fun _ _ => ⟨by rfl,by rfl,by rfl⟩

theorem Flagged.trans {a b c : List GsymMeta} (h : Flagged a b) (k : Flagged b c) : Flagged a c := by
  obtain ⟨l,x⟩ := List.forall₂_iff_get.mp h
  obtain ⟨m,y⟩ := List.forall₂_iff_get.mp k
  refine List.forall₂_iff_get.mpr ⟨l.trans m,fun i p q => ?_⟩
  obtain ⟨a1,a2,a3⟩ := x i p (by omega)
  obtain ⟨b1,b2,b3⟩ := y i (by omega) q
  exact ⟨a1.trans b1,a2.trans b2,a3.trans b3⟩

theorem add_flagged {m : bald_input_facts.member.ArchiveMetadata} {i f r} (h : bald_input_facts.member.ArchiveMetadata.add_flags m i f = ok r) : Flagged m.val r.1.val := by
  unfold bald_input_facts.member.ArchiveMetadata.add_flags at h
  peel h with a _a
  peel h with a1 _a
  peel h with a2 _a
  peel h with g at_
  peel h with a3 _a
  peel h with p there
  obtain ⟨g',back⟩ := p
  cases same h
  unfold Slice.index_mut_usize at there
  peel there with x at'
  cases same (at_.symm.trans at')
  cases same there
  have here := at_ok at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
  refine List.forall₂_iff_get.mpr ⟨by simp,fun j p q => ?_⟩
  simp only [List.get_eq_getElem,Slice.set_val_eq,List.getElem_set]
  split
  · rename_i eq
    subst eq
    simp [is]
  · exact ⟨by rfl,by rfl,by rfl⟩

theorem versions_flagged {it back text} {s z : Slice GsymMeta} (h : bald_input_scan.scan_native_symbols_loop it back text s = ok z) : Flagged s.val z.val := by
  unfold bald_input_scan.scan_native_symbols_loop at h
  refine loop_ok (fun p => Flagged s.val p.2.2.val) (fun p => p.1.iter.slice.val.length - p.1.iter.i) (fun z => Flagged s.val z.val) ?_ ?_ _ _ .rfl h
  · rintro ⟨it,b,m⟩ y inv step
    dsimp only at inv step
    unfold bald_input_scan.scan_native_symbols_loop.body at step
    peel step with p next
    obtain ⟨o,it'⟩ := p
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next] at next
    peel next with q moved
    obtain ⟨x,it1⟩ := q
    split at moved
    · rename_i lt
      have lt : it.iter.i < it.iter.slice.val.length := by scalar_tac
      cases same moved
      peel next with n _n
      cases same next
      peel step with row _r
      peel step with kind _r
      peel step with q _r
      obtain ⟨it2,b1⟩ := q
      have it2_ : it2 = ⟨⟨it.iter.slice,it.iter.i+1⟩,n⟩ := by
        split at _r
        · exact (Prod.mk.inj (same _r)).1.symm
        · replace _r := bind_ok.mp _r
          obtain ⟨_,_,_r⟩ := _r
          exact (Prod.mk.inj (same _r)).1.symm
      subst it2_
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with p put
        cases same step
        exact ⟨inv.trans (add_flagged put),by dsimp only; omega⟩
      · cases same step
        exact ⟨inv,by dsimp only; omega⟩
    · cases same moved
      cases same next
      cases same step
  · rintro ⟨it,b,m⟩ y inv step
    dsimp only at inv step
    unfold bald_input_scan.scan_native_symbols_loop.body at step
    peel step with p next
    obtain ⟨o,it'⟩ := p
    cases o with
    | none => cases same step; exact inv
    | some p =>
      exfalso
      obtain ⟨n,r⟩ := p
      peel step with row _r
      peel step with kind _r
      peel step with q _r
      obtain ⟨it2,b1⟩ := q
      dsimp only [Std.uncurry] at step
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with _x _r
        peel step with p put
        cases same step
      · cases same step

/-! # The tables that the scan reads -/

/-- The bytes that a header names. -/
def BytesOf (d : Slice Std.U8) (h : bald_elf64_view.SectionHeader) (t : Slice Std.U8) : Prop :=
  ∃ r, bald_elf64_view.SectionHeader.file_range h d.len = ok (some r) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d r = ok t

/-- What `scan_native_symbols` returns for the symbol table with this header: a row for each global, with the hash of the name that its record has in the string
table that the header names. -/
structure NativeRows (storage : bald_input_storage.LinkStorage (σ := σ)) (d : Slice Std.U8) (view : bald_elf64_view.Elf64View) (sh : bald_elf64_view.SectionHeader)
    (st : bald_elf64_view.SymbolTable) (metadata : Slice GsymMeta) : Prop where
  table : bald_elf64_view.SymbolTable.parse (σ := σ) d sh = ok (.Ok st)
  strings : ∃ l k text strtab nm what, bald_elf64_view.SectionHeader.link sh = ok l ∧ bald_elf64_view.Elf64View.section view (UScalar.cast .Usize l) = ok (some k) ∧
    BytesOf d k text ∧ bald_elf_string_table.validate_elf_string_table nm text what = ok (.Ok strtab) ∧
    ∃ (records : Slice Std.U8) (chunks : Slice (Std.Array Std.U8 24#usize)) (rest : Slice Std.U8) (keys : bald_input_name.NameHashKeys) (out : List GsymMeta), bald_elf64_view.SymbolTable.global_bytes (σ := σ) st = ok records ∧ core.slice.Slice.as_chunks 24#usize records = ok (chunks,rest) ∧
      KeysOf storage keys ∧ List.Forall₂ (fun r m => Hashed keys strtab (nameOf r) m) chunks.val out ∧ Flagged out metadata.val

theorem native_reads {storage nm d view i sh ext plain ms}
    (h : bald_input_scan.scan_native_symbols (σ := σ) storage nm d view (some (i,sh)) ext plain = ok (.Ok ms)) : ∃ st, NativeRows storage d view sh st ms.metadata := by
  unfold bald_input_scan.scan_native_symbols at h
  peel h with owner owner_
  peel h with hashing hashing_
  peel h with keys keys_
  peel h with count _c
  peel h with syms _c
  peel h with r parsed
  peel h with r1 kept
  pass h with st e
  subst e
  obtain rfl := mapped kept
  peel h with l link
  peel h with l' cast
  cases same cast
  skip h with _r
  peel h with o found
  peel h with r2 some_
  pass h with k e
  subst e
  obtain rfl : o = some k := by
    simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,ok.injEq] at some_
    cases o <;> cases some_
    rfl
  peel h with ty _t
  skip h with _t
  peel h with o1 range
  peel h with o2 cut
  peel h with r3 some_
  pass h with text e
  subst e
  obtain rfl : o2 = some text := by
    simp only [core.option.Option.Insts.AnyhowContextTNever.with_context,ok.injEq] at some_
    cases o2 <;> cases some_
    rfl
  have contents : BytesOf d k text := by
    cases o1 with
    | none => cases same cut
    | some r =>
      simp only [core.option.Option.map] at cut
      peel cut with t cut_
      cases same cut
      exact ⟨r,range,cut_⟩
  peel h with r4 valid
  pass h with strtab e
  subst e
  peel h with o3 _c
  peel h with o4 _c
  peel h with s _c
  peel h with extended _c
  peel h with records globals
  peel h with size _c
  peel h with many _c
  peel h with slots _c
  obtain ⟨globals_,source⟩ := slots
  dsimp only [Std.uncurry] at h
  peel h with first _c
  peel h with first' _c
  peel h with chunks chunked
  obtain ⟨chunks,rest⟩ := chunks
  dsimp only [Std.uncurry] at h
  peel h with filled run
  obtain ⟨r5,out⟩ := filled
  dsimp only [Std.uncurry] at h
  pass h with seen e
  subst e
  have hashed := fill_hashed run
  peel h with p wrapped
  unfold bald_input_facts.member.ArchiveMetadata.filled at wrapped
  cases same wrapped
  dsimp only [Std.uncurry] at h
  -- However the flags changed, the rows are those that the caller gets.
  have last {m : Slice GsymMeta} (kept : Flagged out.val m.val) (h : (do
      let (mu,_) ← Slice.index_mut_usize source 0#usize
      let (lrs,_) ← bald_input_facts.member.LazyRowSource.scanned storage records strtab m
      let (lrs1,_) ← core.mem.maybe_uninit.MaybeUninit.write mu lrs
      let ms ← bald_input_facts.member.MemberSymbols.deferred lrs1
      ok (core.result.Result.Ok ms)) = ok (core.result.Result.Ok (E := anyhow.Error) ms)) : Flagged out.val ms.metadata.val := by
    peel h with p _c
    obtain ⟨mu,_⟩ := p
    dsimp only [Std.uncurry] at h
    peel h with p made
    obtain ⟨lrs,_⟩ := p
    dsimp only [Std.uncurry] at h
    peel h with p wrote
    obtain ⟨lrs1,_⟩ := p
    dsimp only [Std.uncurry] at h
    simp only [core.mem.maybe_uninit.MaybeUninit.write,ok.injEq,Prod.mk.injEq] at wrote
    obtain ⟨rfl,_⟩ := wrote
    peel h with ms' deferred
    cases same h
    unfold bald_input_facts.member.MemberSymbols.deferred at deferred
    cases same deferred
    unfold bald_input_facts.member.LazyRowSource.scanned at made
    peel made with lrs' parts
    cases same made
    unfold bald_input_facts.member.LazyRowSource.from_parts at parts
    peel parts with p _c
    obtain ⟨a,b⟩ := p
    dsimp only [Std.uncurry] at parts
    peel parts with b1 _c
    peel parts with _u _c
    peel parts with _u _c
    peel parts with o _c
    cases same parts
    exact kept
  have rows : Flagged out.val ms.metadata.val := by
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · peel h with it _i
      peel h with it1 _i
      peel h with s2 marked
      peel h with f _f
      peel h with p put
      exact last ((versions_flagged marked).trans (add_flagged put)) h
    · peel h with s2 marked
      refine last ?_ h
      obtain ⟨_,marked⟩ | ⟨_,marked⟩ := tested marked
      · obtain ⟨_,marked⟩ | ⟨_,marked⟩ := tested marked
        · peel marked with p put
          cases same marked
          exact add_flagged put
        · cases same marked; exact .rfl
      · cases same marked; exact .rfl
  exact ⟨st,parsed,l,k,text,strtab,_,_,link,found,contents,valid,records,chunks,rest,keys,out.val,globals,chunked,⟨_,_,owner_,hashing_,keys_⟩,hashed,rows⟩

/-! # Both readers find the same names -/

omit [Foreign σ] [Calls σ] in
/-- A string table that is not empty is taken as it is. -/
theorem validated {nm what : Str} {t v : Slice Std.U8} (h : bald_elf_string_table.validate_elf_string_table nm t what = ok (.Ok v)) :
    (v = t ∧ Bounded t.val) ∨ t.val = [] ∧ v.val = [0#u8] := by
  unfold bald_elf_string_table.validate_elf_string_table at h
  peel h with b ends
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · cases same h
    rw [yes] at ends
    exact .inl ⟨rfl,bounded_ok ends⟩
  peel h with e empty
  need h with yes
  cases same h
  refine .inr ⟨?_,by simp [bald_binary_read.nul_strings.EMPTY_NAMES]⟩
  rw [yes] at empty
  simpa [core.slice.Slice.is_empty] using empty

/-- The header of section `i`. -/
theorem header_at {d : Slice Std.U8} {view i sh} (of : ViewOf d view) (h : bald_elf64_view.Elf64View.section view i = ok (some sh)) :
    i.val < Relr.Elf.Objects.sectionCount (bytes d.val) ∧ At d (number (bytes d.val) 40 8 + i.val*64) sh.record := by
  unfold bald_elf64_view.Elf64View.section at h
  peel h with o got
  cases o with
  | none => cases same h
  | some r =>
    simp only [core.option.Option.map] at h
    peel h with s made
    cases same h
    obtain ⟨lt,at_⟩ := row_ok of.table got
    have made : bald_elf64_view.SectionHeader.new r = ok sh := made
    unfold bald_elf64_view.SectionHeader.new at made
    cases same made
    exact ⟨by rw [← of.count]; exact lt,by simpa using at_⟩

/-- The records that `SymbolTable.parse` finds. -/
theorem symtab_at (layouts : Layouts σ) {d : Slice Std.U8} {p : Nat} {sh st} (at_ : At d p sh.record)
    (h : bald_elf64_view.SymbolTable.parse (σ := σ) d sh = ok (.Ok st)) :
    TableAt d (number (bytes d.val) (p+24) 8) st.records ∧ st.records.len.val * 24 = number (bytes d.val) (p+32) 8 ∧ st.first_global.val = number (bytes d.val) (p+44) 4 ∧
      st.first_global.val ≤ st.records.len.val := by
  unfold bald_elf64_view.SymbolTable.parse at h
  peel h with off off_
  peel h with r fits
  peel h with r1 kept
  pass h with start e
  subst e
  obtain rfl := mapped kept
  peel h with size size_
  peel h with r2 fits'
  peel h with r3 kept
  pass h with bytes_ e
  subst e
  obtain rfl := mapped kept
  peel h with entry _e
  peel h with n n_
  have wide := layouts.sym.size n n_
  peel h with n' _c
  skip h with _s
  peel h with b whole
  need h with yes
  subst yes
  have whole : bytes_.val % 24 = 0 := by
    have := same whole
    rw [wide] at this
    simpa using this
  peel h with count div
  obtain ⟨z,eq,times⟩ := UScalar.div_spec bytes_ (y := n) (by rw [wide]; decide)
  rw [eq] at div
  cases same div
  rw [wide] at times
  peel h with info info_
  peel h with first cast
  cases same cast
  skip h with few
  peel h with o made
  peel h with r4 some_
  pass h with t e
  subst e
  obtain rfl := supplied some_
  cases same h
  obtain ⟨len,tab⟩ := table_ok made
  have a := u64_ok at_ off_
  have b := u64_ok at_ size_
  have c := u32_ok at_ info_
  simp only [show (24#usize : Std.Usize).val = 24 by simp,show (32#usize : Std.Usize).val = 32 by simp,show (44#usize : Std.Usize).val = 44 by simp] at a b c
  refine ⟨by rw [← a,← usize_ok fits]; exact tab,?_,by rw [← c]; exact widened _,by dsimp only; rw [len]; exact Nat.not_lt.mp few⟩
  rw [← b,← usize_ok fits']
  dsimp only
  rw [len]
  omega

/-- What the parser is given for a member of an archive: the rows that `scan_native_symbols` returned for the bytes that it now parses. The scan of the
member passed it a view of those bytes and, if there is one, the header of a symbol table in them. Only flags may have changed since. This is assumed of the callers. -/
def Brought (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (d : Slice Std.U8) : Prop :=
  ∀ m, options.prehashed_globals = some m → ∃ nm view found ext plain ms,
    bald_elf64_view.Elf64View.parse (σ := σ) d = ok (.Ok view) ∧
    (∀ i sh, found = some (i,sh) → bald_elf64_view.Elf64View.section view i = ok (some sh) ∧ bald_elf64_view.SectionHeader.section_type sh = ok 2#u32) ∧
    bald_input_scan.scan_native_symbols (σ := σ) storage nm d view found ext plain = ok (.Ok ms) ∧ Flagged ms.metadata.val m.val

omit [Foreign σ] [Calls σ] in
theorem name_value (r : Std.Array Std.U8 24#usize) : (nameOf r).val = unsigned (field r.val 0 4) := by
  rw [nameOf,Stub.word32]
  congr 1
  have long : r.val.length = 24 := by simp
  refine List.ext_getElem (by simp [field]) fun i a b => ?_
  have : i < 4 := by simpa using a
  match i with
  | 0 | 1 | 2 | 3 => simp [field]

theorem keys_one {storage : bald_input_storage.LinkStorage (σ := σ)} {a b} (h : KeysOf storage a) (k : KeysOf storage b) : a = b := by
  obtain ⟨o,n,x,y,z⟩ := h
  obtain ⟨o',n',x',y',z'⟩ := k
  cases same (x.symm.trans x')
  cases same (y.symm.trans y')
  exact same (z.symm.trans z')

/-- The scan of an archive supplies the right hash for each global of a member. -/
theorem scan_supplies (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (brought : Brought storage options d) : ScanHolds storage options a := by
  intro keys m hashing there len
  obtain ⟨nm',view,found,ext,plain,ms,opened,headed,scanned,kept⟩ := brought m there
  cases found with
  | none =>
    unfold bald_input_scan.scan_native_symbols at scanned
    peel scanned with _o _r
    peel scanned with _h _r
    peel scanned with _k _r
    peel scanned with _n _r
    peel scanned with syms empty
    cases same scanned
    unfold bald_input_facts.member.MemberSymbols.none at empty
    peel empty with _s _r
    peel empty with s none_
    cases same empty
    cases same none_
    have none_ : m.val = [] := by
      have := kept.length_eq
      simpa [Array.to_slice,Std.Array.empty] using this.symm
    rw [none_] at len ⊢
    rw [List.length_eq_zero_iff.mp len.symm]
    exact .nil
  | some p =>
    obtain ⟨i,sh⟩ := p
    obtain ⟨here,kind⟩ := headed i sh rfl
    obtain ⟨st,native⟩ := native_reads scanned
    obtain ⟨hs,scan,t,ob,_⟩ := object_run layouts gnu run ok_
    obtain ⟨head,chosen,_⟩ := header_of ok_
    have tables := LinkObjects.tables ok_
    have of := view_ok (by have := head.start; omega) (by have := head.count; omega) opened
    obtain ⟨lt,at_⟩ := header_at of here
    have section_ {j : Nat} (lt : j < Relr.Elf.Objects.sectionCount (bytes d.val)) : ∃ s, f.sections[j]? = some s ∧ SectionRow (bytes d.val) j s := by
      rw [← tables.1] at lt
      exact ⟨_,Array.getElem?_eq_getElem lt,tables.2.2.1 _ _ (Array.getElem?_eq_getElem lt)⟩
    obtain ⟨s,slot,row⟩ := section_ lt
    unfold SectionRow at row
    obtain ⟨_,_,k_,_,start_,size_,link_,info_,_⟩ := row
    have kind : s.kind = 2 := by
      have := u32_ok at_ kind
      simp only [show (4#usize : Std.Usize).val = 4 by simp] at this
      rw [k_,← this]; rfl
    rcases chosen with ⟨w,only_,index,extra,more⟩ | ⟨free,_⟩
    swap
    · have := List.all_eq_true.mp free s (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact slot))
      simp [Relr.Elf.Objects.symbolIndependent,kind] at this
    obtain ⟨table,size,raw,pair⟩ := paired ob tables only_ index more
    have wkind : w.kind = 2 := by
      have : w ∈ f.sections.toList.filter (fun s => s.kind == 2) := by rw [only_]; exact .head _
      simpa using (List.mem_filter.mp this).2
    have i_ : i.val = f.table := lone (l := f.sections.toList) (p := fun s => s.kind == 2) (by rw [only_]; simp)
      (by rw [Array.getElem?_toList]; exact slot) (by rw [Array.getElem?_toList]; exact table) (by simp [kind]) (by simp [wkind])
    rw [i_] at slot
    cases slot.symm.trans table
    obtain ⟨tab,many,first,few⟩ := symtab_at layouts at_ native.table
    rw [← start_] at tab
    rw [← size_] at many
    rw [← info_] at first
    obtain ⟨l,k,text,strtab,_,_,link,there',⟨r,range,cut⟩,valid,records,chunks,rest,keys',out,globals,chunked,hashing',hashed,flagged⟩ := native.strings
    cases keys_one hashing hashing'
    -- The string table is the one that the parser reads.
    have l_ := u32_ok at_ link
    simp only [show (40#usize : Std.Usize).val = 40 by simp] at l_
    rw [← link_] at l_
    obtain ⟨lt',at'⟩ := header_at of there'
    rw [widened,l_] at lt' at'
    obtain ⟨y,slot',row'⟩ := section_ lt'
    unfold SectionRow at row'
    obtain ⟨_,_,_,_,start',size',_⟩ := row'
    obtain ⟨y',get,_,strings⟩ := pair.strings
    cases slot'.symm.trans get
    obtain ⟨from_,upto⟩ := range_of at' range
    obtain ⟨_,_,text_⟩ := cut_ok cut
    rw [from_,upto,← start',← size',Nat.add_sub_cancel_left] at text_
    have same_text : strtab = a.strtab := by
      apply Slice.ext
      rcases validated valid with ⟨rfl,ends⟩ | ⟨none_,one⟩
      · rcases strings with ⟨eq,_⟩ | ⟨zero,_⟩
        · rw [text_,eq]
        · rw [text_,zero] at ends
          simp [field,Bounded] at ends
      · rcases strings with ⟨eq,ends⟩ | ⟨_,eq⟩
        · rw [eq,← text_,none_] at ends
          simp [Bounded] at ends
        · rw [one,eq]
    subst same_text
    -- So are the records.
    unfold bald_elf64_view.SymbolTable.global_bytes at globals
    peel globals with bs bs_
    peel globals with n n_
    have wide := layouts.sym.size n n_
    peel globals with q mul
    have tail := tail_ok globals
    unfold bald_binary_read.FixedRecordTable.impl.bytes at bs_
    cases same bs_
    have inside := tab.fits
    have bs_ := tab.bytes
    simp only [show (24#usize : Std.Usize).val = 24 by simp] at inside bs_
    have q_ : q.val = st.first_global.val * 24 := by
      rw [← wide]
      have : st.first_global.val * n.val ≤ d.val.length := by
        rw [wide]; have := Nat.mul_le_mul_right 24 few; omega
      product mul in_slice d
    have place : records.val = field d.val (s.start + st.first_global.val*24) ((st.records.len.val - st.first_global.val)*24) := by
      rw [tail,bs_,q_,field,field,List.drop_take,List.drop_drop,Nat.sub_mul]
    have long : records.val.length = (st.records.len.val - st.first_global.val)*24 := by
      rw [place,field,List.length_take,List.length_drop,Nat.sub_mul]
      omega
    have shown := pair.symbols
    have rows := pair.rows
    have all := pair.many
    have low := pair.first
    unfold core.slice.Slice.as_chunks at chunked
    rw [ite_eq_right (by simp)] at chunked
    have cs := congrArg Prod.fst (same chunked)
    dsimp only at cs
    have total : chunks.val.length = st.records.len.val - st.first_global.val := by
      rw [← cs,Slice.from_val,List.length_ofFn,long]
      simp
    have entry (j : Nat) (lt : j < chunks.val.length) : chunks.val[j].val = field d.val (s.start + (st.first_global.val + j)*24) 24 := by
      subst cs
      simp only [Slice.from_val,List.getElem_ofFn,Array.from_val]
      have : j < st.records.len.val - st.first_global.val := by rw [← total]; exact lt
      have fits : j*24 + 24 ≤ (st.records.len.val - st.first_global.val)*24 := by
        have := Nat.mul_le_mul_right 24 (show j+1 ≤ _ from this)
        omega
      change field records.val (j*(24#usize : Std.Usize).val) (24#usize : Std.Usize).val = _
      rw [show (24#usize : Std.Usize).val = 24 by simp,place,field_field _ _ _ _ _ fits,Nat.add_mul,Nat.add_assoc]
    have even : st.records.len.val = raw.length := by omega
    have count := len
    rw [shown,List.length_drop,List.length_map,low] at count
    obtain ⟨l1,x1⟩ := List.forall₂_iff_get.mp hashed
    obtain ⟨l2,x2⟩ := List.forall₂_iff_get.mp flagged
    obtain ⟨l3,x3⟩ := List.forall₂_iff_get.mp kept
    refine List.forall₂_iff_get.mpr ⟨len.symm,fun j p q => ?_⟩
    have inside' := rows.fits
    have h1 : j < chunks.val.length := by omega
    have h2 : j < out.length := by omega
    have h3 : j < ms.metadata.val.length := by omega
    have there : st.first_global.val + j < raw.length := by omega
    obtain ⟨n,named,size⟩ := x1 j h1 h2
    obtain ⟨a1,a2,a3⟩ := x2 j h2 h3
    obtain ⟨b1,b2,b3⟩ := x3 j h3 q
    have label := (rows.row _ _ (List.getElem?_eq_getElem there)).label
    have word : nameOf chunks.val[j] = Sym.st_name raw[st.first_global.val + j] := by
      apply UScalar.eq_of_val_eq
      rw [label,name_value,entry j h1]
    have mine : (a.symbols.val.drop a.first_global.val)[j].st_name = Sym.st_name raw[st.first_global.val + j] := by
      simp only [shown,List.getElem_drop,List.getElem_map,low,first]
      unfold common; split <;> rfl
    simp only [List.get_eq_getElem] at named size a1 a2 a3 b1 b2 b3 ⊢
    rw [mine,← word]
    exact ⟨n,by rw [← b2,← b3,← a2,← a3]; exact named,by rw [← b1,← a1]; exact size⟩

#print axioms add_flagged
#print axioms native_reads
#print axioms scan_supplies
end bald_input_parse
