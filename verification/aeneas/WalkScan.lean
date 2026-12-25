import NativeScan
import ReturnsHeader
import ContentsRefuse

/-! The walk of an archive scan over the headers of a member: it hands the first symbol table of the member's own file to `scan_native_symbols`. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs)
open bald_input_scan (MemberScan Summary)
open bald_input_facts.member (GsymMeta)

variable {σ : Type} [Foreign σ] [Calls σ]
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

omit [Foreign σ] [Calls σ] in
/-- A record inside the table is found. -/
theorem got_some {d : Slice Std.U8} {p : Nat} {t : bald_binary_read.FixedRecordTable 64#usize} (at_ : TableAt d p t) {i : Std.Usize} (lt : i.val < t.len.val) :
    ∃ r, bald_binary_read.FixedRecordTable.get t i = ok (some r) := by
  have room : i.val * 64 + 64 ≤ t.len.val * 64 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  have fits := at_.fits
  simp only [show (64#usize : Std.Usize).val = 64 by simp] at fits
  have small := d.property
  obtain ⟨o,run⟩ := get_returns (t := t) (i := i) (.inl (by omega))
  cases o with
  | some r => exact ⟨r,run⟩
  | none =>
    exfalso
    unfold bald_binary_read.FixedRecordTable.get at run
    split at run
    · scalar_tac
    peel run with k mul
    have k_ : k.val = i.val * 64 := by
      have : k.val = i.val * (64#usize : Std.Usize).val := by
        have : i.val * (64#usize : Std.Usize).val ≤ d.val.length := by simp; omega
        product mul in_slice d
      simpa using this
    have short := record_none run
    rw [at_.bytes] at short
    simp [field] at short
    omega

/-- The record at the place of header `i` is that of section `i`. -/
theorem section_is {d : Slice Std.U8} {view i r} (of : ViewOf d view) (lt : i.val < view.section_headers.len.val)
    (here : r.bytes.val = (view.section_headers.bytes.val.drop (i.val*64)).take 64) : bald_elf64_view.Elf64View.section view i = ok (some ⟨r⟩) := by
  obtain ⟨r',got⟩ := got_some of.table lt
  obtain ⟨_,at_⟩ := row_ok of.table got
  have fits := of.table.fits
  have bytes_ := of.table.bytes
  simp only [show (64#usize : Std.Usize).val = 64 by simp] at fits bytes_ at_
  have room : i.val * 64 + 64 ≤ view.section_headers.len.val * 64 := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  have same_ : r = r' := by
    cases r; cases r'
    congr 1
    apply Array.eq_iff _ _ |>.mpr
    refine here.trans ?_
    have := at_.2
    simp only [show (64#usize : Std.Usize).val = 64 by simp] at this
    refine Eq.trans ?_ this.symm
    rw [bytes_]
    exact field_field _ _ _ _ _ room
  subst same_
  unfold bald_elf64_view.Elf64View.section
  rw [got]
  simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleFixedRecordA64SectionHeader.call_once,bald_elf64_view.SectionHeader.new]

/-! # One step -/

/-- The iterator over the numbered headers. -/
abbrev Headers_ := core.iter.adapters.enumerate.Enumerate (core.iter.adapters.map.Map (bald_binary_read.FixedRecordIter 64#usize)
  (bald_binary_read.FixedRecord 64#usize → Result bald_elf64_view.SectionHeader))

theorem advanced {it it' : Headers_} {o} (new_ : it.iter.f = bald_elf64_view.SectionHeader.new)
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorMap
      (bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord 64#usize)
      P.Insts.CoreOpsFunctionFnMutTupleFixedRecordA64SectionHeader) it = ok (o,it')) :
    o = none ∨ ∃ r, o = some (it.count,⟨r⟩) ∧ r.bytes.val = it.iter.iter.bytes.val.take 64 ∧ 64 ≤ it.iter.iter.bytes.val.length ∧
      it'.iter.f = it.iter.f ∧ it'.iter.iter.bytes.val = it.iter.iter.bytes.val.drop 64 ∧ it'.count.val = it.count.val + 1 := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.map.Map.next,
    bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord.next,core.slice.Slice.split_first_chunk] at h
  by_cases long : (64#usize : Std.Usize).val ≤ it.iter.iter.bytes.val.length
  · right
    simp only [dite_eq_left long,Std.bind_ok,core.option.Try.branch,P.Insts.CoreOpsFunctionFnMutTupleFixedRecordA64SectionHeader.call_mut,new_,
      bald_elf64_view.SectionHeader.new] at h
    peel h with q made
    peel made with p inner
    cases same inner
    cases same made
    peel h with n counted
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (same h)
    exact ⟨_,rfl,by simp,by simpa using long,new_.symm ▸ rfl,by simp,by rw [plus counted]; rfl⟩
  · left
    simp only [dite_eq_right long,Std.bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual] at h
    peel h with q made
    cases same made
    exact (Prod.mk.inj (same h)).1.symm

/-- The table that the walk keeps is a section of this file, and a symbol table. -/
def OfFile (view : bald_elf64_view.Elf64View) (t : bald_input_scan.Tables) : Prop :=
  ∀ i sh, t.symbols = some (i,sh) → bald_elf64_view.Elf64View.section view i = ok (some sh) ∧ bald_elf64_view.SectionHeader.section_type sh = ok 2#u32

theorem note_of_file {view t i sh b u} (held : OfFile view t) (here : bald_elf64_view.Elf64View.section view i = ok (some sh))
    (h : bald_input_scan.Tables.note t i sh = ok (b,u)) : OfFile view u := by
  unfold bald_input_scan.Tables.note at h
  peel h with ty type_
  peel h with q picked
  obtain ⟨o,o1,only_⟩ := q
  have symbols : OfFile view ⟨o,o1⟩ := by
    obtain ⟨is,picked⟩ | ⟨_,picked⟩ := tested picked
    · peel picked with q chosen
      obtain ⟨o2,o3⟩ := q
      cases same picked
      obtain ⟨_,chosen⟩ | ⟨_,chosen⟩ := tested chosen
      · peel chosen with o4 _f
        cases same chosen
        rintro j s ⟨rfl,rfl⟩
        exact ⟨here,by rw [type_,is]; simp [bald_elf_types.SHT_SYMTAB]⟩
      · cases same chosen
        exact held
    · cases same picked
      exact held
  dsimp only [Std.uncurry] at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with a _f
    peel h with a _f
    peel h with a _f
    peel h with a _f
    peel h with a _f
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h; exact symbols
    · cases same h; exact symbols
  · cases same h; exact symbols

/-- What the scan returns for a member without LTO: the rows of the symbol table of this file. -/
def FromFile (storage : bald_input_storage.LinkStorage (σ := σ)) (nm : Str) (d : Slice Std.U8) (view : bald_elf64_view.Elf64View) (lto : Bool)
    (r : core.result.Result MemberScan anyhow.Error) : Prop :=
  ∀ m, r = .Ok m → lto = false ∨ m.summary = .Native → ∃ found ext plain,
    (∀ i sh, found = some (i,sh) → bald_elf64_view.Elf64View.section view i = ok (some sh) ∧ bald_elf64_view.SectionHeader.section_type sh = ok 2#u32) ∧
    bald_input_scan.scan_native_symbols (σ := σ) storage nm d view found ext plain = ok (.Ok m.symbols)

omit [Calls σ] in
/-- The end of the walk, where nothing but the scan of the native symbols is left. -/
theorem native_tail {α : Type} {r : core.result.Result bald_input_facts.member.MemberSymbols anyhow.Error} {kind : Result Summary} {a b : Bool} {n : Std.U32}
    {y : ControlFlow α (core.result.Result MemberScan anyhow.Error × Bool × Std.U32)}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue ms =>
        let kind ← kind
        let ms1 ← MemberScan.new kind ms a b
        ok (done (core.result.Result.Ok ms1,false,n))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual MemberScan (core.convert.FromSame anyhow.Error) residual
        ok (done (r1,false,4#u32))) = ok y) : ∃ z, y = .done z ∧ ∀ m, z.1 = .Ok m → r = .Ok m.symbols := by
  peel h with cf go
  obtain ⟨ms,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · peel h with kind _k
    peel h with m made
    cases same h
    cases same made
    refine ⟨_,rfl,?_⟩
    rintro m ⟨⟩
    rfl
  · peel h with r1 back
    cases same h
    refine ⟨_,rfl,fun m is => ?_⟩
    dsimp only at is
    subst is
    exact (residual back).elim

set_option maxHeartbeats 1000000 in
theorem walk_native {lto : Bool} {storage : bald_input_storage.LinkStorage (σ := σ)} {nm keys} {d : Slice Std.U8} {view shstr prefetch special it t a b c e p syms z}
    (of : ViewOf d view) (new_ : it.iter.f = bald_elf64_view.SectionHeader.new) (zero : it.count.val = 0) (whole : it.iter.iter.bytes = view.section_headers.bytes)
    (empty : OfFile view t)
    (h : bald_input_scan.scan_member_impl_loop0 lto it storage nm keys d view.section_headers.bytes view.section_headers.len view.section_names
      view.section_table_offset view.object_type view.machine shstr prefetch special t a b c e p syms = ok z) : FromFile storage nm d view lto z.1 := by
  have fits := of.table.fits
  have bytes_ := of.table.bytes
  simp only [show (64#usize : Std.Usize).val = 64 by simp] at fits bytes_
  have long : view.section_headers.bytes.val.length = view.section_headers.len.val * 64 := by
    rw [bytes_,field,List.length_take,List.length_drop]; omega
  unfold bald_input_scan.scan_member_impl_loop0 at h
  refine loop_ok (fun x => x.1.iter.f = bald_elf64_view.SectionHeader.new ∧ x.1.iter.iter.bytes.val = view.section_headers.bytes.val.drop (x.1.count.val*64) ∧
      OfFile view x.2.1) (fun x => x.1.iter.iter.bytes.val.length) (fun z => FromFile storage nm d view lto z.1) ?_ ?_ _ _
    ⟨new_,by rw [zero,whole]; simp,empty⟩ h
  · rintro ⟨it,t,a,b,c,e,p,syms⟩ y ⟨new_,rest,held⟩ step
    dsimp only at new_ rest held step
    unfold bald_input_scan.scan_member_impl_loop0.body at step
    peel step with q next
    obtain ⟨o,it'⟩ := q
    rcases advanced new_ next with rfl | ⟨r,rfl,here,room,new',rest',count'⟩
    · dsimp only [Std.uncurry] at step
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · obtain ⟨is,step⟩ | ⟨_,step⟩ := tested step
        · peel step with b1 _e
          obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
          · peel step with b' _p
            peel step with r native
            obtain ⟨_,no,_⟩ := native_tail step
            cases no
          · peel step with o1 _g
            cases o1 with
            | none =>
              peel step with b' _p
              peel step with r native
              obtain ⟨_,no,_⟩ := native_tail step
              cases no
            | some ms =>
              peel step with m made
              cases same step
        · peel step with b' _p
          peel step with r native
          obtain ⟨_,no,_⟩ := native_tail step
          cases no
      · peel step with b' _p
        peel step with r native
        obtain ⟨_,no,_⟩ := native_tail step
        cases no
    · dsimp only [Std.uncurry] at step
      peel step with it2 same_
      have : it2 = it' := by
        obtain ⟨_,same_⟩ | ⟨_,same_⟩ := tested same_
        · peel same_ with _a _b
          peel same_ with _a _b
          exact (same same_).symm
        · exact (same same_).symm
      subst this
      peel step with n _n
      peel step with n' _n
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · peel step with a _a
        peel step with a _a
        peel step with a _a
        peel step with a _a
        peel step with a _a
        cases same step
      · peel step with o1 _n
        peel step with sp _n
        peel step with s2 _n
        peel step with found _n
        peel step with q noted
        obtain ⟨b1,t'⟩ := q
        cases same step
        rw [rest] at here rest' room
        have at_ := section_is of (r := r) (i := it.count) (by
          rw [List.length_drop,long] at room
          omega) here
        refine ⟨⟨new'.trans new_,?_,note_of_file held at_ noted⟩,?_⟩
        · dsimp only
          rw [rest',List.drop_drop,count']
          congr 1; omega
        · dsimp only
          rw [rest',rest,List.length_drop,List.length_drop]
          rw [List.length_drop] at room
          omega
  · rintro ⟨it,t,a,b,c,e,p,syms⟩ y ⟨new_,rest,held⟩ step
    dsimp only at new_ rest held step
    unfold bald_input_scan.scan_member_impl_loop0.body at step
    peel step with q next
    obtain ⟨o,it'⟩ := q
    rcases advanced new_ next with rfl | ⟨r,rfl,_⟩
    · dsimp only [Std.uncurry] at step
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · obtain ⟨is,step⟩ | ⟨_,step⟩ := tested step
        · peel step with b1 _e
          obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
          · peel step with b' _p
            peel step with r native
            obtain ⟨_,is,symbols⟩ := native_tail step
            cases is
            exact fun m ok_ _ => ⟨_,_,_,held,symbols m ok_ ▸ native⟩
          · peel step with o1 _g
            cases o1 with
            | none =>
              peel step with b' _p
              peel step with r native
              obtain ⟨_,is,symbols⟩ := native_tail step
              cases is
              exact fun m ok_ _ => ⟨_,_,_,held,symbols m ok_ ▸ native⟩
            | some ms =>
              peel step with m made
              cases same step
              cases same made
              rintro m ⟨⟩ (no | no)
              · rw [is] at no; cases no
              · cases no
        · peel step with b' _p
          peel step with r native
          obtain ⟨_,is,symbols⟩ := native_tail step
          cases is
          exact fun m ok_ _ => ⟨_,_,_,held,symbols m ok_ ▸ native⟩
      · peel step with b' _p
        peel step with r native
        obtain ⟨_,is,symbols⟩ := native_tail step
        cases is
        exact fun m ok_ _ => ⟨_,_,_,held,symbols m ok_ ▸ native⟩
    · dsimp only [Std.uncurry] at step
      peel step with it2 _s
      peel step with n _n
      peel step with n' _n
      obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
      · peel step with a _a
        peel step with a _a
        peel step with a _a
        peel step with a _a
        peel step with a _a
        cases same step
        rintro m ⟨⟩
      · peel step with o1 _n
        peel step with sp _n
        peel step with s2 _n
        peel step with found _n
        peel step with q noted
        cases same step

/-! # The whole scan -/

/-- An ELF file does not start like LLVM bitcode. -/
theorem no_bitcode {d : Slice Std.U8} {b} (magic : number (bytes d.val) 0 4 = 0x464c457f) (h : bald_input_scan.is_bitcode d = ok b) : b = false := by
  have other {p : Slice Std.U8} (long : p.val.length = 4) (start : p.val <+: d.val) (is : unsigned p.val ≠ 0x464c457f) : False := by
    obtain ⟨t,whole⟩ := start
    refine is ?_
    rw [← magic,LinkFields.number_unsigned _ _ _ (by rw [← whole,List.length_append]; omega),← whole,field,List.drop_zero,List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  unfold bald_input_scan.is_bitcode at h
  peel h with s made
  cases same made
  peel h with b1 one
  cases b1 with
  | true => exact (other (by simp [Array.to_slice]) (starts_ok one rfl) (by decide)).elim
  | false =>
    replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
    obtain ⟨_,h⟩ := h
    peel h with s made
    cases same made
    cases b with
    | true => exact (other (by simp [Array.to_slice]) (starts_ok h rfl) (by decide)).elim
    | false => rfl

/-- The rows that an archive scan returns for a member without LTO, and for every member if it is asked for the ordinary symbols, are those of the
symbol table of this very file. -/
theorem scan_from_file {lto : Bool} {par} {storage : bald_input_storage.LinkStorage (σ := σ)} {nm} {d : Slice Std.U8} {m f}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (h : bald_input_scan.scan_member_impl (σ := σ) lto par storage nm d = ok (.Ok m))
    (native : lto = false ∨ m.summary = .Native) : ∃ view found ext plain,
      bald_elf64_view.Elf64View.parse (σ := σ) d = ok (.Ok view) ∧
      (∀ i sh, found = some (i,sh) → bald_elf64_view.Elf64View.section view i = ok (some sh) ∧ bald_elf64_view.SectionHeader.section_type sh = ok 2#u32) ∧
      bald_input_scan.scan_native_symbols (σ := σ) storage nm d view found ext plain = ok (.Ok m.symbols) := by
  obtain ⟨head,_,_⟩ := header_of ok_
  have formal := formal_of ok_
  have start := head.start
  have count := head.count
  have plain_ : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  unfold bald_input_scan.scan_member_impl at h
  peel h with r _v
  pass h with u e
  peel h with so _v
  peel h with nhc _v
  peel h with keys _v
  peel h with b needs
  obtain rfl := native_needs plain_ needs
  obtain ⟨_,h⟩ | ⟨no,_⟩ := tested h
  swap
  · exact (no (by simp)).elim
  peel h with b1 bit
  obtain rfl := no_bitcode formal.magic bit
  obtain ⟨no,_⟩ | ⟨_,h⟩ := tested h
  · cases no
  peel h with r1 opened
  pass h with view e
  subst e
  have opened : bald_elf64_view.Elf64View.parse (σ := σ) d = ok (.Ok view) := by
    unfold bald_input_scan.checked_elf64_view at opened
    peel opened with r2 parsed
    cases r2 with
    | Ok v => cases same opened; exact parsed
    | Err x => cases x <;> reject opened
  have of := view_ok plain_.start plain_.count opened
  peel h with shstr _v
  peel h with n _v
  peel h with prefetch _v
  peel h with b2 _v
  peel h with special _v
  peel h with plain _v
  peel h with mp sections_
  unfold bald_elf64_view.Elf64View.sections bald_binary_read.FixedRecordTable.iter at sections_
  peel sections_ with fri made
  cases same made
  cases same sections_
  peel h with it it_
  cases same it_
  peel h with q walked
  obtain ⟨r2,b3,i4⟩ := q
  have made := walk_native of rfl rfl rfl (fun _ _ no => by cases no) walked
  have h : r2 = .Ok m := by
    dsimp only [Std.uncurry] at h
    repeat' split at h
    all_goals exact same h
  obtain ⟨found,ext,p,right,run⟩ := made m h native
  exact ⟨view,found,ext,p,opened,right,run⟩

/-- What the parser is given for a member of an archive: the rows that the scan of the same bytes returned. The member isn't an LTO object, or the scan was asked for the
ordinary symbols. Only flags may have changed since. This is assumed of the callers. -/
def Brought (storage : bald_input_storage.LinkStorage (σ := σ)) (options : ParseOptions (σ := σ)) (d : Slice Std.U8) : Prop :=
  ∀ m, options.prehashed_globals = some m → ∃ lto par nm scan, bald_input_scan.scan_member_impl (σ := σ) lto par storage nm d = ok (.Ok scan) ∧
    (lto = false ∨ scan.summary = .Native) ∧ Flagged scan.symbols.metadata.val m.val

/-- The scan of an archive supplies the right hash for each global of a member. -/
theorem member_supplies (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (brought : Brought storage options d) : ScanHolds storage options a :=
  scan_supplies layouts gnu run ok_ fun m there => by
    obtain ⟨lto,_,nm',scan,ran,native,kept⟩ := brought m there
    obtain ⟨view,found,ext,plain,opened,right,rows⟩ := scan_from_file ok_ ran native
    exact ⟨nm',view,found,ext,plain,_,opened,right,rows,kept⟩

#print axioms note_of_file
#print axioms scan_from_file
#print axioms member_supplies
end bald_input_parse
