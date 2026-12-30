import ParsePlainScan
import SectionSizes
import ReturnsMembers
import ReturnsRelocations
import ClassReturns
import ContentsReturns
import ObjectErrors

/-! The object parser returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo)
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_types (SectionId ComdatGroup ComdatGroupId)
open bald_input_parse_tables bald_input_parse_groups
-- Each overflow mode needs one of two tactics, and only one mode needs the bounds.
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Go over one call of a large function. -/
local macro "go " x:ident e:ident " by " t:tacticSeq : tactic =>
  `(tactic| (with_reducible_and_instances refine ParseReturns.step ?_ fun $x $e => ?_; focus (($t); done); try dsimp only))

variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

theorem comdats_returns {o : Object (σ := σ)} {ids : Slice SectionId} {record} (ids_ : Ids σ)
    (globals : o.symbols.symbols.val.length ≤ o.symbols.first_global.val + o.globals.val.length)
    (names : ∀ x ∈ o.headers.sections.val, x.sh_name.val < o.headers.shstrtab.val.length)
    {lld : Bool} (mode : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok lld)
    (few : o.headers.sections.val.length < 4294967296)
    (fits : ∀ x ∈ o.headers.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ o.headers.data.val.length)
    (groups : ∀ id ∈ ids.val, ∃ x, o.headers.sections.val[id.val]? = some x ∧ x.sh_type.val = 17)
    (count : ids.val.length < 4294967296) (roomy : ids.val.length * o.headers.data.val.length ≤ Std.Usize.max) :
    Returns (comdat_tables (σ := σ) o ids record) := by
  have groups' : ∀ id ∈ ids.val, ∀ x, o.headers.sections.val[id.val]? = some x → x.sh_type.val = 17 := by
    intro id mem x get
    obtain ⟨y,get',kind⟩ := groups id mem
    cases get.symm.trans get'
    exact kind
  unfold comdat_tables
  refine step value fun _ _ => ?_
  refine either (fun _ => by through) (fun _ => ?_)
  refine step ⟨_,mode⟩ fun b flag => ?_
  cases same (flag.symm.trans mode)
  refine step (places_returns fits groups roomy) fun r listed => ?_
  obtain ⟨ps,words⟩ := r
  have placed := places_ok fits groups' roomy listed
  have plain : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
  have placed' : Listing o.headers.data.val o.headers.sections.val lld ids.val (alloc.vec.Vec.deref ps).val words.val := by
    rw [plain]; exact placed
  refine step (copies_returns fits groups placed') fun kept copied => ?_
  obtain ⟨_,right⟩ := copies_ok fits groups' placed' copied
  have total : ps.val.length ≤ ids.val.length := by
    rw [← List.length_map (·.section),placed.sections]
    exact List.length_filter_le _ _
  have reads (n i : Std.Usize) (lt : n.val < (alloc.vec.Vec.len ps).val) : ∃ p, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Place) ps n = ok p ∧
      Returns (read_group (σ := σ) o i p kept) := by
    have lt : n.val < ps.val.length := by simpa using lt
    have mem : ps.val[n.val] ∈ ps.val := List.getElem_mem lt
    have chosen : ps.val[n.val].section ∈ ids.val := by
      have : ps.val[n.val].section ∈ ps.val.map (·.section) := List.mem_map_of_mem mem
      rw [placed.sections] at this
      exact (List.mem_filter.mp this).1
    obtain ⟨x,get,_⟩ := groups _ chosen
    refine ⟨ps.val[n.val],?_,read_returns globals names mode get fun start e => ?_⟩
    · simp only [alloc.vec.Vec.index]
      have lt' : n.val < ps.slice.val.length := by rwa [alloc.vec.Vec.val] at lt
      obtain ⟨r,run⟩ := slot_there (s := ps.slice) (i := n) lt'
      have := at_ok run
      rw [List.getElem?_eq_getElem lt'] at this
      have is : r = ps.val[n.val] := by simpa [alloc.vec.Vec.val] using (Option.some.inj this).symm
      subst is
      exact run
    · obtain ⟨y,get',_,le,_⟩ := right _ (by rw [plain]; exact mem) start e
      cases get.symm.trans get'
      have := (copies_ok fits groups' placed' copied).1
      omega
  have first {copy_} : Returns (bald_input_storage.LinkStorage.try_fill (σ := σ) copy_
      comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError o.storage (alloc.vec.Vec.len ps) (o,ps,kept)) := by
    refine fill_returns (fun i r g call => ?_) (fun i lt => ?_)
    · simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
      peel call with p at_
      peel call with r run
      cases same call
      rfl
    · obtain ⟨p,at_,run⟩ := reads i i lt
      simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut]
      refine step ⟨p,at_⟩ fun q at' => ?_
      cases same (at_.symm.trans at')
      refine step ?_ fun _ _ => value
      unfold group
      refine step run fun r _ => step branch fun cf _ => ?_
      cases cf with
      | Continue v => obtain ⟨_,_⟩ := v; exact value
      | Break _ => called
  have second {copy_} : Returns (bald_input_storage.LinkStorage.try_fill (σ := σ) copy_
      comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError o.storage (alloc.vec.Vec.len ps) (o,ps,kept)) := by
    refine fill_returns (fun i r g call => ?_) (fun i lt => ?_)
    · simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut] at call
      peel call with p at_
      peel call with r run
      cases same call
      rfl
    · obtain ⟨p,at_,run⟩ := reads i i lt
      simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut]
      refine step ⟨p,at_⟩ fun q at' => ?_
      cases same (at_.symm.trans at')
      refine step ?_ fun _ _ => value
      unfold group_row
      refine step run fun r _ => step branch fun cf _ => ?_
      cases cf with
      | Continue v => obtain ⟨_,_⟩ := v; exact value
      | Break _ => called
  refine step first fun r made => ?_
  refine step branch fun cf go => ?_
  obtain ⟨gs,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
  case inr => called
  have each_ := listed_ok made
  have size := each_.length_eq
  have shards_ : ∀ g ∈ gs.val, g.shard.val < 16 := by
    intro g mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨n,row,_,run⟩ := (List.forall₂_iff_get.mp each_).2 i (by omega) lt
    obtain ⟨_,_,_,_,_,_,keep⟩ := read_group_ok ids_ few run
    have := keep.shard
    simp only [List.get_eq_getElem] at this
    omega
  have sorted := sort_returns (σ := σ) (storage := o.storage) shards_ (by omega)
  refine either (fun _ => ?_) (fun _ => ?_)
  · refine step second fun r _ => step branch fun cf _ => ?_
    cases cf with
    | Continue _ => exact step sorted fun r _ => by obtain ⟨_,_⟩ := r; exact value
    | Break _ => called
  · exact step value fun _ _ => step sorted fun r _ => by obtain ⟨_,_⟩ := r; exact value

omit [Foreign σ] [Calls σ] [Quiet σ] in
/-- `any` returns if the test returns for each element and keeps what it captured. -/
theorem any_returns {T P : Type} {pred : core.ops.function.FnMut P T Bool} {l : Slice T} {p : P}
    (keeps : ∀ x r q, pred.call_mut p x = ok (r,q) → q = p) (h : ∀ x ∈ l.val, Returns (pred.call_mut p x)) :
    Returns (core.slice.iter.IteratorSliceIter.any pred ⟨l,0⟩ p) := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default
  exact step (find_returns keeps h) fun _ _ => value

omit [Calls σ] [Quiet σ] in
theorem slim_returns {storage} {nm : Str} {t : SymbolTables} {a b} (inside : Inside t.strtab t.symbols.val) :
    Returns (reject_slim_lto (σ := σ) storage nm t a b) := by
  unfold reject_slim_lto
  refine either (fun _ => value) (fun _ => either (fun _ => ?_) (fun _ => value))
  refine step value fun it start => ?_
  cases same start
  refine step (any_returns ?_ ?_) fun r _ => ?_
  · intro x r q run
    unfold reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool
      reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool.call_mut at run
    dsimp only at run
    peel run with s _s
    peel run with b _b
    exact (congrArg Prod.snd (same run)).symm
  · intro x mem
    unfold reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool
      reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool.call_mut
    exact step (c_str_returns) fun _ _ => step equal_returns fun _ _ => value
  · obtain ⟨b,_⟩ := r
    refine either (fun _ => ?_) (fun _ => value)
    through

omit [Quiet σ] in
/-- There is a row for each global. The rows of a relink cache are not checked, so this assumes it of them. -/
theorem rows_enough {keys} {t : SymbolTables} {lookup ready m} (metas : Metas keys t lookup ready m)
    (full : ∀ c, lookup.tables = some c → (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length) :
    t.symbols.val.length ≤ t.first_global.val + m.val.length := by
  have this (h : (t.symbols.val.drop t.first_global.val).length ≤ m.val.length) : t.symbols.val.length ≤ t.first_global.val + m.val.length := by
    rw [List.length_drop] at h; omega
  cases metas with
  | cached there eq => exact this (by rw [eq]; exact full _ there)
  | scanned _ _ len => exact this (Nat.le_of_eq len.symm)
  | fresh _ rows => exact this (Nat.le_of_eq rows.length_eq)

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem symtab_returns {nm : Str} {l : Slice Shdr} : Returns (bald_input_policy.missing_symtab nm l) := by
  unfold bald_input_policy.missing_symtab
  refine step value fun it start => ?_
  cases same start
  refine step (any_returns (fun _ _ _ _ => rfl) fun _ _ => ⟨_,rfl⟩) fun r _ => ?_
  obtain ⟨b,_⟩ := r
  exact either (fun _ => by through) fun _ => value

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem policy_returns {a b} : Returns (LtoPolicy.Insts.CoreCmpPartialEqLtoPolicy.eq a b) := by
  unfold LtoPolicy.Insts.CoreCmpPartialEqLtoPolicy.eq
  cases a <;> cases b <;> through

attribute [returns ↓] policy_returns

set_option maxHeartbeats 1000000 in
omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem unmarked_wide {d : Slice Std.U8} (unmarked : Relr.Elf.bytes (bytes d.val) 15 ≠ 1) : Wide d := fun x here is => unmarked (by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp here
  have one : Relr.Elf.number (bytes d.val) 15 1 = Relr.Elf.bytes (bytes d.val) 15 := by simp [Relr.Elf.number,Relr.Store.read,Relr.value]
  rw [← one,LinkFields.number_unsigned _ _ _ (by omega),Stub.single _ _ lt,e,is]
  rfl)

/-- The contents phase needs no foreign calls when the reference rules out all rewrite triggers. -/
theorem object_returns_by [QuietTables σ] [QuietClasses σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    {lld : Bool} (mode : options.lld = lld) (stored : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok lld)
    (named : lld = true → NoVersions σ d f) (explicit_ : lld = true → ∀ s ∈ f.sections, s.kind ≠ 9)
    (short : d.val.length < 4294967295) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (unmarked : Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (contents : QuietContents σ ∨ plainSections (bytes d.val) f = true) :
    Returns (object_file (σ := σ) par storage nm d options) := by
  obtain ⟨head,chosen,inside⟩ := header_of ok_
  have tables := LinkObjects.tables ok_
  have start := head.start
  have count := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  have room := d.property
  unfold object_file
  go thin_ thin by exact thin_returns
  with_reducible_and_instances refine either (fun _ => ?_) (fun _ => ?_)
  · through
  go so so_ by called
  go nhc nhc_ by called
  go keys keys_ by called
  go r parse by exact headers_returns layouts plain short
  go cf go_ by called
  obtain ⟨hs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
  case inr => dsimp only; called
  have headers := headers_ok layouts plain parse
  have in_ {i : Nat} {s} (h : f.sections[i]? = some s) : f.sections.toList[i]? = some s := by
    rwa [Array.getElem?_toList]
  have one : OneExtra hs.sections.val := by
    intro i j x y hx hy kx ky
    obtain ⟨_,rows⟩ := rows_agree headers tables
    obtain ⟨s,gs,_,rs⟩ := rows i x hx
    obtain ⟨w,gw,_,rw_⟩ := rows j y hy
    refine lone (l := f.sections.toList) (p := fun s => s.kind == 18) ?_ (in_ gs) (in_ gw)
      (by simp [← rs.kind,kx]) (by simp [← rw_.kind,ky])
    rcases chosen with ⟨st,_,_,extra,more⟩ | ⟨free,_⟩
    · cases extra with
      | none => rw [no_extra more]; simp
      | some t => rw [(extra_of more).1]; simp
    · have := List.all_eq_true.mp free s (List.mem_of_getElem? (in_ gs))
      simp [Relr.Elf.Objects.symbolIndependent,← rs.kind,kx] at this
  have table_ : hs.sections.val.length * 64 ≤ d.val.length := by
    have := headers.sections.fits
    omega
  have short_ : hs.shstrtab.val.length < 4294967295 := by
    have names := headers.names
    unfold NamesAt at names
    split at names
    · rw [names]
      simp
    · obtain ⟨_,_,_,whole,_⟩ := names
      rw [whole]
      simp only [Stub.field,List.length_take,List.length_drop]
      omega
  dsimp only
  go probe _p by called
  go r scan_ by exact scan_sections_returns one (by omega) (by omega) short_
  obtain ⟨r,hs'⟩ := r
  dsimp only [Std.uncurry]
  go cf go_ by called
  obtain ⟨walk,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
  case inr => dsimp only; called
  cases walk with
  | Lto => exact value
  | Unaligned => exact value
  | Object scan =>
    obtain ⟨⟨l,eq,repaired⟩,seen,checked⟩ := scan_ok one scan_
    have agree : Agree l.val f := agree_of headers tables repaired
    subst eq
    have small : l.val.length * 64 ≤ d.val.length := by rw [← repaired.length_eq]; exact table_
    have sized : ∀ x ∈ l.val, x.sh_type.val = 2 ∨ x.sh_type.val = 18 ∨ x.sh_type.val = 17 → x.sh_size.val ≤ d.val.length := by
      intro y mem kind
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨s,there,_,k,a,b,_⟩ := agree.rows _ _ get
      have := (inside s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there))).2
      rw [bytes_size,← k,← a,← b] at this
      omega
    dsimp only
    rw [mode]
    with_reducible_and_instances refine either (fun _ => ?_) (fun _ => ?_)
    on_goal 1 =>
      with_reducible_and_instances refine either (fun _ => ?_) (fun _ => ?_)
      on_goal 1 =>
        go r _r by exact symtab_returns
        go cf go_ by called
        cases cf
        case Break => dsimp only; called
    all_goals
      go r symbols by exact symbol_tables_returns layouts (fun on => (named on).unversioned headers.data agree) seen
      go cf go_ by called
      obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      have syms := tables_any layouts (by
        dsimp only
        rw [headers.ehdr.machine,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by have := formal_of ok_ |>.room; rw [bytes_size] at this; omega)]
        exact plain.machine) (by
        intro y mem kind
        dsimp only at mem ⊢
        rw [headers.data]
        exact sized y mem (by omega)) seen (fun on => .inr ((named on).unversioned headers.data agree)) symbols
      have syms : SymbolsOf d l.val scan t := by
        have := syms
        dsimp only at this
        rwa [headers.data] at this
      have names : Inside t.strtab t.symbols.val := by
        intro x mem
        obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
        exact ((names_inside ok_ agree seen syms).2 k x get).1
      have measured_ : scan.names.lengths.val.length = l.val.length := (scan_named short_ scan_).2
      have found : scan.groups.val.map (·.val) = (List.range l.val.length).filter fun i => (l.val[i]?).any (·.sh_type.val == 17) :=
        seen.groups (by dsimp only; omega)
      have some_ : scan.groups.val.length ≤ l.val.length := by
        rw [← List.length_map (·.val),found]
        exact (List.length_filter_le _ _).trans (by simp)
      have plain_ : (alloc.vec.Vec.deref scan.groups).val = scan.groups.val := by simp [alloc.vec.Vec.deref]
      go slim _s by called
      go r _r by exact slim_returns names
      go cf go_ by called
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      go r relocs by
        rw [headers.data]
        refine relocations_returns relas_ (fun x mem nine => ?_) (by have := formal_of ok_ |>.room; rw [bytes_size] at this; omega) plain.machine
          (unmarked_wide unmarked) ?_ ?_
        · cases lld with
          | false => exact stored
          | true =>
            obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
            obtain ⟨s,there,_,kind,_⟩ := agree.rows _ _ at_
            exact absurd (by omega) (explicit_ rfl s (Array.mem_of_getElem? there))
        · exact (Nat.mul_le_mul_right _ (by omega)).trans roomy
        · have := seen.enough
          rwa [List.take_length] at this
      go cf go_ by called
      obtain ⟨p,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      go sf _f by called
      go i1 _i by exact ParseReturns.cell (by simp [bald_elf_types.EI_WIDENED_ELF32])
      go r _r by
        rcases contents with quiet | clear
        · exact contents_returns
        · rw [ParsePlain.bypass]
          · exact value
          · exact ParsePlain.scan_plain headers tables one clear scan_
      go cf go_ by called
      obtain ⟨dec,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      go key key_ by called
      go cr _c by called
      go lookup looked by called
      go on _o by called
      go lens _l by unfold bald_input_section_classify.MeasuredNames.impl.lengths; exact value
      go lengths _n by unfold core.bool.Bool.then_some; split <;> exact value
      go gsym named by
        refine metadata_returns names syms.first fun hs' lengths' row eq some_ => ?_
        unfold core.bool.Bool.then_some at _n
        split at _n <;> cases same _n
        · cases eq
          refine standalone_returns some_ ?_
          simp only [bald_input_section_classify.MeasuredNames.impl.lengths] at _l
          cases same _l
          exact measured_
        · cases eq
      have metas := metas_ok named
      have rows := rows_enough metas fun c there => full ⟨_,_,usable_keyless key_,looked⟩ there
      go codes _v by called
      go sigs _w by
        unfold cached_signatures core.option.Option.map
        split
        · refine step ?_ fun _ _ => value
          simp only [cached_signatures.closure.Insts.CoreOpsFunctionFnOnceTupleCachedTablesShared1SliceGsymMeta.call_once]
          exact value
        · exact value
      go r listed by
        refine comdats_returns ids_ rows (fun x mem => by have := checked x mem; unfold Checked at this; exact Nat.lt_of_lt_of_eq this.1 (by simp)) stored (by dsimp only; omega) ?_ ?_ ?_ ?_
        · intro x mem kind
          dsimp only at mem ⊢
          rw [headers.data]
          exact sized x mem (by omega)
        · intro id mem
          dsimp only
          have : id.val ∈ scan.groups.val.map (·.val) := List.mem_map_of_mem (by rwa [plain_] at mem)
          rw [found] at this
          obtain ⟨here,kind⟩ := List.mem_filter.mp this
          have lt : id.val < l.val.length := List.mem_range.mp here
          rw [List.getElem?_eq_getElem lt] at kind
          exact ⟨_,List.getElem?_eq_getElem lt,by simpa using kind⟩
        · rw [plain_]
          omega
        · rw [plain_]
          dsimp only
          rw [headers.data]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) roomy
      go cf go_ by called
      obtain ⟨ct,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      go r classes by
        obtain ⟨is,long⟩ := scan_named short_ scan_
        refine classify_returns (fun i inside => ?_) (by rw [is,long])
        obtain ⟨_,_,_,_,_,_,there⟩ := reader_by (fun off => off ▸ stored) (by omega) (fun none_ j x here kind => by
          have := seen.rows none_ j x (List.getElem?_eq_some_iff.mp here).1 here
          unfold IsTable at kind
          omega) relocs
        unfold Returns
        exact there i (by rwa [is] at inside)
      go cf go_ by called
      obtain ⟨c,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go_
      case inr => dsimp only; called
      go i2 _i by exact ParseReturns.cell (by simp [bald_elf_types.EI_OSABI])
      iterate 5 go _x _y by called
      go _x _y by
        exact specified (group_bytes_ok (by
          have := (classify_sized classes)
          rwa [(scan_named short_ scan_).1] at this) (comdats_inside ids_ (by dsimp only; omega) listed))
      go _x _y by called
      go i3 _i by exact ParseReturns.cell (by simp [bald_elf_types.EI_TRANSCODED_MSB])
      through

/-- The same in GNU mode. -/
theorem object_returns_of_sections [QuietTables σ] [QuietClasses σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (short : d.val.length < 4294967295) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (unmarked : Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (contents : QuietContents σ ∨ plainSections (bytes d.val) f = true) :
    Returns (object_file (σ := σ) par storage nm d options) :=
  object_returns_by layouts relas_ ids_ gnu gnu_ nofun nofun short roomy full ok_ unmarked contents

/-- The parser returns in both modes for every file that the reference reads and that has no mark of a file converted from ELF32. In LLD mode
this leaves out files with versions in names and with REL tables. -/
theorem object_returns_any [QuietTables σ] [QuietClasses σ] [QuietContents σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    {lld : Bool} (mode : options.lld = lld) (stored : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok lld)
    (named : lld = true → NoVersions σ d f) (explicit_ : lld = true → ∀ s ∈ f.sections, s.kind ≠ 9)
    (short : d.val.length < 4294967295) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (unmarked : Relr.Elf.bytes (bytes d.val) 15 ≠ 1) :
    Returns (object_file (σ := σ) par storage nm d options) :=
  object_returns_by layouts relas_ ids_ mode stored named explicit_ short roomy full ok_ unmarked (.inl inferInstance)

/-- In GNU mode the parser returns for every file that the reference reads and that has no mark of a file converted from ELF32: it does not panic and it
ends. `Quiet`, `QuietTables`, `QuietClasses`
and `QuietContents` assume the same of the functions outside the translation. -/
theorem object_returns [QuietTables σ] [QuietClasses σ] [QuietContents σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (ids_ : Ids σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (short : d.val.length < 4294967295) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (full : ∀ {hs t r c}, Asked options hs t r → r.tables = some c →
      (t.symbols.val.drop t.first_global.val).length ≤ c.globals.val.length)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (unmarked : Relr.Elf.bytes (bytes d.val) 15 ≠ 1) :
    Returns (object_file (σ := σ) par storage nm d options) :=
  object_returns_of_sections layouts relas_ ids_ gnu gnu_ short roomy full ok_ unmarked (.inl inferInstance)

#print axioms object_returns
#print axioms object_returns_any
end bald_input_parse
