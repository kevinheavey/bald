import Straight
import LinkReferenceRefusal
import ParseHeadErrors

/-! What the parser refuses in the symbol table. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo Section)
open LinkReference.Equivalence (Malformed Enclosed Refusal)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The headers of the parser, after it repaired their alignments, and the sections of the reference. -/
structure Agree (l : List Shdr) (f : FileInfo) : Prop where
  count : l.length = f.sections.size
  rows : ∀ (i : Nat) x, l[i]? = some x → ∃ s, f.sections[i]? = some s ∧ s.index = i ∧ x.sh_type.val = s.kind ∧
    x.sh_offset.val = s.start ∧ x.sh_size.val = s.size ∧ x.sh_link.val = s.link ∧ x.sh_info.val = s.info ∧ x.sh_entsize.val = s.stride ∧
    x.sh_flags.val = s.flags

omit [Foreign σ] [Calls σ] in
theorem agree_of {d : Slice Std.U8} {hs f} {l : List Shdr} (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (repaired : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val l) : Agree l f := by
  obtain ⟨len,rows⟩ := rows_agree headers tables
  refine ⟨repaired.length_eq.symm.trans len,fun i y here => ?_⟩
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp here
  have lt' : i < hs.sections.val.length := by rw [repaired.length_eq]; exact lt
  obtain ⟨s,get,index,row⟩ := rows i _ (List.getElem?_eq_getElem lt')
  have same_ := same_kind ((List.forall₂_iff_get.mp repaired).2 i lt' lt)
  simp only [List.get_eq_getElem] at same_
  obtain ⟨_,b,c,d,e,g,h,k⟩ := same_
  exact ⟨s,get,index,by rw [b]; exact row.kind,by rw [d]; exact row.start,by rw [e]; exact row.size,
    by rw [g]; exact row.link,by rw [h]; exact row.info,by rw [k]; exact row.stride,by rw [c]; exact row.flags⟩

/-- A string table that the file holds is refused only if it has contents that do not start and end with a zero byte. -/
theorem names_refuse {nm : Str} {hs : Headers} {i e} {f : FileInfo} {s : Section} (agree : Agree hs.sections.val f)
    (get : f.sections[i.val]? = some s) (kind : s.kind = 3) (fits : s.start + s.size ≤ hs.data.val.length)
    (h : symbol_names nm hs i = ok (.Err e)) : s.size ≠ 0 ∧ ¬Enclosed (bytes hs.data.val) s := by
  have lt : i.val < hs.sections.val.length := by rw [agree.count]; exact (Array.getElem?_eq_some_iff.mp get).1
  have here := List.getElem?_eq_getElem lt
  obtain ⟨s',get',_,kind',start,size,_⟩ := agree.rows _ _ here
  cases get.symm.trans get'
  generalize hs.sections.val[i.val] = x at here kind' start size
  unfold symbol_names at h
  peel h with o got_
  cases got got_
  rw [here] at h
  dsimp only at h
  have strtab : x.sh_type = bald_elf_types.SHT_STRTAB := by
    apply UScalar.eq_of_val_eq
    rw [kind',kind]
    simp [bald_elf_types.SHT_STRTAB]
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by rw [strtab] at no; simp at no
  obtain ⟨_,h⟩ := h
  peel h with r data
  unfold bald_input_decompress.section_data at data
  replace data := (tested data).resolve_left fun ⟨no,_⟩ => by
    have : hs.sections.val.length ≤ i.val := no
    omega
  obtain ⟨_,data⟩ := data
  peel data with y index
  cases (at_ok index).symm.trans here
  replace data := (tested data).resolve_left fun ⟨no,_⟩ => by
    rw [strtab] at no; simp [bald_elf_types.SHT_NOBITS,bald_elf_types.SHT_STRTAB] at no
  obtain ⟨_,data⟩ := data
  peel data with o cut
  cases o with
  | none =>
    have := slice64_none cut
    omega
  | some w =>
    cases same data
    obtain ⟨_,eq⟩ := slice64_ok cut
    peel h with cf go
    cases same go
    unfold bald_elf_string_table.validate_elf_string_table at h
    peel h with b ends
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    · cases same h
    obtain rfl : b = false := by simpa using no
    peel h with b1 empty
    obtain ⟨_,h⟩ | ⟨some_,_⟩ := tested h
    · cases same h
    rw [start,size] at eq
    constructor
    · intro zero
      apply some_
      rw [← same empty]
      have : w.val = [] := by rw [eq,zero]; simp [field]
      simp [this]
    · intro enclosed
      apply unbounded ends
      rw [eq]
      exact enclosed_bounded fits enclosed

/-- The table of extended indices that the reference accepts has no fault. -/
theorem indices_fine (layouts : Layouts σ) {storage} {nm : Str} {hs : Headers} {x : Shdr} {n : Std.Usize} {e}
    (stride : x.sh_entsize.val = 4) (size : x.sh_size.val = n.val*4) (fits : x.sh_offset.val + x.sh_size.val ≤ hs.data.val.length)
    (h : extended_indices (σ := σ) storage nm hs x n = ok (.Err e)) : False := by
  have room := hs.data.property
  unfold extended_indices at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by
    have : x.sh_entsize = 4#u64 := UScalar.eq_of_val_eq (by rw [stride]; simp)
    rw [this] at no
    simp at no
  obtain ⟨_,h⟩ := h
  peel h with m rem
  replace h := (tested h).resolve_right fun ⟨no,_⟩ => no (by
    rw [← same rem]
    simp [size])
  obtain ⟨_,h⟩ := h
  peel h with q quot
  obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := 4#u64) (by decide)
  rw [eq] at quot
  cases same quot
  have four : (4#u64 : Std.U64).val = 4 := rfl
  rw [four,size] at times
  peel h with c cast
  cases same cast
  peel h with r rows
  peel h with r1 kept
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · obtain rfl := mapped kept
    obtain ⟨len,_⟩ := aligned_ok layouts.word rows (by decide)
    rw [narrowed (by omega)] at len
    obtain ⟨short,_⟩ | ⟨_,h⟩ := tested h
    · have : v.val.length < n.val := short
      omega
    · cases same h
  · obtain ⟨_,rfl⟩ := unmapped kept
    have := aligned_err layouts.word rows
    rw [narrowed (by omega)] at this
    omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
omit [Foreign σ] [Calls σ] in
theorem binding_ok {x : Sym} {b} (h : bald_elf_abi.Sym.binding x = ok b) : b.val = x.st_info.val / 16 := by
  have shift : bald_elf_abi.Sym.binding x = ok ⟨x.st_info.bv >>> 4⟩ := by
    unfold bald_elf_abi.Sym.binding
    first
      | exact Straight.shr _ _ (by decide)
      | rfl
  cases same (shift.symm.trans h)
  show (x.st_info.bv >>> 4).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

/-- A symbol that the parser refuses, for these names, extended indices, first global symbol and number of sections. -/
def Faulty (names : Slice Std.U8) (ext : Slice Std.U32) (first count k : Nat) (x : Sym) : Prop :=
  (k ≠ 0 ∧ first ≤ k ∧ x.st_info.val / 16 = 0) ∨
  names.val.length ≤ x.st_name.val ∨
  (k ≠ 0 ∧ x.st_info.val / 16 = 0 ∧ (x.st_shndx.val = 0xfff2 ∨ x.st_shndx.val = 0xff02)) ∨
  (x.st_shndx.val = 0xffff ∧ ∀ v, ext.val[k]? = some v → count ≤ v.val) ∨
  (x.st_shndx.val < 0xff00 ∧ x.st_shndx.val ≠ 0 ∧ count ≤ x.st_shndx.val)

/-- What only LLD refuses: a global symbol before the first one, a binding that the specification does not have, and a
tentative definition with an alignment that is no power of two. -/
def Strict (first k : Nat) (x : Sym) : Prop :=
  (k ≠ 0 ∧ k < first ∧ x.st_info.val / 16 ≠ 0) ∨
  (3 ≤ x.st_info.val / 16 ∧ x.st_info.val / 16 < 10) ∨
  (x.st_shndx.val = 0xfff2 ∧ ∀ n < 32, x.st_value.val ≠ 2^n)

omit [Foreign σ] [Calls σ] in
/-- The short check excludes the symbol errors of both validation modes. -/
theorem ordinary_valid {r : SymbolRules} {i x} (h : SymbolRules.ordinary r i x = ok true) :
    ¬Faulty r.strtab r.shndx_ext r.first_global.val r.sections.val i.val x ∧ ¬Strict r.first_global.val i.val x := by
  obtain ⟨low,_,inside⟩ := ordinary_symbol h
  unfold SymbolRules.ordinary at h
  peel h with b bound
  need h with accepted
  peel h with _t _kind
  need h with _type
  peel h with _v _op
  need h with _small
  need h with _low
  peel h with n cast
  need h with placed
  peel h with _a _name
  need h with _here
  peel h with b' again
  cases same (bound.symm.trans again)
  have short : x.st_info.val / 16 < 3 := by rw [← binding_ok bound]; exact accepted
  have section_bound : x.st_shndx.val < r.sections.val := by
    rw [← same cast] at placed
    have : (UScalar.cast .Usize x.st_shndx : Std.Usize).val < r.sections.val := placed
    rwa [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)] at this
  have equiv : (i < r.first_global) = (b = bald_elf_types.STB_LOCAL) := of_decide_eq_true (same h)
  have partition : i.val < r.first_global.val ↔ x.st_info.val / 16 = 0 := by
    rw [← binding_ok bound]
    change i < r.first_global ↔ _
    rw [equiv]
    exact ⟨fun eq => by rw [eq]; simp [bald_elf_types.STB_LOCAL],
      fun eq => UScalar.eq_of_val_eq (by rw [eq]; simp [bald_elf_types.STB_LOCAL])⟩
  unfold Faulty Strict
  omega

#print axioms ordinary_valid

/-- The range that `symbol` refuses. -/
theorem bindings_ok {b : Std.U8} (h : core.ops.range.Range.contains core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 core.cmp.PartialOrdU8
    { start := 3#u8, «end» := 10#u8 } b = ok true) : 3 ≤ b.val ∧ b.val < 10 := by
  by_cases low : 3 ≤ b.val
  · refine ⟨low,?_⟩
    simpa [core.ops.range.Range.contains,core.cmp.impls.PartialOrdU8.le,core.cmp.impls.PartialOrdU8.lt,Nat.not_lt.mpr low] using h
  · simp [core.ops.range.Range.contains,core.cmp.impls.PartialOrdU8.le,core.cmp.impls.PartialOrdU8.lt,Nat.not_le.mp low] at h

theorem policy_refuses {nm : Str} {x : Sym} {e} (h : bald_input_policy.symbol nm x = ok (.Err e)) (first k : Nat) : Strict first k x := by
  unfold bald_input_policy.symbol at h
  peel h with b bind
  have b_ := binding_ok bind
  peel h with c ranged
  obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
  · subst yes
    have both := bindings_ok ranged
    rw [b_] at both
    exact .inr (.inl both)
  obtain ⟨common_,h⟩ | ⟨_,h⟩ := tested h
  case inr => cases same h
  refine .inr (.inr ⟨by rw [common_]; simp [bald_elf_types.SHN_COMMON],fun n small is => ?_⟩)
  peel h with p power
  have power : decide (x.st_value.val.isPowerOfTwo) = p := by simpa [core.num.U64.is_power_of_two,UScalar.is_power_of_two] using power
  have two : x.st_value.val.isPowerOfTwo := ⟨n,is⟩
  have yes : p = true := by rw [← power]; exact decide_eq_true two
  subst yes
  replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
  obtain ⟨_,h⟩ := h
  peel h with top max
  obtain ⟨big,_⟩ | ⟨_,h⟩ := tested h
  case inr => cases same h
  rw [← same max] at big
  have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val < x.st_value.val := big
  rw [show (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 4294967295 by decide,is] at this
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show n ≤ 31 by omega)
  omega

/-- `check` refuses a symbol only for these faults. -/
theorem check_refuses_any {lld : Bool} {rules : SymbolRules} {nm : Str} {i : Std.Usize} {x} {f g : SymbolFacts} {e}
    (h : SymbolRules.check lld rules nm i x f = ok (.Err e,g)) :
    Faulty rules.strtab rules.shndx_ext rules.first_global.val rules.sections.val i.val x ∨ (lld = true ∧ Strict rules.first_global.val i.val x) := by
  obtain ⟨⟨_,eq⟩,_⟩ | h := check_path h
  · cases eq
  unfold SymbolRules.check_special at h
  have local_ {b : Std.U8} (l : b = bald_elf_types.STB_LOCAL) : b.val = 0 := by rw [l]; simp [bald_elf_types.STB_LOCAL]
  have first_ (no : (i != 0#usize) = true) : i.val ≠ 0 := by
    have : ¬i = 0#usize := by simpa using no
    scalar_tac
  obtain ⟨on,h⟩ | ⟨_,h⟩ := tested h
  on_goal 1 =>
    peel h with r asked
    peel h with cf go
    obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => exact .inr ⟨on,policy_refuses asked _ _⟩
  all_goals
    peel h with sf _sf
    peel h with b wrong
    obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
    · subst yes
      unfold SymbolRules.misplaced at wrong
      peel wrong with b bind
      obtain ⟨some_,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => cases same wrong
      have early (wrong : (if lld = true then if i < rules.first_global then ok (decide ¬b = bald_elf_types.STB_LOCAL) else ok false else ok false) = ok true) :
          lld = true ∧ Strict rules.first_global.val i.val x := by
        obtain ⟨on,wrong⟩ | ⟨_,wrong⟩ := tested wrong
        case inr => cases same wrong
        obtain ⟨before,wrong⟩ | ⟨_,wrong⟩ := tested wrong
        case inr => cases same wrong
        refine ⟨on,.inl ⟨first_ some_,before,fun zero => ?_⟩⟩
        have : b = bald_elf_types.STB_LOCAL := UScalar.eq_of_val_eq (by rw [binding_ok bind,zero]; simp [bald_elf_types.STB_LOCAL])
        simp [this] at wrong
      obtain ⟨past,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => exact .inr (early wrong)
      obtain ⟨l,_⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => exact .inr (early wrong)
      exact .inl (.inl ⟨first_ some_,past,by rw [← binding_ok bind]; exact local_ l⟩)
    peel h with n cast
    obtain ⟨far,_⟩ | ⟨_,h⟩ := tested h
    · refine .inl (.inr (.inl ?_))
      rw [← same cast] at far
      have : rules.strtab.val.length ≤ (UScalar.cast .Usize x.st_name : Usize).val := far
      rwa [widened] at this
    peel h with b1 wrong
    obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
    · subst yes
      refine .inl (.inr (.inr (.inl ?_)))
      unfold SymbolRules.local_common at wrong
      obtain ⟨_,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => cases same wrong
      obtain ⟨some_,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => cases same wrong
      peel wrong with b bind
      obtain ⟨l,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      case inr => cases same wrong
      refine ⟨first_ some_,by rw [← binding_ok bind]; exact local_ l,?_⟩
      obtain ⟨c,_⟩ | ⟨_,wrong⟩ := tested wrong
      · exact .inl (by rw [c]; simp [bald_elf_types.SHN_COMMON])
      · unfold SymbolRules.large_common at wrong
        obtain ⟨c,_⟩ | ⟨_,wrong⟩ := tested wrong
        · exact .inr (by rw [c]; rfl)
        · cases same wrong
    peel h with b2 wrong
    obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
    · subst yes
      refine .inl (.inr (.inr (.inr ?_)))
      unfold SymbolRules.outside at wrong
      obtain ⟨c,wrong⟩ | ⟨_,wrong⟩ := tested wrong
      · refine .inl ⟨by rw [c]; simp [bald_elf_types.SHN_XINDEX],fun v there => ?_⟩
        peel wrong with o get
        cases got get
        rw [there] at wrong
        simp only [core.option.Option.is_none_or,
          SymbolRules.outside.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U32Bool.call_once] at wrong
        peel wrong with w cast
        rw [← same cast] at wrong
        have : rules.sections.val ≤ (UScalar.cast .Usize v : Usize).val := by simpa using wrong
        rwa [widened] at this
      · obtain ⟨low,wrong⟩ | ⟨_,wrong⟩ := tested wrong
        case inr => cases same wrong
        obtain ⟨some_,wrong⟩ | ⟨_,wrong⟩ := tested wrong
        case inr => cases same wrong
        refine .inr ⟨?_,?_,?_⟩
        · have : x.st_shndx.val < (bald_elf_types.SHN_LORESERVE).val := low
          simpa [bald_elf_types.SHN_LORESERVE] using this
        · intro zero
          have : x.st_shndx = bald_elf_types.SHN_UNDEF := UScalar.eq_of_val_eq (by rw [zero]; simp [bald_elf_types.SHN_UNDEF])
          rw [this] at some_
          simp at some_
        · peel wrong with w cast
          rw [← same cast] at wrong
          have : rules.sections.val ≤ (UScalar.cast .Usize x.st_shndx : Usize).val := by simpa using wrong
          rwa [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)] at this
    peel h with g1 _n
    cases same h

theorem check_refuses {rules : SymbolRules} {nm : Str} {i : Std.Usize} {x} {f g : SymbolFacts} {e}
    (h : SymbolRules.check false rules nm i x f = ok (.Err e,g)) :
    Faulty rules.strtab rules.shndx_ext rules.first_global.val rules.sections.val i.val x :=
  (check_refuses_any h).resolve_right fun no => by cases no.1

#print axioms check_refuses

theorem symbols_refuse {nm : Str} {names ext first count m bits it f g r} {l : Slice Sym} (at_ : Before l 0 it)
    {lld : Bool} (h : parse_symbol_tables_loop0 (σ := σ) lld it nm names ext f first count m bits = ok (g,some r)) :
    ∃ (k : Nat) (x : Sym), l.val[k]? = some x ∧ (Faulty names ext first.val count.val k x ∨ (lld = true ∧ Strict first.val k x)) := by
  unfold parse_symbol_tables_loop0 at h
  refine loop_ok (fun p => ∃ k, Before l k p.1) (fun p => l.val.length - p.1.count.val)
    (fun z => ∀ r, z.2 = some r → ∃ (k : Nat) (x : Sym), l.val[k]? = some x ∧ (Faulty names ext first.val count.val k x ∨ (lld = true ∧ Strict first.val k x)))
    ?_ ?_ _ _ ⟨0,at_⟩ h r rfl
  · rintro ⟨it,f⟩ y ⟨k,at_⟩ step
    unfold parse_symbol_tables_loop0.body at step
    peel step with r next_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ next_
    · cases same step
    peel step with r _c
    obtain ⟨r,f1⟩ := r
    peel step with c go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same step
      refine ⟨⟨k+1,at'⟩,?_⟩
      have a : it.count.val = k := at_.2
      have b : it'.count.val = k+1 := at'.2
      have := (List.getElem?_eq_some_iff.mp here).1
      dsimp only
      omega
    · peel step with r _r
      cases same step
  · rintro ⟨it,f⟩ z ⟨k,at_⟩ step
    unfold parse_symbol_tables_loop0.body at step
    peel step with r next_
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨i,x,rfl,pos,here,_⟩ := next_ok at_ next_
    · cases same step
      intro _ e
      cases e
    peel step with r check
    obtain ⟨r,f1⟩ := r
    peel step with c go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same step
    · exact fun _ _ => ⟨k,x,here,pos ▸ check_refuses_any check⟩

omit [Foreign σ] [Calls σ] in
/-- The reference takes only section numbers below the number of sections. -/
theorem resolved_inside {b : ByteArray} {extra : Option Section} {i raw sect : Nat}
    (h : Relr.Elf.Objects.resolveIndex b extra i raw = .ok sect) :
    (raw = 0xffff → sect < Relr.Elf.Objects.sectionCount b) ∧ (raw < 0xff00 → raw < Relr.Elf.Objects.sectionCount b) := by
  unfold Relr.Elf.Objects.resolveIndex at h
  dsimp only at h
  split at h
  · rename_i eq
    obtain ⟨_,check,h⟩ := LinkObjects.bind_read h
    have check := LinkObjects.checked check
    simp only [pure,Except.pure,Except.ok.injEq] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    have : raw = 0xffff := by simpa using eq
    exact ⟨fun _ => h ▸ check.2,fun _ => by omega⟩
  · rename_i ne
    have ne : raw ≠ 0xffff := by simpa using ne
    refine ⟨fun e => (ne e).elim,fun low => ?_⟩
    obtain ⟨_,_,h⟩ := LinkObjects.bind_read h
    rw [ite_eq_left low] at h
    obtain ⟨_,check,_⟩ := LinkObjects.bind_read h
    simpa using LinkObjects.checked check

omit [Foreign σ] [Calls σ] in
/-- The list of malformed objects names every reason to refuse a symbol. -/
theorem faulty_malformed {d : Slice Std.U8} {f : FileInfo} {st : Section} {extra} {raw : List Sym} {names ext} {k : Nat} {x : Sym}
    (tables : LinkObjects.Tables (bytes d.val) f) (kind : number (bytes d.val) 16 2 = 1)
    (table : f.sections[f.table]? = some st) (numbered : f.table ≠ 0)
    (more : Relr.Elf.Objects.indexTable (bytes d.val) f.sections st = .ok extra)
    (many : raw.length = f.symbols.size) (rows : Table 24 SymOf d.val st.start raw)
    (strings : ∃ s, f.sections[st.link]? = some s ∧ ((names.val = field d.val s.start s.size ∧ s.start + s.size ≤ d.val.length) ∨ s.size = 0))
    (extended : ∀ t, extra = some t → raw.length ≤ ext.val.length ∧ Table 4 (fun l x => x.val = unsigned l) d.val t.start ext.val)
    (here : raw[k]? = some x) (bad : Faulty names ext st.info f.sections.size k x) : Malformed (bytes d.val) f := by
  have lt : k < f.symbols.size := by rw [← many]; exact (List.getElem?_eq_some_iff.mp here).1
  have there := Array.getElem?_eq_getElem lt
  generalize f.symbols[k] = s at there
  have row := rows.row k x here
  have room := rows.fits
  have fits : st.start + k*24 + 24 ≤ d.val.length := by
    have : k*24 + 24 ≤ raw.length*24 := by omega
    omega
  obtain ⟨st',strings',get',_,_,gets,_,srow,_⟩ := tables.symbol there
  cases table.symm.trans get'
  obtain ⟨strings'',gets',whole⟩ := strings
  cases gets.symm.trans gets'
  unfold LinkObjects.SymbolRow at srow
  dsimp only at srow
  generalize st.start + k*24 = p at srow row fits
  obtain ⟨_,spelled,ix,info,_⟩ := srow
  have label := row.label.trans (cell fits (by decide))
  have rawIndex := row.sect.trans (cell fits (by decide))
  have info_ : x.st_info.val = s.info := (row.info.trans (cell fits (by decide))).trans info.symm
  have ix := tables.index ix
  rw [kind,ite_eq_left (by rfl)] at ix
  obtain ⟨extra',ix',res⟩ := ix
  cases more.symm.trans ix'
  rw [← rawIndex] at res
  obtain ⟨_,after,local_⟩ | far | ⟨some_,local_,common_⟩ | ⟨escape,none_⟩ | ⟨low,_,high⟩ := bad
  · refine .mixed numbered ?_
    by_contra yes
    have yes : LinkObjects.orderedBindings f = true := by simpa using yes
    unfold LinkObjects.orderedBindings LinkObjects.firstNonlocal at yes
    rw [table] at yes
    simp only [Option.map_some,Option.getD_some,Bool.and_eq_true] at yes
    have := List.all_eq_true.mp yes.2 (k,s)
      (List.mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact there))
    simp only [beq_iff_eq] at this
    have zero : s.binding = 0 := by rw [Relr.Elf.Objects.Symbol.binding,← info_]; exact local_
    rw [zero] at this
    simp at this
    omega
  · exfalso
    obtain ⟨_,below,_⟩ := spelled
    rw [label] at far
    obtain ⟨whole,inside⟩ | zero := whole
    · rw [whole] at far
      simp [field] at far
      omega
    · omega
  · refine .localCommon there some_ (by rw [Relr.Elf.Objects.Symbol.binding,← info_]; exact local_) ?_
    rw [LinkIndex.isCommon_iff]
    obtain ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,eq⟩ := resolved res
    · omega
    · omega
    · rw [eq]
      rcases common_ with e | e <;> rw [e] <;> simp [LinkIndex.inputCommon,LinkIndex.inputLargeCommon]
  · exfalso
    have inside := (resolved_inside res).1 escape
    obtain ⟨_,_,t,rfl,eq⟩ | ⟨_,_⟩ | ⟨_,_⟩ := resolved res
    · obtain ⟨enough,words⟩ := extended t rfl
      have le : k < ext.val.length := by omega
      have := none_ _ (List.getElem?_eq_getElem le)
      have word := words.row k _ (List.getElem?_eq_getElem le)
      have fit := words.fits
      rw [word,← LinkFields.number_unsigned _ _ _ (by omega),Nat.mul_comm k 4,← eq,tables.1] at this
      omega
    · omega
    · omega
  · exfalso
    have := (resolved_inside res).2 low
    rw [tables.1] at high
    omega

omit [Foreign σ] [Calls σ] in
/-- The list of LLD mode names what only LLD refuses. -/
theorem strict_refusal {d : Slice Std.U8} {f : FileInfo} {st : Section} {raw : List Sym} {k : Nat} {x : Sym}
    (tables : LinkObjects.Tables (bytes d.val) f) (kind : number (bytes d.val) 16 2 = 1)
    (table : f.sections[f.table]? = some st) (numbered : f.table ≠ 0)
    (many : raw.length = f.symbols.size) (rows : Table 24 SymOf d.val st.start raw)
    (here : raw[k]? = some x) (bad : Strict st.info k x) : Refusal true (bytes d.val) f := by
  have lt : k < f.symbols.size := by rw [← many]; exact (List.getElem?_eq_some_iff.mp here).1
  have there := Array.getElem?_eq_getElem lt
  have member : f.symbols[k] ∈ f.symbols := Array.getElem_mem lt
  generalize f.symbols[k] = s at there member
  have row := rows.row k x here
  have room := rows.fits
  have fits : st.start + k*24 + 24 ≤ d.val.length := by
    have : k*24 + 24 ≤ raw.length*24 := by omega
    omega
  obtain ⟨st',strings',get',_,_,gets,_,srow,_⟩ := tables.symbol there
  cases table.symm.trans get'
  unfold LinkObjects.SymbolRow at srow
  dsimp only at srow
  generalize st.start + k*24 = p at srow row fits
  obtain ⟨_,spelled,ix,info,_,value_,_⟩ := srow
  have rawIndex := row.sect.trans (cell fits (by decide))
  have info_ : x.st_info.val = s.info := (row.info.trans (cell fits (by decide))).trans info.symm
  have value_ : x.st_value.val = s.value := (row.value.trans (cell fits (by decide))).trans value_.symm
  obtain ⟨some_,before,global⟩ | ⟨low,high⟩ | ⟨common_,odd⟩ := bad
  · refine .malformed (.mixed numbered ?_)
    by_contra yes
    have yes : LinkObjects.orderedBindings f = true := by simpa using yes
    unfold LinkObjects.orderedBindings LinkObjects.firstNonlocal at yes
    rw [table] at yes
    simp only [Option.map_some,Option.getD_some,Bool.and_eq_true] at yes
    have := List.all_eq_true.mp yes.2 (k,s)
      (List.mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact there))
    simp only [beq_iff_eq] at this
    have other : s.binding ≠ 0 := by rw [Relr.Elf.Objects.Symbol.binding,← info_]; exact global
    simp [before,other] at this
  · exact .binding rfl member (by rw [Relr.Elf.Objects.Symbol.binding,← info_]; exact low) (by rw [Relr.Elf.Objects.Symbol.binding,← info_]; exact high)
  · refine .common rfl member ?_ (fun n small => by rw [← value_]; exact odd n small)
    have ix := tables.index ix
    rw [kind,ite_eq_left (by rfl)] at ix
    obtain ⟨extra',ix',res⟩ := ix
    rw [← rawIndex,common_] at res
    obtain ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,eq⟩ := resolved res
    · omega
    · omega
    · rw [eq]; simp [LinkIndex.inputCommon]

/-- What follows in the parser returns no error. -/
local macro "settled " h:ident : tactic => `(tactic| repeat' first
  | cases same $h
  | (replace $h := bind_ok.mp $h; obtain ⟨_,_,$h⟩ := $h)
  | split at $h:ident)

/-- Reading the symbols returns an error only for a malformed object, or for one that LLD refuses in LLD mode. -/
theorem tables_refuse (layouts : Layouts σ) {par storage} {nm : Str} {hs : Headers} {scan rows e} {d : Slice Std.U8} {f}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (data : hs.data = d) (agree : Agree hs.sections.val f)
    (seen : Seen hs.sections.val hs.sections.val.length scan)
    {lld : Bool} (h : symbol_tables (σ := σ) par storage nm hs scan lld rows = ok (.Err e)) : Refusal lld (bytes d.val) f := by
  obtain ⟨head,chosen,_⟩ := header_of ok_
  have tables := LinkObjects.tables ok_
  have small := d.property
  unfold symbol_tables at h
  replace h : parse_symbol_tables (σ := σ) lld par storage nm hs scan rows = ok (.Err e) := by
    obtain ⟨on,h⟩ | ⟨off,h⟩ := tested h
    · rw [on]; exact h
    · rw [show lld = false by simpa using off]; exact h
  unfold parse_symbol_tables at h
  peel h with e1 _1
  peel h with e2 _2
  cases same _2
  peel h with e3 _3
  cases same _3
  peel h with found start
  cases table : scan.symtab with
  | none =>
    exfalso
    rw [table] at h
    dsimp only at h
    peel h with r _r
    peel h with v _v
    settled h
  | some i =>
    rw [table] at h
    dsimp only at h
    peel h with x at_
    have here := at_ok at_
    obtain ⟨_,z,get,kind⟩ := seen.table i table
    cases here.symm.trans get
    obtain ⟨st,slot,index,kind_,from_,size_,link_,info_,stride_,_⟩ := agree.rows _ _ here
    have kind2 : st.kind = 2 := by rw [← kind_]; exact kind
    -- It is the table that the reference chose.
    obtain ⟨st',only_,chosen_,extra,more⟩ | ⟨free,_⟩ := chosen
    case inr =>
      have := List.all_eq_true.mp free st (Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot))
      simp [Relr.Elf.Objects.symbolIndependent,kind2] at this
    have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot),by simp [kind2]⟩
    rw [only_] at mem
    obtain rfl : st = st' := by simpa using mem
    have table_ : f.sections[f.table]? = some st := by rw [← chosen_,index]; exact slot
    have numbered : f.table ≠ 0 := by
      intro zero
      have := ((header_of ok_).2.2 st (Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot))).1 (chosen_.trans zero)
      omega
    obtain ⟨sc,_,_,st',strings,get',_,format,extent,gets,_,fits',many,_⟩ := id tables
    cases table_.symm.trans get'
    obtain ⟨_,stride,strkind⟩ | ⟨zero,_⟩ := format
    case inr => exact (numbered zero).elim
    rw [ite_eq_left kind2] at many
    rw [bytes_size] at extent fits'
    peel h with n size
    have size := layouts.sym.size n size
    have wide : (UScalar.cast .U64 n : Std.U64).val = 24 := by rw [widened64,size]
    peel h with n1 cast
    cases same cast
    replace h := (tested h).resolve_left fun ⟨no,_⟩ => by
      have : x.sh_entsize = UScalar.cast .U64 n := UScalar.eq_of_val_eq (by rw [wide,stride_,stride])
      rw [this] at no
      simp at no
    obtain ⟨_,h⟩ := h
    peel h with n1 cast
    cases same cast
    peel h with b whole
    replace h := (tested h).resolve_right fun ⟨no,_⟩ => no (by
      rw [← same whole,wide,size_,← many]
      simp)
    obtain ⟨_,h⟩ := h
    peel h with n1 cast
    cases same cast
    peel h with q quot
    obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := UScalar.cast .U64 n) (by rw [wide]; decide)
    rw [eq] at quot
    cases same quot
    rw [wide,size_,← many,Nat.mul_div_cancel _ (by omega)] at times
    peel h with c cast
    cases same cast
    peel h with r rows
    peel h with r1 kept
    peel h with cf go
    obtain ⟨raw,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      obtain ⟨_,rfl⟩ := unmapped kept
      have := aligned_err layouts.sym rows
      rw [narrowed (by omega),data] at this
      omega
    obtain rfl := mapped kept
    obtain ⟨len,tab⟩ := aligned_ok layouts.sym rows (by decide)
    rw [narrowed (by omega),times] at len
    rw [data,from_] at tab
    peel h with fg cast
    cases same cast
    obtain ⟨past,_⟩ | ⟨_,h⟩ := tested h
    · refine .malformed (.mixed numbered ?_)
      have past : (UScalar.cast .Usize q : Usize).val < (UScalar.cast .Usize x.sh_info : Usize).val := past
      rw [narrowed (by omega),widened,times,info_] at past
      unfold LinkObjects.orderedBindings LinkObjects.firstNonlocal
      rw [table_]
      simp only [Option.map_some,Option.getD_some]
      rw [decide_eq_false (p := st.info ≤ f.symbols.size) (by omega)]
      simp
    -- What follows once the names and the extended indices are read.
    have last {ext : Slice Std.U32} {names bits it g r} {m : Std.U16}
        (strings_ : StringsAt hs.data hs.sections.val x.sh_link.val names)
        (extended : ∀ t, extra = some t → raw.val.length ≤ ext.val.length ∧ Table 4 (fun l x => x.val = unsigned l) d.val t.start ext.val)
        (at0 : Before raw 0 it) {found' : SymbolFacts}
        (walk : parse_symbol_tables_loop0 (σ := σ) lld it nm names ext found' (UScalar.cast .Usize x.sh_info) hs.sections.len m bits = ok (g,some r)) :
        Refusal lld (bytes d.val) f := by
      obtain ⟨k,y,there,bad⟩ := symbols_refuse at0 walk
      rw [widened,info_,show hs.sections.len.val = f.sections.size from agree.count] at bad
      obtain bad | ⟨rfl,bad⟩ := bad
      case inr => exact strict_refusal tables head.relocatable table_ numbered (len.trans rfl) tab there bad
      refine .malformed (faulty_malformed tables head.relocatable table_ numbered more (len.trans rfl) tab ?_ extended there bad)
      obtain ⟨w,got_,_,inside,which⟩ := strings_
      obtain ⟨s,gets',_,_,a,b,_⟩ := agree.rows _ _ got_
      rw [link_] at gets'
      rw [data,a,b] at inside which
      exact ⟨s,gets',which.imp (fun h => ⟨h.1,inside⟩) And.left⟩
    -- The names themselves.
    have named {i : Std.Usize} {e} (i_ : i.val = x.sh_link.val) (h : symbol_names nm hs i = ok (.Err e)) : Refusal lld (bytes d.val) f := by
      have gets' : f.sections[i.val]? = some strings := by rw [i_,link_]; exact gets
      obtain ⟨some_,open_⟩ := names_refuse agree gets' strkind (by rw [data]; exact fits') h
      rw [data] at open_
      exact .malformed (.symbolNames numbered table_ gets some_ open_)
    cases ext : scan.shndx_ext with
    | none =>
      rw [ext] at h
      dsimp only at h
      peel h with ln cast
      cases same cast
      peel h with r str
      peel h with cf go
      obtain ⟨names,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr => exact named (widened _) str
      have strings_ := strings_ok str
      rw [widened] at strings_
      peel h with bits _b
      peel h with b1 _b1
      peel h with it iter
      cases same iter
      peel h with it begin
      cases same begin
      peel h with r walk
      obtain ⟨g,o⟩ := r
      cases o with
      | some r =>
        refine last strings_ ?_ ⟨rfl,rfl⟩ walk
        rintro t rfl
        obtain ⟨only18,link⟩ := extra_of more
        have mem : t ∈ f.sections.toList.filter (·.kind == 18) := by rw [only18]; exact .head _
        obtain ⟨mem,k18⟩ := List.mem_filter.mp mem
        have k18 : t.kind = 18 := by simpa using k18
        obtain ⟨j,slot2⟩ := List.mem_iff_getElem?.mp mem
        have slot2 : f.sections[j]? = some t := by rwa [Array.getElem?_toList] at slot2
        have lt : j < hs.sections.val.length := by rw [agree.count]; exact (Array.getElem?_eq_some_iff.mp slot2).1
        have there := List.getElem?_eq_getElem lt
        obtain ⟨t',get2,_,k2,_,_,l2,_⟩ := agree.rows _ _ there
        cases slot2.symm.trans get2
        obtain ⟨i',ei,ne⟩ := seen.noExtra ext _ _ lt there (k2.trans k18)
        cases table.symm.trans ei
        rw [l2,link,index] at ne
        exact (ne rfl).elim
      | none =>
        exfalso
        peel h with b2 _b2
        peel h with r _all
        peel h with v _v
        settled h
    | some p =>
      obtain ⟨j,link⟩ := p
      rw [ext] at h
      dsimp only at h
      peel h with y at_
      have there := at_ok at_
      obtain ⟨_,z',get,kind18,_⟩ := seen.extra j link ext
      cases there.symm.trans get
      obtain ⟨t,slot2,_,k2,s2,z2,_,_,e2,_⟩ := agree.rows _ _ there
      have k18 : t.kind = 18 := by rw [← k2]; exact kind18
      have member : t ∈ f.sections.toList.filter (·.kind == 18) :=
        List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot2),by simp [k18]⟩
      -- The reference has read this table too.
      obtain ⟨t',rfl⟩ : ∃ t', extra = some t' := by
        cases extra with
        | some t' => exact ⟨t',rfl⟩
        | none => rw [no_extra more] at member; simp at member
      have only18 := (extra_of more).1
      rw [only18] at member
      obtain rfl : t = t' := by simpa using member
      obtain ⟨words,length_,bounded_⟩ : t.stride = 4 ∧ t.size = st.size / 24 * 4 ∧ t.start + t.size ≤ d.val.length := by
        have rule := more
        unfold Relr.Elf.Objects.indexTable at rule
        dsimp only at rule
        rw [only18] at rule
        simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at rule
        obtain ⟨_,check,_⟩ := LinkObjects.bind_read rule
        have := LinkObjects.checked check
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bytes_size] at this
        exact ⟨this.1.1.1.1.2,this.1.1.1.2,this.1.2⟩
      rw [← many,Nat.mul_div_cancel _ (by omega)] at length_
      peel h with r read_
      peel h with cf go
      obtain ⟨extv,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        exact (indices_fine layouts (e2.trans words) (by rw [z2,length_]; exact congrArg (· * 4) len.symm)
          (by rw [data,s2,z2]; exact bounded_) read_).elim
      have indices := indices_ok layouts (by rw [data,z2]; omega) read_
      peel h with ln cast
      cases same cast
      peel h with r str
      peel h with cf go
      obtain ⟨names,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr => exact named (widened _) str
      have strings_ := strings_ok str
      rw [widened] at strings_
      peel h with bits _b
      peel h with b1 _b1
      peel h with it iter
      cases same iter
      peel h with it begin
      cases same begin
      peel h with r walk
      obtain ⟨g,o⟩ := r
      cases o with
      | some r =>
        refine last strings_ ?_ ⟨rfl,rfl⟩ (show parse_symbol_tables_loop0 (σ := σ) _ _ _ _ _ _ _ _ _ _ = _ from walk)
        rintro u e
        cases e
        have rows := indices.rows
        rw [data,s2] at rows
        exact ⟨indices.many,rows⟩
      | none =>
        exfalso
        peel h with b2 _b2
        peel h with r _all
        peel h with v _v
        settled h

#print axioms tables_refuse

end bald_input_parse
