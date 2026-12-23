import Straight
import StubBytes
import RelocFields
import AdrWords
import Aarch64GotRelax

/-! `adrp xN` and `ldr xN` through a GOT slot, or `adrp xN` and `add xN`: both relocations of such a pair must agree
on whether it is one, in full and in compact relocation tables. -/
open Aeneas Aeneas.Std Result bald_aarch64_got_relax RelocFields AdrWords
namespace GotPairs
set_option linter.unusedSimpArgs false

abbrev Rela := bald_elf_abi.Rela
abbrev Table := bald_reloc_records.Relocations

def native (r : Rela) : Row := wide r.r_offset r.r_info r.r_addend
def compact (c : bald_reloc_records.CompactRela) : Row := packed c.offset c.info c.addend

def row : Table → Nat → Option Row
  | .Full s, i => s.val[i]?.map native
  | .Compact s, i => s.val[i]?.map compact

theorem get_exact (t : Table) (i : Std.Usize) :
    ∃ o, bald_reloc_records.Relocations.get t i = ok o ∧ o.map native = row t i.val := by
  unfold bald_reloc_records.Relocations.get
  cases t with
  | Full s =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Rela) s i = ok s.val[i.val]? := rfl
    exact ⟨s.val[i.val]?,(Straight.pass got _).trans rfl,rfl⟩
  | Compact s =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_reloc_records.CompactRela) s i = ok s.val[i.val]? := rfl
    simp only [got,bind_ok,row]
    cases s.val[i.val]? with
    | none => exact ⟨none,rfl,rfl⟩
    | some c =>
      obtain ⟨h,u,high,whigh,up,wup,v⟩ := unpack c.info
      have bits : bald_reloc_records.KIND_BITS = 12#u32 := by simp [bald_reloc_records.KIND_BITS]
      obtain ⟨r,run,is⟩ : ∃ r, bald_reloc_records.CompactRela.decode c = ok r ∧ native r = compact c := by
        unfold bald_reloc_records.CompactRela.decode
        simp only [bits,one,wone,mask,wmask,high,whigh,lift,bind_ok,up,wup]
        refine ⟨_,rfl,?_⟩
        simp only [native,compact,wide,packed,v,Row.mk.injEq]
        refine ⟨by simp,by omega,by omega,by simp⟩
      exact ⟨some r,(Straight.pass run _).trans rfl,by simp [is]⟩

theorem inside (t : Table) (i : Nat) {r} (h : row t i = some r) : i < Std.Usize.max := by
  cases t with
  | Full s | Compact s =>
    obtain ⟨_,g,_⟩ := Option.map_eq_some_iff.mp h
    have := (List.getElem?_eq_some_iff.mp g).1
    have : s.val.length ≤ Std.Usize.max := s.property
    omega

theorem sym_exact (r : Rela) : ∃ v, bald_elf_abi.Rela.sym r = ok v ∧ v.val = (native r).sym := by
  obtain ⟨w,y,run,wrun,go,yv,_⟩ := symbol r.r_info
  refine ⟨y,?_,yv⟩
  unfold bald_elf_abi.Rela.sym
  simp only [run,wrun,lift,bind_ok,go,core.result.Result.expect]

theorem kind_exact (r : Rela) : ∃ v, bald_elf_abi.Rela.rtype r = ok v ∧ v.val = (native r).kind := by
  obtain ⟨y,go,yv⟩ := kind r.r_info
  refine ⟨y,?_,yv⟩
  unfold bald_elf_abi.Rela.rtype
  simp only [lift,bind_ok,go,core.result.Result.expect]

/-- The little-endian instruction at byte `k`. -/
def word (l : List Std.U8) (k : Nat) : Nat := Stub.unsigned (Stub.field l k 4)

/-- The second instruction of a pair. -/
def Second (got : Bool) : Nat → Nat → Prop := if got = true then Load else AddTo

/-- Two records, already of the right types, name an instruction pair that uses register `r`. -/
def Site (got : Bool) (code : List Std.U8) (a b : Row) (r : Nat) : Prop :=
  b.offset = a.offset + 4 ∧ a.sym = b.sym ∧ a.addend = 0 ∧ b.addend = 0 ∧ a.offset + 8 ≤ code.length ∧ r ≠ 31 ∧
    Adrp (word code a.offset) r ∧ Second got (word code (a.offset + 4)) r

theorem load_exact (a l : Std.U32) : ∃ b, got_load a l = ok b ∧ (b = true ↔ Adrp a.val (a.val % 32) ∧ Load l.val (a.val % 32)) := by
  have low := register l
  have small : (l &&& 31#u32).val < 32 := by omega
  unfold got_load
  have sh := Straight.shl (l &&& 31#u32) 5#i32 (by decide)
  have wsh := Straight.shlU32 (l &&& 31#u32) 5#i32 (by decide)
  have p := page_reg a _ small
  have q := load_reg l (l &&& 31#u32) ⟨(l &&& 31#u32).bv <<< (5#i32 : Std.I32).toNat⟩ small rfl
  simp only [lift,bind_ok,sh,wsh]
  rw [low] at p q
  by_cases c : (a &&& 2667577375#u32) = (2415919104#u32 ||| (l &&& 31#u32))
  · rw [ite_eq_left c]
    refine ⟨_,rfl,?_⟩
    rw [decide_eq_true_iff,q]
    have := p.mp c
    unfold Adrp at this ⊢
    unfold Load
    omega
  · rw [ite_eq_right c]
    refine ⟨false,rfl,fun h => by simp at h,fun h => absurd (p.mpr ?_) c⟩
    unfold Adrp Load at h
    unfold Adrp
    omega

theorem valid_exact (got : Bool) (a l : Std.U32) : ∃ b, (if got = true then got_load a l else do
      let i2 ← lift (a &&& 2667577344#u32)
      if i2 = 2415919104#u32 then
        let i3 ← lift (l &&& 4290772992#u32)
        if i3 = 2432696320#u32 then
          let i4 ← lift (l &&& 31#u32)
          if i4 = a &&& 31#u32 then
            let i5 ← ok (⟨l.bv >>> 5⟩ : Std.U32)
            let i6 ← lift (i5 &&& 31#u32)
            ok (decide (i6 = a &&& 31#u32))
          else ok false
        else ok false
      else ok false) = ok b ∧ (b = true ↔ Adrp a.val (a.val % 32) ∧ Second got l.val (a.val % 32)) := by
  cases got with
  | true => exact load_exact a l
  | false =>
    simp only [Bool.false_eq_true,ite_false,lift,bind_ok,Second]
    have p := page_only a
    have q := add_only l
    have eq (x y : Std.U32) : x = y ↔ x.val = y.val := ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
    have mid : ((⟨l.bv >>> 5⟩ : Std.U32) &&& 31#u32).val = l.val / 2 ^ 5 % 32 := by
      rw [register]; congr 1
      change (l.bv >>> 5).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    by_cases c1 : (a &&& 2667577344#u32) = 2415919104#u32
    swap
    · rw [ite_eq_right c1]; exact ⟨false,rfl,fun h => by simp at h,fun h => absurd (p.mpr h.1) c1⟩
    by_cases c2 : (l &&& 4290772992#u32) = 2432696320#u32
    swap
    · rw [ite_eq_left c1,ite_eq_right c2]; exact ⟨false,rfl,fun h => by simp at h,fun h => absurd (q.mpr h.2.1) c2⟩
    by_cases c3 : (l &&& 31#u32) = (a &&& 31#u32)
    swap
    · rw [ite_eq_left c1,ite_eq_left c2,ite_eq_right c3]
      exact ⟨false,rfl,fun h => by simp at h,fun h => absurd ((eq _ _).mpr (by rw [register,register]; exact h.2.2.2)) c3⟩
    rw [ite_eq_left c1,ite_eq_left c2,ite_eq_left c3]
    refine ⟨_,rfl,?_⟩
    rw [decide_eq_true_iff,eq,mid,register]
    rw [eq,register,register] at c3
    exact ⟨fun h => ⟨p.mp c1,q.mp c2,h,c3⟩,fun h => h.2.2.1⟩

theorem ok_same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem register_exact (got : Bool) (a b : Rela) (code : Slice Std.U8) : ∃ o, pair_register got a b code = ok o ∧
    ∀ r, o.map UScalar.val = some r ↔ Site got code.val (native a) (native b) r := by
  unfold pair_register
  have none_ {m : Result (Option GeneralRegister)} (run : m = ok none) (no : ∀ r, ¬ Site got code.val (native a) (native b) r) :
      ∃ o, m = ok o ∧ ∀ r, o.map UScalar.val = some r ↔ Site got code.val (native a) (native b) r :=
    ⟨none,run,fun r => ⟨fun h => by simp at h,fun h => absurd h (no r)⟩⟩
  have apart : ∃ d, core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqU64)
      (Std.U64.checked_sub b.r_offset a.r_offset) (some 4#u64) = ok d ∧ (d = false ↔ (native b).offset = (native a).offset + 4) := by
    have spec := Std.U64.checked_sub_bv_spec b.r_offset a.r_offset
    change ∃ d, _ ∧ (d = false ↔ b.r_offset.val = a.r_offset.val + 4)
    cases c : Std.U64.checked_sub b.r_offset a.r_offset with
    | none =>
      rw [c] at spec
      have spec : b.r_offset.val < a.r_offset.val := spec
      exact ⟨true,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,core.cmp.PartialEqU64,liftFun2,core.cmp.impls.PartialEqU64.eq],fun h => by simp at h,fun h => by omega⟩
    | some d =>
      rw [c] at spec
      have e := spec.2.1
      have le := spec.1
      refine ⟨!decide (d = 4#u64),by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,core.cmp.PartialEqU64,liftFun2,core.cmp.impls.PartialEqU64.eq],?_⟩
      have four : (4#u64 : Std.U64).val = 4 := rfl
      have := UScalar.eq_equiv d 4#u64
      simp only [Bool.not_eq_false',decide_eq_true_iff,this]
      omega
  obtain ⟨d,ran,dv⟩ := apart
  simp only [lift,bind_ok,ran]
  cases d with
  | true => exact none_ (by rw [ite_eq_left rfl]) fun r h => by have := dv.mpr h.1; simp at this
  | false =>
  have near := dv.mp rfl
  obtain ⟨x,xs,xv⟩ := sym_exact a
  obtain ⟨y,ys,yv⟩ := sym_exact b
  simp only [Bool.false_eq_true,ite_false,xs,ys,bind_ok]
  by_cases c1 : x = y
  swap
  · exact none_ (ite_eq_left (bne_iff_ne.mpr c1)) fun r h => c1 (UScalar.eq_of_val_eq (by rw [xv,yv]; exact h.2.1))
  rw [ite_eq_right (by simp [c1])]
  have zero (z : Std.I64) : z = 0#i64 ↔ z.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => IScalar.eq_of_val_eq h⟩
  by_cases c2 : a.r_addend = 0#i64
  swap
  · exact none_ (ite_eq_left (bne_iff_ne.mpr c2)) fun r h => c2 ((zero _).mpr h.2.2.1)
  rw [ite_eq_right (by simp [c2])]
  by_cases c3 : b.r_addend = 0#i64
  swap
  · exact none_ (ite_eq_left (bne_iff_ne.mpr c3)) fun r h => c3 ((zero _).mpr h.2.2.2.1)
  rw [ite_eq_right (by simp [c3])]
  have limit : code.val.length ≤ Std.Usize.max := code.property
  obtain ⟨q,go,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec a.r_offset)
  have room {r} (h : Site got code.val (native a) (native b) r) : a.r_offset.val + 8 ≤ code.val.length := h.2.2.2.2.1
  by_cases c4 : a.r_offset.val ≤ Std.Usize.max
  swap
  · refine none_ ?_ fun r h => by have := room h; omega
    simp only [go,no (by omega),core.result.Result.ok,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]
  obtain ⟨at_,rfl,av⟩ := yes c4
  simp only [go,core.result.Result.ok,bind_ok,core.option.Try.branch]
  have next := Std.Usize.checked_add_bv_spec at_ 8#usize
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  cases c5 : Std.Usize.checked_add at_ 8#usize with
  | none =>
    rw [c5] at next
    have next : at_.val + (8#usize : Std.Usize).val > Std.Usize.max := next
    refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun r h => by have := room h; omega
  | some stop =>
  rw [c5] at next
  have ev : stop.val = at_.val + 8 := next.2.1
  simp only [bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases c6 : stop.val ≤ code.val.length
  swap
  · rw [ite_eq_right (show ¬ (at_ ≤ stop ∧ stop ≤ code.length) from fun h => c6 h.2)]
    refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun r h => by have := room h; omega
  rw [ite_eq_left (show at_ ≤ stop ∧ stop ≤ code.length from ⟨by change at_.val ≤ stop.val; omega,c6⟩)]
  simp only [bind_ok]
  generalize part : Slice.from (code.val.slice at_.val stop.val) _ = s
  have sv : s.val = (code.val.drop at_.val).take 8 := by
    rw [← part]; simp [List.slice,ev]
  have len : s.val.length = 8 := by rw [sv]; simp; omega
  obtain ⟨s1,w1,cut1,copy1,v1⟩ := Stub.loads s (by omega)
  obtain ⟨s2,cut2,v2⟩ := Stub.tail s 4#usize (by change 4 ≤ s.val.length; omega)
  have v2 : s2.val = s.val.drop 4 := v2
  obtain ⟨w2,copy2,e2⟩ := Stub.four s2 (by rw [v2,List.length_drop]; omega)
  have cut1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := 4#usize } = ok s1 := cut1
  have cut2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := 4#usize } = ok s2 := cut2
  simp only [cut1,cut2,bind_ok,copy1,copy2]
  have one : (core.num.U32.from_le_bytes w1).val = word code.val at_.val := by
    rw [Stub.word32,v1,sv,word,Stub.field,List.take_take]; rfl
  have two : (core.num.U32.from_le_bytes w2).val = word code.val (at_.val + 4) := by
    rw [Stub.word32,e2,v2,sv,word,Stub.field,List.drop_take,List.drop_drop]
  generalize core.num.U32.from_le_bytes w1 = p at one ⊢
  generalize core.num.U32.from_le_bytes w2 = q at two ⊢
  obtain ⟨ok_,check,cv⟩ := valid_exact got p q
  have sh : q >>> 5#i32 = ok (⟨q.bv >>> 5⟩ : Std.U32) := Straight.shr q 5#i32 (by decide)
  have wsh : Std.U32.wrapping_shr q (IScalar.hcast .U32 5#i32) = (⟨q.bv >>> 5⟩ : Std.U32) := Straight.shrU32 q 5#i32 (by decide)
  simp only [lift,bind_ok] at check
  simp only [sh,wsh,bind_ok,check]
  have reg := register p
  have narrow : (UScalar.cast .U8 (p &&& 31#u32)).val = p.val % 32 := by
    rw [UScalar.cast_val_eq,reg]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 8; omega)
  have final (r : Nat) : Site got code.val (native a) (native b) r ↔ r = p.val % 32 ∧ r ≠ 31 ∧ ok_ = true := by
    rw [cv]
    have place : (native a).offset = at_.val := av.symm
    unfold Site
    rw [place,← one,← two]
    constructor
    · rintro ⟨_,_,_,_,_,no,x,y⟩
      obtain rfl := x.2.2
      exact ⟨rfl,no,x,y⟩
    · rintro ⟨rfl,no,x,y⟩
      exact ⟨by rw [near,place],by rw [← xv,← yv,c1],(zero _).mp c2,(zero _).mp c3,by omega,no,x,y⟩
  have thirty : (p &&& 31#u32) = 31#u32 ↔ p.val % 32 = 31 := by
    rw [← reg]; exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  cases ok_ with
  | false =>
    refine none_ (by simp only [Bool.false_eq_true,ite_false,bind_ok]; rfl) fun r h => ?_
    have := ((final r).mp h).2.2; simp at this
  | true =>
    simp only [ite_true,bind_ok]
    by_cases c : p.val % 32 = 31
    · refine none_ (by rw [thirty.mpr c]; rfl) fun r h => ?_
      have := (final r).mp h; omega
    · refine ⟨some (UScalar.cast .U8 (p &&& 31#u32)),?_,fun r => ?_⟩
      · rw [bne_iff_ne.mpr (fun h => c (thirty.mp h))]; rfl
      · rw [final r]
        simp only [Option.map,narrow,Option.some.injEq]
        exact ⟨fun h => ⟨h.symm,by omega,by trivial⟩,fun h => h.1.symm⟩

/-- The relocation types of a pair: through the GOT, or of an address. -/
def Kinds (got : Bool) (page low : Nat) : Prop :=
  if got = true then page = 311 ∧ low = 312 else (page = 275 ∨ page = 276) ∧ low = 277

/-- Relocations `high` and `high + 1` are a pair that uses register `r`. -/
def Pair (got : Bool) (code : List Std.U8) (t : Table) (high r : Nat) : Prop :=
  ∃ a b, row t high = some a ∧ row t (high + 1) = some b ∧ Kinds got a.kind b.kind ∧ Site got code a b r

/-- Relocation `index` is the first or second half of a pair that uses register `r`. -/
def Half (got : Bool) (code : List Std.U8) (t : Table) (index : Nat) (first : Bool) (r : Nat) : Prop :=
  if first = true then Pair got code t index r else ∃ h, index = h + 1 ∧ Pair got code t h r

/-- Each half finds the pair, says which half it is, and names the same register. -/
theorem adr_pair_exact (got : Bool) (t : Table) (index : Std.Usize) (code : Slice Std.U8) :
    ∃ o, adr_pair got t index code = ok o ∧
      ∀ first r, (∃ p, o = some p ∧ p.first = first ∧ p.register.val = r) ↔ Half got code.val t index.val first r := by
  unfold adr_pair
  have none_ {m : Result (Option (ValidatedAdrPair got))} (run : m = ok none) (no : ∀ first r, ¬ Half got code.val t index.val first r) :
      ∃ o, m = ok o ∧ ∀ first r, (∃ p, o = some p ∧ p.first = first ∧ p.register.val = r) ↔ Half got code.val t index.val first r :=
    ⟨none,run,fun f r => ⟨fun ⟨_,h,_⟩ => by simp at h,fun h => absurd h (no f r)⟩⟩
  obtain ⟨o,get,ov⟩ := get_exact t index
  simp only [get,bind_ok,core.option.Try.branch]
  cases o with
  | none =>
    refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
    cases f with
    | true => obtain ⟨_,_,g,_⟩ := h; rw [g] at ov; simp at ov
    | false =>
      simp only [Half,Bool.false_eq_true,ite_false] at h
      obtain ⟨h,e,_,_,_,g,_⟩ := h
      rw [e,g] at ov; simp at ov
  | some cur =>
  have hr : row t index.val = some (native cur) := ov.symm
  obtain ⟨k,run,kv⟩ := kind_exact cur
  -- The types tell the halves apart.
  have firstKind {r} (h : Half got code.val t index.val true r) : k.val = 311 ∧ got = true ∨ (k.val = 275 ∨ k.val = 276) ∧ got = false := by
    obtain ⟨a,_,g,_,ks,_⟩ := h
    obtain rfl := Option.some.inj (hr.symm.trans g)
    cases got <;> simp only [Kinds,Bool.false_eq_true,ite_false,ite_true] at ks <;> rw [kv] <;> simp [ks]
  have lastKind {r} (h : Half got code.val t index.val false r) : k.val = if got = true then 312 else 277 := by
    simp only [Half,Bool.false_eq_true,ite_false] at h
    obtain ⟨h,e,_,b,_,g,ks,_⟩ := h
    obtain rfl := Option.some.inj (hr.symm.trans (by rw [e]; exact g))
    cases got <;> simp only [Kinds,Bool.false_eq_true,ite_false,ite_true] at ks ⊢ <;> rw [kv] <;> exact ks.2
  obtain ⟨high,pick,hv⟩ : ∃ v, (if got = true then ok bald_elf_types.R_AARCH64_ADR_GOT_PAGE
      else ok bald_elf_types.R_AARCH64_ADR_PREL_PG_HI21) = ok v ∧ v = if got = true then 311#u32 else 275#u32 := by
    cases got <;> exact ⟨_,rfl,by simp [bald_elf_types.R_AARCH64_ADR_GOT_PAGE,bald_elf_types.R_AARCH64_ADR_PREL_PG_HI21]⟩
  obtain ⟨low,pick',lv⟩ : ∃ v, (if got = true then ok bald_elf_types.R_AARCH64_LD64_GOT_LO12_NC
      else ok bald_elf_types.R_AARCH64_ADD_ABS_LO12_NC) = ok v ∧ v = if got = true then 312#u32 else 277#u32 := by
    cases got <;> exact ⟨_,rfl,by simp [bald_elf_types.R_AARCH64_LD64_GOT_LO12_NC,bald_elf_types.R_AARCH64_ADD_ABS_LO12_NC]⟩
  have is_high (x : Std.U32) : ∃ b, adr_pair.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call got high x = ok b ∧
      (b = true ↔ if got = true then x.val = 311 else x.val = 275 ∨ x.val = 276) := by
    have eq (y : Std.U32) : x = y ↔ x.val = y.val := ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
    unfold adr_pair.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call
    cases got with
    | true =>
      simp only [ite_true] at hv ⊢
      by_cases c : x = high
      · exact ⟨true,ite_eq_left c,fun _ => by rw [c,hv]; rfl,fun _ => rfl⟩
      · exact ⟨false,ite_eq_right c,fun h => by simp at h,fun h => absurd ((eq _).mpr (by rw [hv]; exact h)) c⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,bald_elf_types.R_AARCH64_ADR_PREL_PG_HI21_NC] at hv ⊢
      by_cases c : x = high
      · exact ⟨true,ite_eq_left c,fun _ => .inl (by rw [c,hv]; rfl),fun _ => rfl⟩
      · refine ⟨_,ite_eq_right c,?_⟩
        rw [decide_eq_true_iff,eq]
        exact ⟨.inr,fun h => h.resolve_left fun h => c ((eq _).mpr (by rw [hv]; exact h))⟩
  have is_low (x : Std.U32) : x = low ↔ x.val = if got = true then 312 else 277 := by
    rw [lv]; cases got <;> exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have kinds (a b : Row) : Kinds got a.kind b.kind ↔
      (if got = true then a.kind = 311 else a.kind = 275 ∨ a.kind = 276) ∧ b.kind = if got = true then 312 else 277 := by
    cases got <;> simp [Kinds]
  obtain ⟨f,test,fv⟩ := is_high k
  simp only [run,pick,pick',test,bind_ok]
  cases f with
  | true =>
    have fst := fv.mp rfl
    have off : ∀ r, ¬ Half got code.val t index.val false r := fun r h => by
      have := lastKind h; cases got <;> simp only [Bool.false_eq_true,ite_false,ite_true] at this fst <;> omega
    have top := inside t _ hr
    obtain ⟨next,add,wadd,nv⟩ := Straight.plusSize index 1#usize (by change index.val + 1 ≤ _; omega)
    have nv : next.val = index.val + 1 := nv
    obtain ⟨o,get',ov⟩ := get_exact t next
    rw [nv] at ov
    simp only [ite_true,add,wadd,lift,bind_ok,get']
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
      cases f with
      | false => exact off r h
      | true => obtain ⟨_,_,_,g,_⟩ := h; rw [g] at ov; simp at ov
    | some lo =>
    have lr : row t (index.val + 1) = some (native lo) := ov.symm
    obtain ⟨k',run',kv'⟩ := kind_exact lo
    have named (r : Nat) : Half got code.val t index.val true r ↔ k' = low ∧ Site got code.val (native cur) (native lo) r := by
      rw [is_low,kv']
      constructor
      · rintro ⟨a,b,g1,g2,ks,s⟩
        obtain rfl := Option.some.inj (hr.symm.trans g1)
        obtain rfl := Option.some.inj (lr.symm.trans g2)
        exact ⟨((kinds _ _).mp ks).2,s⟩
      · exact fun h => ⟨_,_,hr,lr,(kinds _ _).mpr ⟨by rw [← kv]; exact fst,h.1⟩,h.2⟩
    simp only [run',bind_ok]
    by_cases c : k' = low
    swap
    · refine none_ (ite_eq_left (bne_iff_ne.mpr c)) fun f r h => ?_
      cases f with
      | false => exact off r h
      | true => exact c ((named r).mp h).1
    rw [ite_eq_right (by simp [c])]
    obtain ⟨o,found,is⟩ := register_exact got cur lo code
    simp only [found,bind_ok]
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
      cases f with
      | false => exact off r h
      | true => have := (is r).mpr ((named r).mp h).2; simp at this
    | some reg =>
      refine ⟨_,by simp only [bind_ok]; rfl,fun f r => ?_⟩
      cases f with
      | false => exact ⟨fun ⟨p,e,a,_⟩ => by cases e; simp at a,fun h => absurd h (off r)⟩
      | true =>
        rw [named r]
        exact ⟨fun ⟨p,e,_,a⟩ => by cases e; exact ⟨c,(is r).mp (congrArg some a)⟩,
          fun h => ⟨_,rfl,rfl,Option.some.inj ((is r).mpr h.2)⟩⟩
  | false =>
    have off : ∀ r, ¬ Half got code.val t index.val true r := fun r h => by
      have := fv.mpr (by have := firstKind h; cases got <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> simp at this <;> exact this)
      simp at this
    simp only [Bool.false_eq_true,ite_false]
    by_cases c : k = low
    swap
    · refine none_ (ite_eq_right c) fun f r h => ?_
      cases f with
      | true => exact off r h
      | false => exact c ((is_low k).mpr (lastKind h))
    rw [ite_eq_left c]
    have spec := Std.Usize.checked_sub_bv_spec index 1#usize
    have one : (1#usize : Std.Usize).val = 1 := rfl
    simp only [lift,bind_ok]
    cases sub : Std.Usize.checked_sub index 1#usize with
    | none =>
      rw [sub] at spec
      have spec : index.val < (1#usize : Std.Usize).val := spec
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
      cases f with
      | true => exact off r h
      | false => simp only [Half,Bool.false_eq_true,ite_false] at h; obtain ⟨_,e,_⟩ := h; omega
    | some prev =>
    rw [sub] at spec
    have pv : index.val = prev.val + 1 := by have := spec.1; have := spec.2.1; omega
    have down (r : Nat) : Half got code.val t index.val false r ↔ Pair got code.val t prev.val r := by
      simp only [Half,Bool.false_eq_true,ite_false]
      exact ⟨fun ⟨h,e,p⟩ => by rwa [show prev.val = h by omega],fun p => ⟨_,pv,p⟩⟩
    obtain ⟨o,get',ov⟩ := get_exact t prev
    simp only [bind_ok,get']
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
      cases f with
      | true => exact off r h
      | false => obtain ⟨_,_,g,_⟩ := (down r).mp h; rw [g] at ov; simp at ov
    | some hi =>
    have pr : row t prev.val = some (native hi) := ov.symm
    obtain ⟨k',run',kv'⟩ := kind_exact hi
    obtain ⟨f,test',fv'⟩ := is_high k'
    have named (r : Nat) : Half got code.val t index.val false r ↔ f = true ∧ Site got code.val (native hi) (native cur) r := by
      rw [down r,fv',kv']
      constructor
      · rintro ⟨a,b,g1,g2,ks,s⟩
        obtain rfl := Option.some.inj (pr.symm.trans g1)
        obtain rfl := Option.some.inj (hr.symm.trans (by rw [pv]; exact g2))
        exact ⟨((kinds _ _).mp ks).1,s⟩
      · exact fun h => ⟨_,_,pr,by rw [← pv]; exact hr,(kinds _ _).mpr ⟨h.1,by rw [← kv]; exact (is_low k).mp c⟩,h.2⟩
    simp only [run',test',bind_ok]
    cases f with
    | false =>
      refine none_ (by simp only [Bool.false_eq_true,ite_false]) fun f r h => ?_
      cases f with
      | true => exact off r h
      | false => have := ((named r).mp h).1; simp at this
    | true =>
    obtain ⟨o,found,is⟩ := register_exact got hi cur code
    simp only [ite_true,found,bind_ok]
    cases o with
    | none =>
      refine none_ (by simp only [bind_ok,core.option.FromResidual.from_residual]) fun f r h => ?_
      cases f with
      | true => exact off r h
      | false => have := (is r).mpr ((named r).mp h).2; simp at this
    | some reg =>
      refine ⟨_,by simp only [bind_ok]; rfl,fun f r => ?_⟩
      cases f with
      | true => exact ⟨fun ⟨p,e,a,_⟩ => by cases e; simp at a,fun h => absurd h (off r)⟩
      | false =>
        rw [named r]
        exact ⟨fun ⟨p,e,_,a⟩ => by cases e; exact ⟨rfl,(is r).mp (congrArg some a)⟩,
          fun h => ⟨_,rfl,rfl,Option.some.inj ((is r).mpr h.2)⟩⟩

/-- Whether the target's address is at a fixed distance: known for a global one, and for a local one unless it is undefined,
absolute in a relocatable image, or an IFUNC. -/
def Near (s : bald_elf_abi.Sym) (pic : Bool) : Option Bool → Prop
  | some g => g = true
  | none => s.st_shndx.val ≠ 0 ∧ (pic = true → s.st_shndx.val ≠ 0xfff1) ∧ s.st_info.val % 16 ≠ 10

/-- A GOT load is relaxed exactly at the halves of a pair with a near target, so both halves agree. -/
theorem relaxed_exact (t : Table) (index : Std.Usize) (code : Slice Std.U8) (s : bald_elf_abi.Sym) (global : Option Bool) (pic : Bool) :
    ∃ b, relaxed t index code s global pic = ok b ∧
      (b = true ↔ Near s pic global ∧ ∃ first r, Half true code.val t index.val first r) := by
  obtain ⟨o,run,is⟩ := adr_pair_exact true t index code
  have found : o.isSome = true ↔ ∃ first r, Half true code.val t index.val first r := by
    cases o with
    | none => exact ⟨fun h => by simp at h,fun ⟨f,r,h⟩ => by obtain ⟨_,e,_⟩ := (is f r).mpr h; simp at e⟩
    | some p => exact ⟨fun _ => ⟨_,_,(is p.first p.register.val).mp ⟨p,rfl,rfl,rfl⟩⟩,fun _ => rfl⟩
  have rest (k : Bool) (P : Prop) (kv : k = true ↔ P) : ∃ b, (if k = true then (do
      let o ← adr_pair true t index code
      ok (core.option.Option.is_some o)) else ok false) = ok b ∧ (b = true ↔ P ∧ ∃ first r, Half true code.val t index.val first r) := by
    cases k with
    | true => exact ⟨o.isSome,(Straight.pass run _).trans rfl,by rw [found]; exact ⟨fun h => ⟨kv.mp rfl,h⟩,fun h => h.2⟩⟩
    | false => exact ⟨false,rfl,fun h => by simp at h,fun h => by have := kv.mpr h.1; simp at this⟩
  unfold relaxed
  cases global with
  | some g => simp only [bind_ok]; exact rest g _ Iff.rfl
  | none =>
    have shndx (x : Std.U16) : s.st_shndx = x ↔ s.st_shndx.val = x.val := ⟨fun h => by rw [h],fun h => UScalar.eq_of_val_eq h⟩
    have type_ : (s.st_info &&& 15#u8 != bald_elf_types.STT_GNU_IFUNC) = true ↔ s.st_info.val % 16 ≠ 10 := by
      have v : (s.st_info &&& 15#u8).val = s.st_info.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
      rw [bne_iff_ne,← v]; simp only [bald_elf_types.STT_GNU_IFUNC]
      exact ⟨fun h e => h (UScalar.eq_of_val_eq e),fun h e => h (by rw [e]; rfl)⟩
    have undef := shndx bald_elf_abi.SHN_UNDEF
    have abs := shndx bald_elf_abi.SHN_ABS
    have u0 : (bald_elf_abi.SHN_UNDEF).val = 0 := by simp [bald_elf_abi.SHN_UNDEF]
    have a0 : (bald_elf_abi.SHN_ABS).val = 0xfff1 := by simp [bald_elf_abi.SHN_ABS]
    rw [u0] at undef
    rw [a0] at abs
    simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.Sym.is_abs,bald_elf_abi.Sym.sym_type,bind_ok,decide_eq_true_iff]
    by_cases c1 : s.st_shndx = bald_elf_abi.SHN_UNDEF
    · simp only [c1,ite_true,bind_ok]
      exact rest false _ ⟨fun h => by simp at h,fun h => absurd (undef.mp c1) h.1⟩
    simp only [c1,ite_false]
    cases pic with
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok]
      exact rest _ _ (type_.trans ⟨fun h => ⟨fun e => c1 (undef.mpr e),fun e => by simp at e,h⟩,fun h => h.2.2⟩)
    | true =>
      simp only [ite_true]
      by_cases c2 : s.st_shndx = bald_elf_abi.SHN_ABS
      · simp only [c2,ite_true,bind_ok]
        exact rest false _ ⟨fun h => by simp at h,fun h => absurd (abs.mp c2) (h.2.1 rfl)⟩
      · simp only [c2,ite_false,bind_ok]
        exact rest _ _ (type_.trans ⟨fun h => ⟨fun e => c1 (undef.mpr e),fun _ e => c2 (abs.mpr e),h⟩,fun h => h.2.2⟩)

/-- The register of a pair is a general one. -/
theorem general {got code t index first r} (h : Half got code t index first r) : r < 31 := by
  have site : ∃ a b, Site got code a b r := by
    cases first with
    | true => obtain ⟨a,b,_,_,_,s⟩ := h; exact ⟨a,b,s⟩
    | false =>
      simp only [Half,Bool.false_eq_true,ite_false] at h
      obtain ⟨_,_,a,b,_,_,_,s⟩ := h; exact ⟨a,b,s⟩
  obtain ⟨_,_,_,_,_,_,_,no,x,_⟩ := site
  have := x.2.2
  omega

/-- The load becomes `add xr, xr, lo`, where `lo` is the target's offset in its page. After the `adrp` that gives the target. -/
theorem add_replacing_exact (p : ValidatedAdrPair true) (address : Std.U64) (small : p.register.val < 31) :
    ∃ v, add_replacing p address = ok v ∧ AddTo v.val p.register.val ∧
      address.val / 4096 * 4096 + v.val / 2 ^ 10 % 4096 = address.val := by
  have lo : (UScalar.cast .U32 address &&& 4095#u32).val = address.val % 4096 := by
    rw [UScalar.val_and]
    refine (Nat.and_two_pow_sub_one_eq_mod _ 12).trans ?_
    rw [UScalar.cast_val_eq]
    change address.val % 2 ^ 32 % 2 ^ 12 = _
    omega
  have rv : (core.convert.num.FromU32U8.from p.register).val = p.register.val := by simp
  unfold add_replacing GeneralRegister.bits
  have s1 := Straight.shl (UScalar.cast .U32 address &&& 4095#u32) 10#i32 (by decide)
  have w1 := Straight.shlU32 (UScalar.cast .U32 address &&& 4095#u32) 10#i32 (by decide)
  have s2 := Straight.shl (core.convert.num.FromU32U8.from p.register) 5#i32 (by decide)
  have w2 := Straight.shlU32 (core.convert.num.FromU32U8.from p.register) 5#i32 (by decide)
  simp only [lift,bind_ok,s1,w1,s2,w2]
  generalize UScalar.cast .U32 address &&& 4095#u32 = imm at lo ⊢
  generalize core.convert.num.FromU32U8.from p.register = reg at rv ⊢
  have shifted (x : Std.U32) (n : Nat) (fits : x.val * 2 ^ n < 2 ^ 32) : (⟨x.bv <<< n⟩ : Std.U32).val = x.val <<< n := by
    change (x.bv <<< n).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change x.val <<< n % 2 ^ 32 = _
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt fits
  refine ⟨_,rfl,?_⟩
  have v : (2432696320#u32 ||| (⟨imm.bv <<< (10#i32 : Std.I32).toNat⟩ : Std.U32) ||| (⟨reg.bv <<< (5#i32 : Std.I32).toNat⟩ : Std.U32) ||| reg : Std.U32).val =
      0x244 * 2 ^ 22 + (address.val % 4096) * 2 ^ 10 + p.register.val * 2 ^ 5 + p.register.val := by
    rw [UScalar.val_or,UScalar.val_or,UScalar.val_or]
    have a1 : (⟨imm.bv <<< (10#i32 : Std.I32).toNat⟩ : Std.U32).val = imm.val <<< 10 := shifted imm 10 (by omega)
    have a2 : (⟨reg.bv <<< (5#i32 : Std.I32).toNat⟩ : Std.U32).val = reg.val <<< 5 := shifted reg 5 (by omega)
    have base : (2432696320#u32 : Std.U32).val = 0x244 <<< 22 := rfl
    rw [a1,a2,base,← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    have e1 : 0x244 <<< 22 + imm.val <<< 10 = (0x244 * 2 ^ 12 + imm.val) <<< 10 := by simp only [Nat.shiftLeft_eq]; omega
    rw [e1,← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    have e2 : (0x244 * 2 ^ 12 + imm.val) <<< 10 + reg.val <<< 5 = ((0x244 * 2 ^ 12 + imm.val) * 2 ^ 5 + reg.val) <<< 5 := by
      simp only [Nat.shiftLeft_eq]; omega
    rw [e2,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
    omega
  have fields (m r : Nat) (_ : m < 4096) (_ : r < 31) : AddTo (0x244 * 2 ^ 22 + m * 2 ^ 10 + r * 2 ^ 5 + r) r ∧
      (0x244 * 2 ^ 22 + m * 2 ^ 10 + r * 2 ^ 5 + r) / 2 ^ 10 % 4096 = m := by
    have half : (0x244 * 2 ^ 22 + m * 2 ^ 10 + r * 2 ^ 5 + r) / 2 ^ 5 = 0x244 * 2 ^ 17 + m * 2 ^ 5 + r := by omega
    have tenth : (0x244 * 2 ^ 22 + m * 2 ^ 10 + r * 2 ^ 5 + r) / 2 ^ 10 = 0x244 * 2 ^ 12 + m := by omega
    exact ⟨⟨by omega,by rw [half]; omega,by omega⟩,by rw [tenth]; omega⟩
  obtain ⟨one,two⟩ := fields (address.val % 4096) p.register.val (by omega) small
  rw [v]
  exact ⟨one,by rw [two]; omega⟩

#print axioms adr_pair_exact
#print axioms relaxed_exact
#print axioms general
#print axioms add_replacing_exact

end GotPairs
