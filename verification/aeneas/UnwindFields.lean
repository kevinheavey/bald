import FrameValue
import UnwindRecord

/-! Where the fields of a compact record lead: what `CuResolver::resolve` gives, in terms of the object's symbols and of where its sections went. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open UnwindFinish (step_eq)
open UnwindRecord
namespace UnwindFields

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Object := bald_macho_input.MachoObject

/-- Section `k` of object `o` starts at `a` in the output. -/
def Went (out : Slice bald_macho_core.OutSec) (places : bald_macho_core.MachoPlacements) (o : bald_macho_ids.ObjectId) (k : bald_macho_ids.InputSectionId) (a : Nat) : Prop :=
  ∃ p s, bald_macho_core.MachoPlacements.get places ⟨o,k⟩ = ok (some p) ∧ out.val[UScalar.val p.out_sec]? = some s ∧ a = (s.addr.val+p.offset.val)%2^64

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

theorem at_slice {α : Type} {l : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize l i = ok x) : l.val[i.val]? = some x := by
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · next e => rw [e]; simpa using h

theorem got {α : Type} {l : Slice α} {i : Std.Usize} {o : Option α} (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) l i = ok o) : l.val[i.val]? = o := by
  simpa [core.slice.Slice.get,Slice.getElem?_Usize_eq] using h

theorem deref {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- A sum modulo 2^64, whether or not overflow is checked. -/
theorem sum64 {x y z : Std.U64} (h : x+y = ok z ∨ core.num.U64.wrapping_add x y = z) : z.val = (x.val+y.val)%2^64 := by
  have size : UScalar.size .U64 = 2^64 := by simp [UScalar.size_def]
  rcases h with h | h
  · have := UScalar.add_equiv x y
    rw [h] at this
    have eq : z.val = x.val+y.val := this.2.1
    have small : z.val < 2^64 := z.hBounds
    rw [← eq,Nat.mod_eq_of_lt small]
  · rw [← h]; have := UScalar.wrapping_add_val_eq x y; rw [size] at this; exact this

theorem out_run {out : Slice bald_macho_core.OutSec} {places : bald_macho_core.MachoPlacements} {o k} {r : Option Std.U64}
    (h : bald_macho_reloc_target.section_out_addr out places o k = ok r) :
    (∀ u, r = some u → Went out places o k u.val) ∧ (r = none → ∀ a, ¬ Went out places o k a) := by
  unfold bald_macho_reloc_target.section_out_addr at h
  simp only [bald_macho_ids.AtomId.new,step_eq,bind_ok] at h
  obtain ⟨p,get,h⟩ := bound h
  cases p with
  | none =>
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq,bind_ok,ok.injEq] at h
    subst h
    exact ⟨by simp,fun _ a ⟨p,_,is,_⟩ => by rw [get] at is; simp at is⟩
  | some p =>
    simp only [core.option.Try.branch,bald_macho_ids.OutputSectionId.index,step_eq,bind_ok] at h
    obtain ⟨s,at_,h⟩ := bound h
    have at_ := at_slice at_
    rw [wide] at at_
    obtain ⟨u,sum,h⟩ := bound h
    simp only [ok.injEq] at h
    subst h
    refine ⟨fun v is => ⟨p,s,get,at_,?_⟩,by simp⟩
    obtain rfl := Option.some.inj is
    exact sum64 (by first | exact .inl sum | exact .inr (ok_injective sum))

/-- The record names a symbol. -/
def external (r : bald_macho_types.RelocationInfo) : Prop := r.r_info.val/2^27 % 2 = 1
instance (r : bald_macho_types.RelocationInfo) : Decidable (external r) := inferInstanceAs (Decidable (_ = _))
def number (r : bald_macho_types.RelocationInfo) : Nat := r.r_info.val % 2^24

theorem flag {n : Nat} (x : BitVec n) (k : Nat) : x &&& BitVec.twoPow n k ≠ 0#n ↔ x.getLsbD k = true ∧ k < n := by
  rw [BitVec.and_twoPow]
  by_cases h : x.getLsbD k = true
  · have small : k < n := BitVec.lt_of_getLsbD h
    simp only [h,ite_true,true_and,small,iff_true,ne_eq]
    intro zero
    have := congrArg (·.getLsbD k) zero
    simp only [BitVec.getLsbD_twoPow,BitVec.getLsbD_zero] at this
    simp [small] at this
  · simp [h]

theorem extern_is (r : bald_macho_types.RelocationInfo) : ∃ b, bald_macho_types.RelocationInfo.is_extern r = ok b ∧ (b = true ↔ external r) := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.is_extern],?_⟩
  have same {t} (x y : UScalar t) : x = y ↔ x.bv = y.bv := by cases x; cases y; simp
  rw [bne_iff_ne,ne_eq,same]
  change ¬((r.r_info.bv >>> 27) &&& 1#32 = 0#32) ↔ r.r_info.bv.toNat/2^27 % 2 = 1
  rw [← ne_eq,show (1#32) = BitVec.twoPow 32 0 from rfl,flag]
  simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem number_is (r : bald_macho_types.RelocationInfo) : ∃ n : Std.U32, bald_macho_types.RelocationInfo.symbolnum r = ok n ∧ n.val = number r := by
  refine ⟨_,rfl,?_⟩
  change (r.r_info.bv &&& 16777215#32).toNat = r.r_info.bv.toNat % 2^24
  rw [BitVec.toNat_and,show (16777215#32).toNat = 2^24 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

theorem ordinal {n : Std.U32} {k : bald_macho_ids.InputSectionId} (h : bald_macho_ids.InputSectionId.from_macho_ordinal n = ok (some k)) :
    n.val = UScalar.val k+1 := by
  unfold bald_macho_ids.InputSectionId.from_macho_ordinal at h
  have sub := U32.checked_sub_bv_spec n 1#u32
  cases e : U32.checked_sub n 1#u32 with
  | none => simp [lift,e] at h
  | some v =>
    rw [e] at sub
    simp only [lift,e,bald_macho_ids.InputSectionId.from_u32,step_eq,bind_ok,ok.injEq,Option.some.injEq] at h
    subst h
    have : (1#u32 : Std.U32).val = 1 := rfl
    simp only at sub
    omega

/-- The number that the 8 bytes at `i` hold. -/
def stored (d : Slice Std.U8) (i : Nat) : Nat := Stub.unsigned (Stub.field d.val i 8)

/-- The field at `i`, with relocation `r`, holds the address `a` of the object, in its section `k`. -/
def Holds (m : Object) (r : bald_macho_types.RelocationInfo) (d : Slice Std.U8) (i : Nat) (k : bald_macho_ids.InputSectionId) (a : Nat) : Prop :=
  i+8 ≤ d.val.length ∧
  if external r then ∃ y, m.symbols.val[number r]? = some y ∧ y.n_type.val/2%8 = 7 ∧ m.sym_sect.val[number r]? = some k ∧ a = y.n_value.val+stored d i
  else number r = UScalar.val k+1 ∧ a = stored d i

/-- **Where a field leads**: to `t` in the output, if the section that it names went there. An address with no symbol has to be in or after its section. -/
def Leads (self : CuResolver) (i : Nat) (t : Nat) : Prop := ∃ m r k s a w, self.objects.val[UScalar.val self.object_index]? = some m ∧
  (∃ i' : Std.Usize, i'.val = i ∧ CuResolver.relocation self i' = ok (some r)) ∧ Holds m r self.bytes i k a ∧
  m.sections.val[UScalar.val k]? = some s ∧ Went self.out_secs self.placements self.object_index k w ∧ (t : Int) = ((w : Int)+a-s.addr.val)%2^64 ∧
  (¬ external r → s.addr.val ≤ a ∧ w+a-s.addr.val < 2^64)

theorem resolve_run {self : CuResolver} {i : Std.Usize} {off : Std.U64} (h : CuResolver.resolve self i = ok (some off)) :
    Leads self i.val (self.base.val+off.val) := by
  unfold CuResolver.resolve at h
  simp only [bald_macho_ids.ObjectId.index,step_eq,bind_ok] at h
  obtain ⟨m,at_,h⟩ := bound h
  have at_ := at_slice at_
  rw [wide] at at_
  obtain ⟨o,rel,h⟩ := bound h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
  | some r =>
    obtain ⟨b,isExt,ext⟩ := extern_is r
    obtain ⟨n,num,isn⟩ := number_is r
    simp only [core.option.Try.branch,isExt,num,step_eq,bind_ok] at h
    split at h
    · next yes =>
      have ext := ext.mp yes
      simp only [bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at h
      obtain ⟨y,row,h⟩ := bound h
      have row := got row
      rw [deref,wide,isn] at row
      cases y with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
      | some y =>
        simp only [step_eq,bind_ok] at h
        have placed := FrameValue.symbol_placed CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64 (m,n,self) y self.bytes i self.base
        by_cases bad : y.n_type.val/2%8 ≠ 7 ∨ self.bytes.val.length < i.val+8
        · rw [placed.1 bad] at h; simp at h
        · obtain ⟨after,run,none_,gives⟩ := placed.2 (by omega) (by omega)
          rw [run] at h
          obtain ⟨p,called,h⟩ := bound h
          simp only [ok.injEq] at h
          cases p with
          | none => rw [none_] at h; cases h
          | some p =>
            obtain ⟨out,input⟩ := p
            simp only [CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64,
              CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64.call_once,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at called
            obtain ⟨k,sect,called⟩ := bound called
            have sect := got sect
            rw [deref,wide,isn] at sect
            cases k with
            | none => simp [core.option.Option.copied,core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at called
            | some k =>
              simp only [core.option.Option.copied,bald_macho_ids.InputSectionId.Insts.CoreMarkerCopy,core.option.Try.branch,step_eq,bind_ok] at called
              obtain ⟨out',went,called⟩ := bound called
              cases out' with
              | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at called
              | some out' =>
                simp only [core.option.Try.branch,bald_macho_ids.InputSectionId.index,step_eq,bind_ok] at called
                obtain ⟨s,sec,called⟩ := bound called
                have sec := got sec
                rw [deref,wide] at sec
                cases s with
                | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at called
                | some s =>
                  simp only [core.option.Try.branch,step_eq,bind_ok,ok.injEq,Option.some.injEq,Prod.mk.injEq] at called
                  obtain ⟨rfl,rfl⟩ := called
                  have mod := Int.emod_nonneg ((out'.val+y.n_value.val+Stub.unsigned (Stub.field self.bytes.val i.val 8)-s.addr.val : Int)) (b := 2^64) (by decide)
                  have less := Int.emod_lt_of_pos ((out'.val+y.n_value.val+Stub.unsigned (Stub.field self.bytes.val i.val 8)-s.addr.val : Int)) (b := 2^64) (by decide)
                  have is := (gives out' s.addr ((out'.val+y.n_value.val+Stub.unsigned (Stub.field self.bytes.val i.val 8)-s.addr.val : Int)%2^64).toNat (by omega)
                    (Int.toNat_of_nonneg mod) off).mp h
                  refine ⟨m,r,k,s,y.n_value.val+stored self.bytes i.val,out'.val,at_,⟨i,rfl,rel⟩,⟨by omega,?_⟩,sec,(out_run went).1 _ rfl,?_,fun no => absurd ext no⟩
                  · rw [ite_eq_left ext]; exact ⟨y,row,by omega,sect,rfl⟩
                  · rw [is,Int.toNat_of_nonneg mod]; unfold stored; congr 1; omega
    · next no =>
      have ext : ¬ external r := fun e => no (ext.mpr e)
      obtain ⟨v,word,h⟩ := bound h
      have word := FrameValue.word_read word
      cases v with
      | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
      | some v =>
        simp only [step_eq,bind_ok] at h
        obtain ⟨k,sect,h⟩ := bound h
        cases k with
        | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
        | some k =>
          have sect := ordinal sect
          simp only [core.option.Try.branch,bald_macho_ids.InputSectionId.index,step_eq,bind_ok] at h
          obtain ⟨s,sec,h⟩ := bound h
          have sec := got sec
          rw [deref,wide] at sec
          cases s with
          | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
          | some s =>
            simp only [step_eq,bind_ok] at h
            obtain ⟨out',went,h⟩ := bound h
            cases out' with
            | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
            | some w =>
              simp only [lift,step_eq,bind_ok] at h
              have one := U64.checked_sub_bv_spec v s.addr
              cases d : U64.checked_sub v s.addr with
              | none => rw [d] at h; simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
              | some d1 =>
                rw [d] at h one
                simp only [step_eq,bind_ok] at h
                have two := U64.checked_add_bv_spec w d1
                cases a : U64.checked_add w d1 with
                | none => rw [a] at h; simp [core.option.Try.branch,core.option.FromResidual.from_residual,step_eq] at h
                | some a1 =>
                  rw [a] at h two
                  simp only [step_eq,bind_ok,ok.injEq] at h
                  have three := U64.checked_sub_bv_spec a1 self.base
                  rw [h] at three
                  simp only at one two three
                  have small : a1.val < 2^64 := a1.hBounds
                  refine ⟨m,r,k,s,stored self.bytes i.val,w.val,at_,⟨i,rfl,rel⟩,⟨word.1,?_⟩,sec,(out_run went).1 _ rfl,?_,fun _ => ?_⟩
                  · rw [ite_eq_right ext]; exact ⟨by omega,rfl⟩
                  · have := word.2; unfold stored; omega
                  · have := word.2; unfold stored; omega
/-- A field that leads somewhere in the image is resolved. -/
theorem resolve_none {self : CuResolver} {i : Std.Usize} (h : CuResolver.resolve self i = ok none) (t : Nat) (low : self.base.val ≤ t) : ¬ Leads self i.val t := by
  rintro ⟨m,r,k,s,a,w,obj,⟨i',hi,rel⟩,⟨fits,holds⟩,sec,went,is,own⟩
  obtain rfl : i' = i := UScalar.eq_of_val_eq hi
  unfold CuResolver.resolve at h
  simp only [bald_macho_ids.ObjectId.index,step_eq,bind_ok] at h
  obtain ⟨m',at_,h⟩ := bound h
  have at_ := at_slice at_
  rw [wide,obj] at at_
  obtain rfl := Option.some.inj at_
  obtain ⟨b,isExt,ext⟩ := extern_is r
  obtain ⟨n,num,isn⟩ := number_is r
  simp only [rel,core.option.Try.branch,isExt,num,step_eq,bind_ok] at h
  have there : ∀ {o}, bald_macho_reloc_target.section_out_addr self.out_secs self.placements self.object_index k = ok o → ∃ u : Std.U64, o = some u ∧ u.val = w := by
    intro o run
    cases o with
    | none => exact ((out_run run).2 rfl _ went).elim
    | some u =>
      obtain ⟨p,s,get,at_,is⟩ := (out_run run).1 u rfl
      obtain ⟨p',s',get',at',is'⟩ := went
      rw [get] at get'
      simp only [ok.injEq,Option.some.injEq] at get'
      subst get'
      rw [at_] at at'
      obtain rfl := Option.some.inj at'
      exact ⟨u,rfl,by rw [is,is']⟩
  split at h
  · next yes =>
    rw [ite_eq_left (ext.mp yes)] at holds
    obtain ⟨y,row,type,sect,rfl⟩ := holds
    simp only [bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at h
    obtain ⟨y',row',h⟩ := bound h
    have row' := got row'
    rw [deref,wide,isn,row] at row'
    subst row'
    simp only [step_eq,bind_ok] at h
    have placed := FrameValue.symbol_placed CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64 (m,n,self) y self.bytes i' self.base
    obtain ⟨after,run,_,gives⟩ := placed.2 type fits
    rw [run] at h
    obtain ⟨p,called,h⟩ := bound h
    simp only [ok.injEq] at h
    simp only [CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64,
      CuResolver.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleOptionPairU64U64.call_once,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at called
    obtain ⟨k',sect',called⟩ := bound called
    have sect' := got sect'
    rw [deref,wide,isn,sect] at sect'
    subst sect'
    simp only [core.option.Option.copied,bald_macho_ids.InputSectionId.Insts.CoreMarkerCopy,core.option.Try.branch,step_eq,bind_ok] at called
    obtain ⟨out',went',called⟩ := bound called
    obtain ⟨u,rfl,hu⟩ := there went'
    simp only [core.option.Try.branch,bald_macho_ids.InputSectionId.index,step_eq,bind_ok] at called
    obtain ⟨s',sec',called⟩ := bound called
    have sec' := got sec'
    rw [deref,wide,sec] at sec'
    subst sec'
    simp only [core.option.Try.branch,step_eq,bind_ok,ok.injEq] at called
    subst called
    have small : t < 2^64 := by have := Int.emod_lt_of_pos ((w : Int)+(y.n_value.val+stored self.bytes i'.val : Nat)-s.addr.val) (b := 2^64) (by decide); omega
    have := (gives u s.addr t small (by rw [is,hu]; unfold stored; congr 1; omega) (UScalar.ofNatCore (t-self.base.val) (by simp; omega))).mpr (by simp; omega)
    rw [h] at this; cases this
  · next no =>
    have ext : ¬ external r := fun e => no (ext.mpr e)
    rw [ite_eq_right ext] at holds
    obtain ⟨num',rfl⟩ := holds
    obtain ⟨above,below⟩ := own ext
    obtain ⟨v,word,h⟩ := bound h
    have word := FrameValue.word_read word
    cases v with
    | none => simp only at word; omega
    | some v =>
      simp only [step_eq,bind_ok] at h
      obtain ⟨_,hv⟩ := word
      obtain ⟨k',sect,h⟩ := bound h
      have : k' = some k := by
        cases k' with
        | none =>
          exfalso
          unfold bald_macho_ids.InputSectionId.from_macho_ordinal at sect
          have sub := U32.checked_sub_bv_spec n 1#u32
          cases e : U32.checked_sub n 1#u32 with
          | none =>
            rw [e] at sub
            have : (1#u32 : Std.U32).val = 1 := rfl
            simp only at sub
            omega
          | some v => simp [lift,e,bald_macho_ids.InputSectionId.from_u32,step_eq] at sect
        | some k' => rw [show k' = k from UScalar.eq_of_val_eq (by have := ordinal sect; omega)]
      subst this
      simp only [core.option.Try.branch,bald_macho_ids.InputSectionId.index,step_eq,bind_ok] at h
      obtain ⟨s',sec',h⟩ := bound h
      have sec' := got sec'
      rw [deref,wide,sec] at sec'
      subst sec'
      simp only [step_eq,bind_ok] at h
      obtain ⟨out',went',h⟩ := bound h
      obtain ⟨u,rfl,hu⟩ := there went'
      unfold stored at above below is
      have one := U64.checked_sub_bv_spec v s.addr
      cases d : U64.checked_sub v s.addr with
      | none => rw [d] at one; simp only at one; omega
      | some d1 =>
        rw [d] at one
        simp only [lift,d,step_eq,bind_ok] at h
        have two := U64.checked_add_bv_spec u d1
        cases e : U64.checked_add u d1 with
        | none => rw [e] at two; simp only at one two; scalar_tac
        | some a1 =>
          rw [e] at two
          simp only [e,step_eq,bind_ok,ok.injEq] at h
          have three := U64.checked_sub_bv_spec a1 self.base
          rw [h] at three
          simp only at one two three
          omega

/-- A field for a symbol that the object does not define. The Lean linker refuses that in a compact record. -/
def Elsewhere (self : CuResolver) (i : Nat) : Prop := ∃ m r y, self.objects.val[UScalar.val self.object_index]? = some m ∧
  (∃ i' : Std.Usize, i'.val = i ∧ CuResolver.relocation self i' = ok (some r)) ∧ external r ∧ m.symbols.val[number r]? = some y ∧ y.n_type.val/2%8 = 0

theorem global_run {self : CuResolver} {i : Std.Usize} {globals names} {off : Std.U64} (h : CuResolver.global self i globals names = ok (.Ok (some off))) : Elsewhere self i.val := by
  unfold CuResolver.global at h
  simp only [bald_macho_ids.ObjectId.index,step_eq,bind_ok] at h
  obtain ⟨m,at_,h⟩ := bound h
  have at_ := at_slice at_
  rw [wide] at at_
  obtain ⟨o,rel,h⟩ := bound h
  cases o with
  | none => simp at h
  | some r =>
    obtain ⟨n,num,isn⟩ := number_is r
    simp only [num,bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,bald_macho_ids.SymbolId.index,step_eq,bind_ok] at h
    obtain ⟨y,row,h⟩ := bound h
    have row := got row
    rw [deref,wide,isn] at row
    obtain ⟨z,kept,h⟩ := bound h
    cases z with
    | none => simp at h
    | some z =>
      cases y with
      | none => simp [core.option.Option.filter] at kept
      | some y =>
        obtain ⟨b,isExt,ext⟩ := extern_is r
        simp only [core.option.Option.filter,CuResolver.global.closure.Insts.CoreOpsFunctionFnOnceTupleShared6Shared4Nlist64Bool,
          CuResolver.global.closure.Insts.CoreOpsFunctionFnOnceTupleShared6Shared4Nlist64Bool.call_once,isExt,step_eq,bind_ok] at kept
        obtain ⟨c,test,kept⟩ := bound kept
        cases c with
        | false => simp at kept
        | true =>
          split at test
          · next yes =>
            refine ⟨m,r,y,at_,⟨i,rfl,rel⟩,ext.mp yes,row,?_⟩
            have low : ∀ b : BitVec 8, b &&& 14#8 = 0#8 → b.toNat/2%8 = 0 := by decide
            simp only [bald_macho_types.Nlist64.is_undef,bald_macho_types.Nlist64.n_type_field,step_eq,bind_ok] at test
            split at test
            · next zero => exact low y.n_type.bv (by simpa [bald_macho_types.N_TYPE,bald_macho_types.N_UNDF,UScalar.eq_equiv_bv_eq] using zero)
            · simp at test
          · simp at test

theorem small_run {x : Std.U64} {r} (h : core.convert.num.TryFromU32U64.try_from x = ok (.Ok r)) : r.val = x.val := by
  have ⟨_,run,is⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x)
  have := ok_injective (run.symm.trans h)
  subst this
  by_cases small : x.val ≤ U32.max
  · obtain ⟨y,eq,is⟩ := is.1 small; cases eq; exact is
  · cases is.2 (by omega)

/-- **The exception table of a record** at `i`. -/
theorem lsda_run {self : CuResolver} {i : Std.Usize} {globals names} {r : Option Std.U32} (near : i.val+32 ≤ Std.Usize.max) (h : CuResolver.lsda self i globals names = ok (.Ok r)) :
    match (generalizing := false) r with
    | some v => Leads self (i.val+24) (self.base.val+v.val) ∨ Elsewhere self (i.val+24)
    | none => ∀ t, self.base.val ≤ t → ¬ Leads self (i.val+24) t := by
  unfold CuResolver.lsda at h
  obtain ⟨j,add,wrap,isj⟩ := Straight.plusSize i 24#usize (by change i.val+24 ≤ _; omega)
  have isj : j.val = i.val+24 := isj
  simp only [add,wrap,lift,step_eq,bind_ok] at h
  obtain ⟨o,resolved,h⟩ := bound h
  cases o with
  | some off =>
    obtain ⟨q,fits,h⟩ := bound h
    cases q with
    | Err _ => obtain ⟨_,_,h⟩ := bound h; obtain ⟨_,_,h⟩ := bound h; simp at h
    | Ok v =>
      simp only [ok.injEq,core.result.Result.Ok.injEq] at h
      subst h
      rw [← isj]; exact .inl (small_run fits ▸ resolve_run resolved)
  | none =>
    obtain ⟨q,elsewhere,h⟩ := bound h
    obtain ⟨_,goes,h⟩ := bound h
    rcases continues goes with ⟨z,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    case inr => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,step_eq] at h
    cases z with
    | none =>
      simp only [ok.injEq,core.result.Result.Ok.injEq] at h
      subst h
      rw [← isj]; exact resolve_none resolved
    | some off =>
      obtain ⟨q,fits,h⟩ := bound h
      cases q with
      | Err _ => obtain ⟨_,_,h⟩ := bound h; obtain ⟨_,_,h⟩ := bound h; simp at h
      | Ok v =>
        simp only [ok.injEq,core.result.Result.Ok.injEq] at h
        subst h
        rw [← isj]; exact .inr (global_run elsewhere)

#print axioms resolve_run
#print axioms resolve_none
#print axioms lsda_run
end UnwindFields
