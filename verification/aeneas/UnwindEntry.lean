import UnwindEnd
import UnwindPerson

/-! What `CuResolver::entry` makes of one compact record: nothing if its function is folded, missing or empty, else an entry with what the
record says, and one where the function ends. These theorems are about records that Bald accepts. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item)
open UnwindFinish (step_eq)
open UnwindRecord UnwindPerson
namespace UnwindEntry

set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- What Bald writes for the record at `at_`. -/
structure Wrote (σ : Type) [Foreign σ] (self : CuResolver) (inputs : UnwindInfoInputs) (at_ : Nat) (ps ps' : bald_macho_input.PointerSymbols) (e stop : Item) : Prop where
  loose : ∃ i : Std.Usize, i.val = at_ ∧ CuResolver.is_folded self inputs.folds i = ok false
  function : ∃ (i : Std.Usize) (off : Std.U64), i.val = at_ ∧ CuResolver.resolve self i = ok (some off) ∧ e.func_off.val = off.val
  length : ∃ (i j : Std.Usize) (len finish : Std.U32), i.val = at_+8 ∧ j.val = at_ ∧ bald_binary_read.read_u32_le self.bytes i = ok (some len) ∧ len.val ≠ 0 ∧
    finish.val = e.func_off.val+len.val ∧ CuResolver.boundary self inputs j finish = ok stop.func_off
  code : ∃ (i j : Std.Usize) (enc person : Std.U32), i.val = at_+12 ∧ j.val = at_ ∧ bald_binary_read.read_u32_le self.bytes i = ok (some enc) ∧
    (∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps) ∧
    CuResolver.personality (σ := σ) self j inputs.personality_indices inputs.object_names ps = ok (.Ok person,ps') ∧
    Coded inputs.arch enc.val person.val e.lsda_off.isSome inputs.fde_offsets.val (e.func_off.val+self.base.val) e.encoding.val
  lsda : ∃ i : Std.Usize, i.val = at_ ∧ CuResolver.lsda self i inputs.globals inputs.object_names = ok (.Ok e.lsda_off)
  stop : stop.encoding = 0#u32 ∧ stop.lsda_off = none

/-- Why a record brings nothing. -/
def Skips (self : CuResolver) (inputs : UnwindInfoInputs) (at_ : Nat) : Prop :=
  ∃ i : Std.Usize, i.val = at_ ∧ (CuResolver.is_folded self inputs.folds i = ok true ∨ CuResolver.resolve self i = ok none ∨
    ∃ j : Std.Usize, j.val = at_+8 ∧ bald_binary_read.read_u32_le self.bytes j = ok (some 0#u32))

theorem entry_run {self : CuResolver} {inputs : UnwindInfoInputs} {at_ : Std.Usize} {fr fr' : Frames} {ps ps' : bald_macho_input.PointerSymbols} {r}
    (near : at_.val+32 ≤ Std.Usize.max) (frames : fr.fdes = inputs.fde_offsets)
    (valid : ∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps) (h : CuResolver.entry (σ := σ) self inputs at_ fr ps = ok (.Ok r,fr',ps')) :
    fr'.fdes = inputs.fde_offsets ∧ (∀ m, self.objects.val[UScalar.val self.object_index]? = some m → Valid σ m ps') ∧ match r with
      | none => Skips self inputs at_.val
      | some p => ∃ e stop, p.val = [e,stop] ∧ Wrote σ self inputs at_.val ps ps' e stop := by
  unfold CuResolver.entry at h
  obtain ⟨folded,isFolded,h⟩ := bound h
  cases folded with
  | true =>
    simp only [ite_true,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨frames,valid,at_,rfl,.inl isFolded⟩
  | false =>
  simp only [Bool.false_eq_true,ite_false] at h
  obtain ⟨o,place,h⟩ := bound h
  cases o with
  | none =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨frames,valid,at_,rfl,.inr (.inl place)⟩
  | some off =>
  obtain ⟨i8,add8,wrap8,is8⟩ := Straight.plusSize at_ 8#usize (by simp; omega)
  obtain ⟨i12,add12,wrap12,is12⟩ := Straight.plusSize at_ 12#usize (by simp; omega)
  simp only [add8,wrap8,add12,wrap12,lift,step_eq,bind_ok] at h
  obtain ⟨o,readLength,h⟩ := bound h
  cases o with
  | none =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    simp at h
  | some len =>
  simp only at h
  split at h
  · next zero =>
    simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨frames,valid,at_,rfl,.inr (.inr ⟨i8,is8,by rw [readLength,zero]⟩)⟩
  next nonzero =>
  obtain ⟨o,readCode,h⟩ := bound h
  cases o with
  | none =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    simp at h
  | some enc =>
  obtain ⟨⟨person,ps1⟩,named,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨person,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact (stops h).elim
  obtain ⟨table,tabled,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨table,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact (stops h).elim
  obtain ⟨⟨coded,fr1⟩,codes,h⟩ := bound h
  obtain ⟨_,goes,h⟩ := bound h
  rcases continues goes with ⟨coded,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  case inr => exact (stops h).elim
  obtain ⟨kept,coded_⟩ := encoding_run (personality_small named) codes
  obtain ⟨o,try_,h⟩ := bound h
  cases o with
  | Err _ =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    simp at h
  | Ok start =>
  have start_is : start.val = off.val := by
    obtain ⟨r,try',ok_,err_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec off)
    rw [try_,ok.injEq] at try'
    by_cases big : Std.U32.max < off.val
    · rw [err_ big] at try'; cases try'
    · obtain ⟨w,is,isw⟩ := ok_ (by omega)
      rw [is] at try'; cases try'; exact isw
  obtain ⟨o,ends,h⟩ := bound h
  obtain ⟨o',run,_,made⟩ := UnwindEnd.ended ⟨start,coded,table⟩ len
  rw [ends,ok.injEq] at run
  subst run
  cases o with
  | none =>
    obtain ⟨_,_,h⟩ := bound h
    obtain ⟨_,_,h⟩ := bound h
    simp at h
  | some a =>
  obtain ⟨finish,isf,isa⟩ := made a rfl
  have zero : Array.index_usize a 0#usize = ok ⟨start,coded,table⟩ := by simp [Array.index_usize,isa]
  have one : Array.index_usize a 1#usize = ok ⟨finish,0#u32,none⟩ := by simp [Array.index_usize,isa]
  simp only [zero,one,step_eq,bind_ok] at h
  obtain ⟨last,room,h⟩ := bound h
  simp only [ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  refine ⟨kept.trans frames,(personality_run near valid named).1,⟨start,coded,table⟩,⟨last,0#u32,none⟩,rfl,⟨at_,rfl,isFolded⟩,⟨at_,off,rfl,place,start_is⟩,
    ⟨i8,at_,len,finish,is8,rfl,readLength,fun z => nonzero (UScalar.eq_of_val_eq z),isf,room⟩,
    ⟨i12,at_,enc,person,is12,rfl,readCode,valid,named,?_⟩,⟨at_,rfl,tabled⟩,rfl,rfl⟩
  rw [← frames]
  have : core.option.Option.is_some table = table.isSome := by cases table <;> rfl
  rw [this] at coded_
  simpa only [start_is] using coded_

#print axioms entry_run
end UnwindEntry
