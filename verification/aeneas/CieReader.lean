import CieNumber
import ScanOn

/-! Reading a CIE from a list of bytes, and that the crate's reader does the same. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_read bald_eh_frame_read.augmentation
set_option linter.unusedSimpArgs false
namespace CieReader

abbrev Bytes := List Std.U8

/-- The bytes that are left, and the offset of the first of them in the CIE. -/
structure At where
  rest : Bytes
  off : Nat

/-- Why a CIE cannot be read, and where. -/
structure Fault where
  kind : CieErrorKind
  off : Nat

abbrev Step (α : Type) := Except Fault (α × At)

def byte (s : At) : Step Std.U8 :=
  match s.rest with
  | [] => .error ⟨.Truncated,s.off⟩
  | b :: r => .ok (b,⟨r,s.off + 1⟩)

def take (n : Nat) (s : At) : Step Bytes :=
  if n ≤ s.rest.length then .ok (s.rest.take n,⟨s.rest.drop n,s.off + n⟩) else .error ⟨.Truncated,s.off⟩

/-- A LEB128 number. A bad one is reported after the bytes that show it. -/
def number (signed : Bool) (s : At) : Step Int :=
  match bald_binary_read.decoded signed s.rest with
  | (.number v,n) => .ok (v,⟨s.rest.drop n,s.off + n⟩)
  | (.failure .Truncated,n) => .error ⟨.Truncated,s.off + n⟩
  | (.failure _,n) => .error ⟨.MalformedLeb128,s.off + n⟩

/-- The bytes up to a NUL, which is skipped. -/
def letters (s : At) : Step Bytes :=
  let n := s.rest.findIdx (· = 0#u8)
  if n < s.rest.length then .ok (s.rest.take n,⟨s.rest.drop (n + 1),s.off + (n + 1)⟩) else .error ⟨.Truncated,s.off⟩

/-- The reader is at this place. -/
def Reads (r : Reader) (s : At) : Prop :=
  r.cursor.position.val ≤ r.cursor.bytes.val.length ∧ r.cursor.bytes.val.drop r.cursor.position.val = s.rest ∧
    r.base.val + r.cursor.position.val = s.off ∧ s.off + s.rest.length ≤ Std.Usize.max

/-- The error has this kind and offset, which stops at the largest that fits. -/
def Reports (e : CieError) (f : Fault) : Prop := e.kind = f.kind ∧ e.offset.val = min f.off (2 ^ 32 - 1)

/-- The crate's answer and its reader afterwards are those of the list. -/
def Agrees {α β : Type} (same : α → β → Prop) (x : Step α) (out : core.result.Result β CieError × Reader) : Prop :=
  match x,out.1 with
  | .ok (a,s),.Ok b => same a b ∧ Reads out.2 s
  | .error f,.Err e => Reports e f
  | _,_ => False

/-- `?` on a value. -/
theorem goes {T : Type} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : core.result.Result T CieError) =
    ok (.Continue a) := by simp [core.result.Result.Insts.CoreOpsTry.branch]

/-- `?` on an error, which the caller returns. -/
theorem stops {T : Type} (e : CieError) : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T CieError) =
    ok (.Break (.Err e)) := by simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem raises {T : Type} (e : CieError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame CieError) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Both answers are errors, or both are values. -/
theorem Agrees.split {α β : Type} {same : α → β → Prop} {x : Step α} {out : core.result.Result β CieError × Reader} (h : Agrees same x out) :
    (∃ f e r, x = .error f ∧ out = (.Err e,r) ∧ Reports e f) ∨ ∃ a s b r, x = .ok (a,s) ∧ out = (.Ok b,r) ∧ same a b ∧ Reads r s := by
  obtain ⟨o,r⟩ := out
  cases x with
  | error f =>
    cases o with
    | Ok b => exact h.elim
    | Err e => exact .inl ⟨f,e,r,rfl,rfl,h⟩
  | ok p =>
    cases o with
    | Ok b => exact .inr ⟨p.1,p.2,b,r,rfl,rfl,h⟩
    | Err e => exact h.elim

theorem position_exact {r : Reader} {s : At} (h : Reads r s) : ∃ p, Reader.position r = ok p ∧ p.val = s.off := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨p,add,wadd,is⟩ := Straight.plusSize r.base r.cursor.position (by omega)
  refine ⟨p,?_,by omega⟩
  unfold Reader.position bald_eh_frame_read.bald_binary_read.Cursor.impl.position
  simp only [bind_ok,add,wadd]

theorem fail_exact {r : Reader} {s : At} (h : Reads r s) (kind : CieErrorKind) : ∃ e, Reader.fail r kind = ok e ∧ Reports e ⟨kind,s.off⟩ := by
  obtain ⟨p,run,is⟩ := position_exact h
  have max : Std.U32.max = 2 ^ 32 - 1 := by rw [Std.U32.max_eq]; norm_num
  unfold Reader.fail
  simp only [run,bind_ok]
  obtain ⟨t,conv,low,high⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec p)
  simp only [conv,bind_ok,lift]
  refine ⟨_,rfl,rfl,?_⟩
  change (core.result.Result.unwrap_or t core.num.U32.MAX).val = min s.off (2 ^ 32 - 1)
  by_cases fits : p.val ≤ Std.U32.max
  · obtain ⟨x,rfl,e⟩ := low fits
    change x.val = _
    omega
  · rw [high (by omega)]
    change (core.num.U32.MAX).val = _
    have : (core.num.U32.MAX).val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX,Std.U32.rMax]
    omega

private theorem cut (s : Slice Std.U8) (i n : Std.Usize) :
    ∃ o, bald_eh_frame_read.bald_binary_read.slice s i n = ok o ∧
      if i.val + n.val ≤ s.val.length then ∃ v, o = some v ∧ v.val = (s.val.drop i.val).take n.val
      else o = none := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none =>
    rw [h] at add
    simp at add
    refine ⟨none,?_,by rw [ite_eq_right (by omega)]⟩
    simp [bald_eh_frame_read.bald_binary_read.slice,bald_eh_frame_read.bald_binary_read.range_end,lift,h,core.option.Option.filter,
      core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    by_cases fit : i.val + n.val ≤ s.val.length <;>
      simp [bald_eh_frame_read.bald_binary_read.slice,bald_eh_frame_read.bald_binary_read.range_end,lift,h,core.option.Option.filter,
        bald_eh_frame_read.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,core.option.FromResidual.from_residual,eq,fit,
        core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,List.slice]

private theorem slice_exact (b : Slice Std.U8) (p n : Std.Usize) (le : p.val ≤ b.val.length) :
    (n.val ≤ b.val.length - p.val → ∃ t q, bald_eh_frame_read.bald_binary_read.slice b p n = ok (some t) ∧ t.val = (b.val.drop p.val).take n.val ∧
      p + n = ok q ∧ Std.Usize.wrapping_add p n = q ∧ q.val = p.val + n.val) ∧
    (b.val.length - p.val < n.val → bald_eh_frame_read.bald_binary_read.slice b p n = ok none) := by
  have top := b.property
  obtain ⟨o,run,is⟩ := cut b p n
  constructor
  · intro fits
    rw [ite_eq_left (by omega)] at is
    obtain ⟨v,rfl,val⟩ := is
    obtain ⟨q,add,wadd,isq⟩ := Straight.plusSize p n (by omega)
    exact ⟨v,q,run,val,add,wadd,isq⟩
  · intro short
    rw [ite_eq_right (by omega)] at is
    rw [run,is]

private theorem moved {r : Reader} {s : At} (h : Reads r s) (q : Std.Usize) (n : Nat) (isq : q.val = r.cursor.position.val + n) (le : n ≤ s.rest.length) :
    Reads { r with cursor := { r.cursor with position := q } } ⟨s.rest.drop n,s.off + n⟩ := by
  obtain ⟨a,b,c,d⟩ := h
  have len : s.rest.length = r.cursor.bytes.val.length - r.cursor.position.val := by rw [← b]; simp
  refine ⟨?_,?_,?_,?_⟩
  · change q.val ≤ r.cursor.bytes.val.length; omega
  · change r.cursor.bytes.val.drop q.val = s.rest.drop n
    rw [← b,List.drop_drop,isq]
  · change r.base.val + q.val = s.off + n; omega
  · change s.off + n + (s.rest.drop n).length ≤ _; rw [List.length_drop]; omega

theorem bytes_exact {r : Reader} {s : At} (h : Reads r s) (n : Std.Usize) :
    ∃ out, Reader.bytes r n = ok out ∧ Agrees (fun l (t : Slice Std.U8) => t.val = l) (take n.val s) out := by
  obtain ⟨a,b,c,d⟩ := id h
  have len : s.rest.length = r.cursor.bytes.val.length - r.cursor.position.val := by rw [← b]; simp
  obtain ⟨yes,no⟩ := slice_exact r.cursor.bytes r.cursor.position n a
  unfold Reader.bytes bald_eh_frame_read.bald_binary_read.Cursor.take take
  by_cases fits : n.val ≤ s.rest.length
  · obtain ⟨t,q,run,tv,add,wadd,isq⟩ := yes (by omega)
    refine ⟨(.Ok t,{ r with cursor := { r.cursor with position := q } }),?_,?_⟩
    · simp only [run,bind_ok,core.option.Try.branch,add,wadd,lift,uncurry,core.option.Option.ok_or_else]
    · rw [ite_eq_left fits]
      exact ⟨by change t.val = _; rw [tv,b],moved h q n.val isq fits⟩
  · obtain ⟨e,fail,is⟩ := fail_exact h .Truncated
    refine ⟨(.Err e,r),?_,?_⟩
    · simp only [no (by omega),bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,core.option.Option.ok_or_else,
        Reader.bytes.closure.Insts.CoreOpsFunctionFnOnceTupleCieError.call_once,fail]
    · rw [ite_eq_right fits]; exact is

theorem skip_exact {r : Reader} {s : At} (h : Reads r s) (n : Std.Usize) :
    ∃ out, Reader.skip r n = ok out ∧ Agrees (fun _ (_ : Unit) => True) (take n.val s) out := by
  obtain ⟨a,b,c,d⟩ := id h
  have len : s.rest.length = r.cursor.bytes.val.length - r.cursor.position.val := by rw [← b]; simp
  obtain ⟨yes,no⟩ := slice_exact r.cursor.bytes r.cursor.position n a
  unfold Reader.skip bald_eh_frame_read.bald_binary_read.Cursor.skip bald_eh_frame_read.bald_binary_read.Cursor.take take
  by_cases fits : n.val ≤ s.rest.length
  · obtain ⟨t,q,run,tv,add,wadd,isq⟩ := yes (by omega)
    refine ⟨(.Ok (),{ r with cursor := { r.cursor with position := q } }),?_,?_⟩
    · simp only [run,bind_ok,core.option.Try.branch,add,wadd,lift,uncurry,core.option.Option.ok_or,core.result.Result.map_err,core.option.Option.map,
        bald_eh_frame_read.bald_binary_read.Cursor.skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Tuple.call_once,bind_tc_ok]
    · rw [ite_eq_left fits]
      exact ⟨trivial,moved h q n.val isq fits⟩
  · obtain ⟨e,fail,is⟩ := fail_exact h .Truncated
    refine ⟨(.Err e,r),?_,?_⟩
    · simp only [no (by omega),bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,core.option.Option.ok_or,
        core.result.Result.map_err,core.option.Option.map,Reader.skip.closure.Insts.CoreOpsFunctionFnOnceTupleFailureCieError.call_once,fail,bind_tc_ok]
    · rw [ite_eq_right fits]; exact is

theorem byte_exact {r : Reader} {s : At} (h : Reads r s) :
    ∃ out, Reader.u8 r = ok out ∧ Agrees (fun a b => a = b) (byte s) out := by
  obtain ⟨a,b,c,d⟩ := id h
  have len : s.rest.length = r.cursor.bytes.val.length - r.cursor.position.val := by rw [← b]; simp
  have one : (1#usize : Std.Usize).val = 1 := by simp
  obtain ⟨yes,no⟩ := slice_exact r.cursor.bytes r.cursor.position 1#usize a
  unfold Reader.u8 bald_eh_frame_read.bald_binary_read.Cursor.read_u8 bald_eh_frame_read.bald_binary_read.Cursor.take byte
  obtain ⟨rest,off⟩ := s
  cases rest with
  | cons x xs =>
    obtain ⟨t,q,run,tv,add,wadd,isq⟩ := yes (by simp only [List.length_cons] at len; omega)
    have tv : t.val = [x] := by rw [tv,b,one]; rfl
    refine ⟨(.Ok x,{ r with cursor := { r.cursor with position := q } }),?_,rfl,?_⟩
    · simp only [run,bind_ok,core.option.Try.branch,add,wadd,lift,uncurry,core.option.Option.ok_or_else,core.slice.Slice.first,tv,List.head?_cons]
    · exact moved h q 1 (by omega) (by simp)
  | nil =>
    obtain ⟨e,fail,is⟩ := fail_exact h .Truncated
    refine ⟨(.Err e,r),?_,is⟩
    simp only [no (by simp only [List.length_nil] at len; omega),bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry,
      core.option.Option.ok_or_else,Reader.u8.closure.Insts.CoreOpsFunctionFnOnceTupleCieError.call_once,fail]

private theorem decoded_le (signed : Bool) (l : Bytes) : (bald_binary_read.decoded signed l).2 ≤ l.length := by
  unfold bald_binary_read.decoded
  simp only
  split
  · exact Nat.le_refl _
  · split
    · dsimp only; omega
    · split <;> (dsimp only; omega)

theorem unsigned_exact {r : Reader} {s : At} (h : Reads r s) :
    ∃ out, Reader.uleb r = ok out ∧ Agrees (fun (v : Int) (x : Std.U64) => v = x.val) (number false s) out := by
  obtain ⟨x,q,run,le,is⟩ := CieNumber.unsigned_exact r.cursor.bytes r.cursor.position
  rw [h.2.1] at is
  have := decoded_le false s.rest
  rw [is] at this
  have m := moved h q (q.val - r.cursor.position.val) (by omega) this
  unfold Reader.uleb bald_eh_frame_read.bald_binary_read.Cursor.read_uleb128 number
  rw [is]
  cases x with
  | Ok v =>
    refine ⟨(.Ok v,{ r with cursor := { r.cursor with position := q } }),?_,⟨rfl,m⟩⟩
    simp only [run,bind_ok,uncurry,CieNumber.carry,core.result.Result.map_err]
  | Err e =>
    cases e <;>
      [obtain ⟨e,fail,is⟩ := fail_exact m .Truncated; obtain ⟨e,fail,is⟩ := fail_exact m .MalformedLeb128;
        obtain ⟨e,fail,is⟩ := fail_exact m .MalformedLeb128] <;>
      exact ⟨(.Err e,{ r with cursor := { r.cursor with position := q } }),by
        simp only [run,bind_ok,uncurry,CieNumber.carry,CieNumber.same,core.result.Result.map_err,
          Reader.uleb.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorCieError.call_once,Reader.leb_error,fail,bind_tc_ok],is⟩

theorem alignment_exact {r : Reader} {s : At} (h : Reads r s) :
    ∃ out, Reader.data_alignment r = ok out ∧ Agrees (fun (v : Int) (x : DataAlignment) => v = (x : Std.I64).val) (number true s) out := by
  obtain ⟨x,q,run,le,is⟩ := CieNumber.signed_exact r.cursor.bytes r.cursor.position
  rw [h.2.1] at is
  have := decoded_le true s.rest
  rw [is] at this
  have m := moved h q (q.val - r.cursor.position.val) (by omega) this
  unfold Reader.data_alignment bald_eh_frame_read.bald_binary_read.Cursor.read_sleb128 number
  rw [is]
  cases x with
  | Ok v =>
    refine ⟨(.Ok v,{ r with cursor := { r.cursor with position := q } }),?_,⟨rfl,m⟩⟩
    simp only [run,bind_ok,uncurry,CieNumber.carry,core.result.Result.map_err,core.result.Result.map,bind_tc_ok,
      P.Insts.CoreOpsFunctionFnOnceTupleI64DataAlignment.call_once,DataAlignment.constructor]
  | Err e =>
    cases e <;>
      [obtain ⟨e,fail,is⟩ := fail_exact m .Truncated; obtain ⟨e,fail,is⟩ := fail_exact m .MalformedLeb128;
        obtain ⟨e,fail,is⟩ := fail_exact m .MalformedLeb128] <;>
      exact ⟨(.Err e,{ r with cursor := { r.cursor with position := q } }),by
        simp only [run,bind_ok,uncurry,CieNumber.carry,CieNumber.same,core.result.Result.map_err,core.result.Result.map,
          Reader.data_alignment.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorCieError.call_once,Reader.leb_error,fail,bind_tc_ok],is⟩

theorem letters_exact {r : Reader} {s : At} (h : Reads r s) :
    ∃ out, Reader.skip_cstr r = ok out ∧ Agrees (fun l (t : Slice Std.U8) => t.val = l) (letters s) out := by
  obtain ⟨rest,cut,tv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨r.cursor.position⟩ r.cursor.bytes h.1)
  have cut : bald_eh_frame_read.bald_binary_read.Cursor.remaining r.cursor = ok rest := cut
  have tv : rest.val = s.rest := by rw [← h.2.1]; exact tv
  have top := rest.property
  obtain ⟨o,j,scan,found⟩ := ScanOn.position Reader.skip_cstr.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool ()
    (fun b => decide (b = 0#u8)) rest (fun x _ => rfl)
  unfold Reader.skip_cstr letters
  simp only [cut,bind_ok,core.slice.Slice.iter,scan,uncurry]
  cases o with
  | none =>
    have all : ¬ s.rest.findIdx (· = 0#u8) < s.rest.length := by
      rw [List.findIdx_lt_length]
      rintro ⟨x,mem,is⟩
      have := found x (by rw [tv]; exact mem)
      rw [this] at is
      cases is
    obtain ⟨e,fail,is⟩ := fail_exact h .Truncated
    refine ⟨(.Err e,r),?_,by simp only [all,ite_false]; exact is⟩
    simp only [core.option.Option.ok_or_else,Reader.skip_cstr.closure_1.Insts.CoreOpsFunctionFnOnceTupleCieError.call_once,fail,bind_ok,bind_tc_ok,
      stops,raises]
  | some m =>
    obtain ⟨a,x,b,shape,pos,miss,yes⟩ := found
    rw [tv] at shape
    have at_ : s.rest.findIdx (· = 0#u8) = m.val := by
      rw [shape,List.findIdx_append,List.findIdx_eq_length_of_false miss,ite_eq_right (Nat.lt_irrefl _),List.findIdx_cons,yes,pos]
      simp
    have lt : m.val < s.rest.length := by rw [shape,pos]; simp
    obtain ⟨n,add,wadd,isn⟩ := Straight.plusSize m 1#usize (by change m.val + 1 ≤ _; rw [tv] at top; omega)
    have isn : n.val = m.val + 1 := isn
    obtain ⟨⟨o,r'⟩,skip,is⟩ := skip_exact h n
    rw [take,ite_eq_left (by omega),isn] at is
    obtain ⟨t,head,hv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨m⟩ rest
      (by change m.val ≤ rest.val.length; rw [tv]; omega))
    have head : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest ⟨m⟩ = ok t := head
    cases o with
    | Err e => exact is.elim
    | Ok u =>
      refine ⟨(.Ok t,r'),?_,?_⟩
      · simp only [core.option.Option.ok_or_else,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,add,wadd,skip,uncurry,head,lift]
      · simp only [at_,lt,ite_true]
        refine ⟨?_,is.2⟩
        change t.val = _
        rw [hv,tv]
        simp [List.slice]

#print axioms alignment_exact
end CieReader
