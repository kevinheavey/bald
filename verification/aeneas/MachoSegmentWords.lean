import MachoWriteAt
import StubBytes
import MachoCommands

/-! The names and numbers of a segment command, as Bald writes them. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoOctets (octets)
open MachoWriteAt
open bald_macho_commands
namespace MachoSegmentWords
set_option linter.unusedSimpArgs false

/-- The image has `n` bytes to fill between the cursor and `tail`. -/
def Room (out : Slice Std.U8) (off : Std.Usize) (done_ : List UInt8) (n : Nat) (tail : List UInt8) : Prop :=
  ∃ mid, mid.length = n ∧ At out off done_ (mid ++ tail)

theorem put_room {out : Slice Std.U8} {off : Std.Usize} {pre tail : List UInt8} {n k : Nat} (at_ : Room out off pre n tail) (b : Slice Std.U8)
    {B : List UInt8} (is : octets b.val = B) (size : B.length = k) (room : k ≤ n) :
    ∃ out' off', bald_macho_core.put out off b = ok (out',off') ∧ Room out' off' (pre ++ B) (n-k) tail := by
  obtain ⟨mid,mid_,at_⟩ := at_
  have long : b.val.length = k := by rw [← size,← is]; simp
  obtain ⟨e,add,wadd,s,back,z,cut,copied,done_⟩ := copy at_ b (by rw [List.length_append]; omega)
  refine ⟨back z,e,by simp only [bald_macho_core.put,add,wadd,lift,bind_ok,cut,uncurry,copied],mid.drop k,by rw [List.length_drop,mid_],?_⟩
  rw [is,long,List.drop_append_of_le_length (by omega)] at done_
  exact done_

/-- Whether an architecture has 64-bit words. -/
def wide : bald_macho_core.Arch → Bool
  | .Arm => false
  | _ => true

theorem is_wide (a : bald_macho_core.Arch) : bald_macho_core.Arch.is_64 a = ok (wide a) := by cases a <;> exact Straight.pass rfl _

def word (a : bald_macho_core.Arch) (v : Nat) : List UInt8 := if wide a then le 8 v else le 4 v

def unit (a : bald_macho_core.Arch) : Nat := if wide a then 8 else 4

theorem word_length (a : bald_macho_core.Arch) (v : Nat) : (word a v).length = unit a := by unfold word unit; split <;> simp

/-- An address or a size is written in the architecture's word, or refused if it needs a longer one. -/
theorem word_room {out : Slice Std.U8} {off : Std.Usize} {pre tail : List UInt8} {n : Nat} (at_ : Room out off pre n tail) (a : bald_macho_core.Arch)
    (v : Std.U64) (field : Str) (room : unit a ≤ n) : ∃ r out' off', put_word out off a v field = ok (r,out',off') ∧
      ((v.val < 256^unit a ∧ r = .Ok () ∧ Room out' off' (pre ++ word a v.val) (n-unit a) tail) ∨ (¬ v.val < 256^unit a ∧ ∃ e, r = .Err e)) := by
  unfold put_word
  rw [is_wide]
  simp only [bind_ok]
  cases w : wide a with
  | true =>
    have u : unit a = 8 := by simp [unit,w]
    obtain ⟨out',off',run,done_⟩ := put_room at_ (Array.to_slice (core.num.U64.to_le_bytes v)) (word64 v) (by simp) (by omega : 8 ≤ n)
    refine ⟨.Ok (),out',off',by simp only [ite_true,lift,bind_ok,run,uncurry],.inl ⟨by rw [u]; exact v.hBounds,rfl,?_⟩⟩
    rw [u,word,w]; exact done_
  | false =>
    have u : unit a = 4 := by simp [unit,w]
    obtain ⟨r,conv,fits,over⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
    by_cases small : v.val ≤ Std.U32.max
    · obtain ⟨x,rfl,x_⟩ := fits small
      obtain ⟨out',off',run,done_⟩ := put_room at_ (Array.to_slice (core.num.U32.to_le_bytes x)) (word32 x) (by simp) (by omega : 4 ≤ n)
      refine ⟨.Ok (),out',off',by simp only [Bool.false_eq_true,ite_false,conv,lift,bind_ok,run,uncurry,core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch],.inl ⟨by rw [u]; scalar_tac,rfl,?_⟩⟩
      rw [u,word,w,← x_]; exact done_
    · obtain rfl := over (by omega)
      refine ⟨.Err (.Wide field),out,off,?_,.inr ⟨by rw [u]; scalar_tac,_,rfl⟩⟩
      simp only [Bool.false_eq_true,ite_false,conv,bind_ok]
      have h : core.result.Result.map_err put_word.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefused
          (.Err () : core.result.Result Std.U32 core.num.error.TryFromIntError) field = ok (.Err (.Wide field)) := Straight.pass rfl _
      simp only [h,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact Straight.pass (x := (.Err (.Wide field) : core.result.Result Unit Refused)) (Straight.pass (x := Refused.Wide field) rfl _) _

/-- Whether a name can be cut at `n`: at an end, or before a byte that starts a character. -/
def Cut (s : List Std.U8) (n : Nat) : Prop := n = 0 ∨ n = s.length ∨ ∃ b, s[n]? = some b ∧ (b.val < 128 ∨ 192 ≤ b.val)

private theorem cut_run (s : Str) : ∀ (left : Nat) (n : Std.Usize), n.val = left → left ≤ s.val.length → ∃ m, bald_macho_types.to_name16_loop s n = ok m ∧
    m.val ≤ n.val ∧ Cut s.val m.val ∧ (Cut s.val n.val → m = n) := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  intro left
  induction left with
  | zero =>
    intro n n_ le
    refine ⟨n,?_,Nat.le_refl _,.inl n_,fun _ => rfl⟩
    unfold bald_macho_types.to_name16_loop
    rw [loop.eq_def]
    have : core.str.Str.is_char_boundary s n = ok true := by
      unfold core.str.Str.is_char_boundary
      cases h : s.val[n.val]? with
      | none => have := List.getElem?_eq_none_iff.mp h; simp; omega
      | some b => simp [n_]
    simp only [bald_macho_types.to_name16_loop.body,this,bind_ok,ite_true]
  | succ left ih =>
    intro n n_ le
    have test : ∃ b, core.str.Str.is_char_boundary s n = ok b ∧ (b = true ↔ Cut s.val n.val) := by
      unfold core.str.Str.is_char_boundary Cut
      cases h : s.val[n.val]? with
      | none => have := List.getElem?_eq_none_iff.mp h; exact ⟨_,rfl,by simp; omega⟩
      | some b =>
        obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp h
        exact ⟨_,rfl,by simp [show ¬ n.val = s.val.length by omega,or_assoc]⟩
    obtain ⟨b,run,b_⟩ := test
    cases b with
    | true =>
      refine ⟨n,?_,Nat.le_refl _,b_.mp rfl,fun _ => rfl⟩
      unfold bald_macho_types.to_name16_loop
      rw [loop.eq_def]
      simp only [bald_macho_types.to_name16_loop.body,run,bind_ok,ite_true]
    | false =>
      obtain ⟨p,sub,wsub,p_⟩ := Straight.minusSize n 1#usize (by change 1 ≤ _; omega)
      have p_ : p.val = n.val-1 := p_
      obtain ⟨m,go,m1,m2,_⟩ := ih p (by omega) (by omega)
      refine ⟨m,?_,by omega,m2,fun c => absurd (b_.mpr c) (by simp)⟩
      have body : bald_macho_types.to_name16_loop.body s n = ok (.cont p) := by
        simp only [bald_macho_types.to_name16_loop.body,run,bind_ok,Bool.false_eq_true,ite_false,sub,wsub,lift]
      unfold bald_macho_types.to_name16_loop at go ⊢
      rw [loop.eq_def]
      exact (Straight.pass body _).trans go

/-- A name in a field of 16 bytes, with zeros behind it. A longer one is cut where a character starts. -/
theorem name_exact (s : Str) : ∃ a, bald_macho_types.to_name16 s = ok a ∧ ∃ n ≤ min s.val.length 16, Cut s.val n ∧ (s.val.length ≤ 16 → n = s.val.length) ∧
    octets (Array.to_slice a).val = octets (s.val.take n) ++ List.replicate (16-n) 0 := by
  have len : (Slice.len s).val = s.val.length := by simp
  have least : (core.cmp.impls.OrdUsize.min (Slice.len s) 16#usize).val = min s.val.length 16 := by simp
  obtain ⟨n,run,n1,n2,n3⟩ := cut_run s _ (core.cmp.impls.OrdUsize.min (Slice.len s) 16#usize) rfl (by rw [least]; omega)
  rw [least] at n1 n3
  let z : Array Std.U8 16#usize := Array.repeat 16#usize 0#u8
  have zeros : (Array.to_slice z).val = List.replicate 16 0#u8 := by simp [z,Array.to_slice,Array.repeat]
  obtain ⟨⟨part,back⟩,lent,part_,size,put⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    ⟨n⟩ (Array.to_slice z) (by change n.val ≤ (Array.to_slice z).val.length; rw [zeros]; simp; omega))
  obtain ⟨h,head,h_⟩ := Stub.head s n (by omega)
  have size : part.val.length = n.val := size
  have long : h.val.length = n.val := by rw [h_,List.length_take]; omega
  obtain ⟨w,copied,eq⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part h (by
    change part.val.length = h.val.length; omega))
  subst eq
  have back_ : (back w).val = w.val ++ List.replicate (16-n.val) 0#u8 := by
    rw [put,zeros]
    have fits : min w.val.length ((List.replicate 16 0#u8).length-0) = w.val.length := by simp; omega
    simp only [List.setSlice!,fits,List.take_length,List.take_zero,List.nil_append,Nat.zero_add,List.drop_replicate,long]
    have g : min n.val ((List.replicate 16 0#u8).length-0) = n.val := by simp; omega
    rw [g,List.take_of_length_le (by omega)]
  have whole : (back w).val.length = 16 := by rw [back_]; simp; omega
  refine ⟨Array.from_slice z (back w),?_,n.val,n1,n2,?_,?_⟩
  · have lends : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) z ⟨n⟩ =
        ok (part,fun o => Array.from_slice z (back o)) := (Straight.pass lent _).trans rfl
    have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨n⟩ = ok w := head
    unfold bald_macho_types.to_name16
    refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
    refine (Straight.pass (x := core.cmp.impls.OrdUsize.min (Slice.len s) 16#usize) rfl _).trans ?_
    refine (Straight.pass run _).trans ?_
    refine (Straight.pass lends _).trans ?_
    refine (Straight.pass read _).trans ?_
    exact (Straight.pass copied _).trans rfl
  · intro short
    rw [n3 (.inr (.inl (by omega))),least]; omega
  · have same : (Array.to_slice (Array.from_slice z (back w))).val = (back w).val := by
      refine (show ∀ a : Array Std.U8 16#usize, (Array.to_slice a).val = a.val from fun a => by simp [Array.to_slice]) _ |>.trans ?_
      exact Array.from_slice_val z (back w) whole
    rw [same,back_,h_,octets,List.map_append,List.map_replicate]; rfl

#print axioms word_room
#print axioms name_exact

end MachoSegmentWords
