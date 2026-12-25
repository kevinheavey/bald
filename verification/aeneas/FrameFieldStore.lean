import FrameImage
import FrameStores

/-! What one relocation stores in its `.eh_frame` record, and where. With `FrameStores` this gives what an FDE holds. -/
open Aeneas Aeneas.Std Result bald_output_eh_reloc
namespace FrameFieldStore
open LinkLayout FrameField

/-- `position` finds exactly the fields that lie in their record, among those that begin before its end. -/
theorem position_exact (offset record : Std.U64) (width len : Std.Usize) (before : offset.val < record.val+len.val)
    (room : len.val+width.val < 2^64) :
    ∃ r, position offset record width len = ok r ∧ ∀ at_ : Std.Usize, r = some at_ ↔
      offset.val = record.val+at_.val ∧ at_.val+width.val ≤ len.val := by
  have a := Std.U64.checked_sub_bv_spec offset record
  have wide {u : Std.Usize} : (UScalar.cast .U64 u : Std.U64).val = u.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have h := u.hBounds; have : 2 ^ UScalarTy.Usize.numBits ≤ 2^64 := Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with e | e <;> simp [e]); exact Nat.lt_of_lt_of_le h this)
  unfold position
  cases x : Std.U64.checked_sub offset record with
  | none =>
    rw [x] at a
    refine ⟨none,by simp only [lift,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual],?_⟩
    simp only at a
    exact fun at_ => ⟨(fun h => by cases h),(fun h => by omega)⟩
  | some d =>
    rw [x] at a
    simp only at a
    obtain ⟨z,add,wrap,sum⟩ := Straight.plus64 d (UScalar.cast .U64 width) (by rw [wide]; scalar_tac)
    have both := And.intro add wrap
    rw [wide] at sum
    simp only [lift,bind_ok,core.option.Try.branch,both]
    by_cases fits : z ≤ UScalar.cast .U64 len
    · have fits_ : z.val ≤ len.val := by rw [← wide]; exact fits
      have back : (UScalar.cast .Usize d : Std.Usize).val = d.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show d.val ≤ len.val by omega) len.hBounds)
      rw [ite_eq_left fits]
      refine ⟨_,rfl,fun at_ => ⟨(fun h => ?_),(fun h => ?_)⟩⟩
      · obtain rfl := Option.some.inj h
        rw [back]; omega
      · exact congrArg some (UScalar.eq_of_val_eq (by rw [back]; omega))
    · have fits_ : ¬z.val ≤ len.val := by rw [← wide]; exact fits
      rw [ite_eq_right fits]
      exact ⟨none,rfl,fun at_ => ⟨(fun h => by cases h),(fun h => by omega)⟩⟩

theorem below : ∀ l : List Std.U8, Stub.unsigned l < 256^l.length
  | [] => by simp [Stub.unsigned]
  | b :: l => by
    have := below l
    have := b.hBounds
    simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]
    simp only [UScalarTy.numBits] at this
    omega

/-- The same store, as `bald-eh-frame-runs` names it. -/
def same : _root_.bald_output_eh_reloc.bald_eh_frame_runs.stores.Store → _root_.bald_eh_frame_runs.stores.Store
  | .Nothing => .Nothing
  | .Byte a v => .Byte a v
  | .Half a v => .Half a v
  | .Word a v => .Word a v
  | .Long a v => .Long a v
  | .Pointer p q => .Pointer p q

theorem half_value (v : Std.U16) : Stub.unsigned (FrameStores.half false v).val = v.val := by
  simp only [FrameStores.half,Bool.false_eq_true,ite_false,Array.to_slice,Slice.from_val]; exact LeFields.value16 v

theorem word_value (v : Std.U32) : Stub.unsigned (FrameStores.word false v).val = v.val := by
  simp only [FrameStores.word,Bool.false_eq_true,ite_false,Array.to_slice,Slice.from_val]; exact LeFields.value32 v

theorem long_value (v : Std.U64) : Stub.unsigned (FrameStores.long false v).val = v.val := by
  simp only [FrameStores.long,Bool.false_eq_true,ite_false,Array.to_slice,Slice.from_val]; exact LeFields.value64 v

/-- The bytes of a field. -/
def bytes (f : Form) : Nat := match f with
  | .wide => 8
  | .rel16 | .bits16 => 2
  | _ => 4

/-- **One relocation stores the bits that the reference gives its field**, at the given place and in as many bytes as the field
has. It fails for exactly the values that `FrameField.agrees` names. -/
theorem store_exact (k : EhReloc) (f : Form) (rel : Bool) (known : form k = some (f,rel)) (at_ : Std.Usize) (symbol : Std.U64)
    (addend : Std.I64) (place : Std.U64) :
    ∃ r, k.store at_ symbol addend place false = ok r ∧
      (r = none ↔ ¬(f.admit (expression rel symbol addend place) ∧ Whole k symbol addend)) ∧
      ∀ s, r = some s → (∀ n, at_.val+bytes f ≤ n → FrameStores.Inside n (same s)) ∧
        ∃ v : List Std.U8, v.length = bytes f ∧ Stub.unsigned v = f.bits (expression rel symbol addend place) ∧
          ∀ out, FrameStores.put false (same s) out = out.setSlice! at_.val v := by
  obtain ⟨o,run,is⟩ := agrees k f rel known symbol addend place
  generalize expression rel symbol addend place = x at is ⊢
  by_cases good : f.admit x ∧ Whole k symbol addend
  · rw [ite_eq_left good] at is
    obtain ⟨v,rfl,val⟩ := Option.map_eq_some_iff.mp is
    cases k <;> simp only [form,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known <;> obtain ⟨rfl,rfl⟩ := known <;>
      simp only [EhReloc.store,run,bind_ok,core.option.Try.branch,lift] <;>
      refine ⟨_,rfl,⟨(by simp),(fun h => absurd good h)⟩,?_⟩ <;> rintro s ⟨⟩ <;>
      refine ⟨fun n h => h,_,?_,?_,fun out => rfl⟩ <;>
      first
        | simp [FrameStores.half,FrameStores.word,FrameStores.long,bytes]; done
        | exact (long_value v).trans val
        | (refine (word_value (UScalar.cast .U32 v)).trans ?_
           rw [UScalar.cast_val_eq,val]
           refine Nat.mod_eq_of_lt ?_
           simp only [Form.bits,Form.width,UScalarTy.numBits]; omega)
        | (refine (half_value (UScalar.cast .U16 v)).trans ?_
           rw [UScalar.cast_val_eq,val]
           refine Nat.mod_eq_of_lt ?_
           simp only [Form.bits,Form.width,UScalarTy.numBits]; omega)
  · rw [ite_eq_right good] at is
    obtain rfl := Option.map_eq_none_iff.mp is
    refine ⟨none,?_,⟨fun _ => good,fun _ => rfl⟩,fun s h => by cases h⟩
    cases k <;> simp only [form,reduceCtorEq] at known <;>
      simp only [EhReloc.store,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual]

/-- What an FDE's relocations store when only the one of row `one` does anything: the range-checked distance from the FDE's code
address, `record+8` in its input section, to the relocation's value. `Inv` holds of the state between relocations. -/
def Code {R E : Type} (inst : _root_.bald_eh_frame_runs.stores.Relocate R E) (Inv : R → Prop) (first last one : Nat) (record : Std.U64)
    (len : Std.Usize) (symbol fde : Std.U64) (addend : Std.I64) (Bad : E → Prop) : Prop :=
  ∀ (i : Std.Usize) (w : R) (out : Slice Std.U8), i.val < last → first ≤ i.val → Inv w → ∃ r w', inst.store w i out = ok (r,w') ∧
    (∀ e, r = .Err e → Bad e) ∧ ∀ s, r = .Ok s → Inv w' ∧ if i.val = one then ∃ (offset place : Std.U64) (at_ : Std.Usize) (s' : _root_.bald_output_eh_reloc.bald_eh_frame_runs.stores.Store),
        offset.val = record.val+8 ∧ position offset record 4#usize len = ok (some at_) ∧ place.val = fde.val+at_.val ∧
        EhReloc.Pc32.store at_ symbol addend place false = ok (some s') ∧ s = same s'
      else s = .Nothing

open Classical in
/-- The code address that the relocation stores into the FDE at `fde`. -/
noncomputable def stored (symbol : Std.U64) (addend : Std.I64) (fde : Std.U64) : Std.U32 :=
  if h : ∃ v, EhReloc.Pc32.value symbol addend (core.num.U64.wrapping_add fde 8#u64) false = ok (some v) then UScalar.cast .U32 h.choose else 0#u32

/-- An FDE of the output: the input's bytes with another CIE pointer and code address. -/
noncomputable def made (input : List Std.U8) (back : Std.U32) (symbol : Std.U64) (addend : Std.I64) (fde : Std.U64) : List Std.U8 :=
  input.take 4 ++ (LeFields.bytes back).val ++ (LeFields.bytes (stored symbol addend fde)).val ++ input.drop 12

theorem reaches {symbol place v : Std.U64} {addend : Std.I64} (ran : EhReloc.Pc32.value symbol addend place false = ok (some v)) {code at_ : Nat}
    (target : (symbol.val : Int)+addend.val = code) (isPlace : place.val = at_) (low : code < 2^63 ∧ at_ < 2^63) : ∃ w, LinkReference.Frames.relative code at_ = .ok w := by
  obtain ⟨o,ran',is⟩ := agrees .Pc32 .signed true rfl symbol addend place
  obtain rfl : some v = o := by simpa using ran.symm.trans ran'
  by_cases good : (-2147483648 ≤ (code : Int)-at_ && (code : Int)-at_ < 2147483648) = true
  · exact ⟨_,by simp only [LinkReference.Frames.relative,good]; rfl⟩
  · rw [ite_eq_right (fun h => good (by
      have : signed64 ((code : Int)-at_) = (code : Int)-at_ := by unfold signed64 modulus; omega
      simpa [expression,target,isPlace,Form.admit,this] using h.1))] at is
    cases is

/-- A relocation is refused only if its distance does not fit. -/
theorem far {symbol place : Std.U64} {addend : Std.I64} {at_ : Std.Usize} (ran : EhReloc.Pc32.store at_ symbol addend place false = ok none) {code from_ : Nat}
    (target : (symbol.val : Int)+addend.val = code) (isPlace : place.val = from_) : ¬∃ w, LinkReference.Frames.relative code from_ = .ok w := by
  rintro ⟨w,near⟩
  obtain ⟨o,ran',is,_⟩ := store_exact .Pc32 .signed true rfl at_ symbol addend place
  obtain rfl : none = o := by simpa using ran.symm.trans ran'
  refine is.mp rfl ⟨?_,trivial⟩
  have good : (-2147483648 ≤ (code : Int)-from_ && (code : Int)-from_ < 2147483648) = true := by
    by_contra c
    simp only [LinkReference.Frames.relative,Bool.eq_false_of_not_eq_true c] at near
    cases near
  have good : -2147483648 ≤ (code : Int)-from_ ∧ (code : Int)-from_ < 2147483648 := by simpa using good
  have : signed64 ((code : Int)-from_) = (code : Int)-from_ := by unfold signed64 modulus; omega
  simpa [expression,target,isPlace,Form.admit,this] using good

theorem stored_exact (symbol fde : Std.U64) (addend : Std.I64) (at_ : Nat) (isFde : fde.val = at_) (room : at_+8 < 2^64) :
    ∃ (place : Std.U64) (o : Option Std.U64), place.val = at_+8 ∧ EhReloc.Pc32.value symbol addend place false = ok o ∧
      stored symbol addend fde = match o with | some v => UScalar.cast .U32 v | none => 0#u32 := by
  obtain ⟨place,isPlace⟩ : ∃ p : Std.U64, p.val = at_+8 := ⟨⟨BitVec.ofNat 64 (at_+8)⟩,Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨o,ran,_⟩ := agrees .Pc32 .signed true rfl symbol addend place
  have place_ : core.num.U64.wrapping_add fde 8#u64 = place := UScalar.eq_of_val_eq (by
    rw [core.num.U64.wrapping_add_val_eq,isPlace,isFde]
    exact Nat.mod_eq_of_lt (by scalar_tac))
  refine ⟨place,o,isPlace,ran,?_⟩
  unfold stored
  rw [place_,ran]
  cases o with
  | none => rw [dite_eq_right (by simp)]
  | some v =>
    have h : ∃ x, (ok (some v) : Result (Option Std.U64)) = ok (some x) := ⟨v,rfl⟩
    rw [dite_eq_left h]
    exact congrArg (UScalar.cast .U32) (Option.some.inj (Eq.mp ok.injEq h.choose_spec)).symm

/-- The bytes of `made` are those that `FrameImage` asks for. -/
theorem made_exact {symbol fde cie : Std.U64} {addend : Std.I64} {frames origin off : Nat} {r : LinkReference.Frames.Live} {back : Std.U32}
    (input : Slice Std.U8) (reads : FrameImage.Reads input.val r) (isFde : fde.val = frames+off) (isCie : cie.val = frames+origin)
    (target : (symbol.val : Int)+addend.val = r.span.start) (room : frames+off+8 < 2^64) (points : cie_pointer fde cie = ok (some back)) :
    FrameImage.Wrote frames origin off r (made input.val back symbol addend fde) := by
  obtain ⟨place,o,isPlace,ran,isPc⟩ := stored_exact symbol fde addend (frames+off) isFde room
  unfold made
  rw [isPc]
  refine ⟨input.val,fde,cie,symbol,place,addend,reads,isFde,isCie,isPlace,target,fun back' pc' a b => ?_⟩
  rw [points] at a
  obtain rfl : back = back' := by simpa only [ok.injEq,Option.some.injEq] using a
  rw [ran] at b
  obtain rfl : o = some pc' := by simpa only [ok.injEq] using b
  rfl

/-- **Rendering an FDE gives what `FrameImage` asks for**: its relocations, then its CIE pointer. The bytes do not depend on what the
place held before. `FrameRender.stores` proves `Code` for the lookups in `bald-output-eh-record`. -/
theorem wrote {R E : Type} {inst : _root_.bald_eh_frame_runs.stores.Relocate R E} {Inv : R → Prop} {first last : Std.Usize} {one : Nat}
    {record symbol fde cie : Std.U64} {addend : Std.I64} {frames origin off : Nat} {r : LinkReference.Frames.Live} {back : Std.U32}
    (input : Slice Std.U8)
    (reads : FrameImage.Reads input.val r) (isFde : fde.val = frames+off) (isCie : cie.val = frames+origin)
    (target : (symbol.val : Int)+addend.val = r.span.start) (room : frames+off+8 < 2^64)
    (order : first.val ≤ last.val) (from_ : first.val ≤ one) (upto : one < last.val)
    {Bad : E → Prop}
    (code : Code inst Inv first.val last.val one record input.len symbol fde addend Bad) (points : cie_pointer fde cie = ok (some back)) :
    FrameImage.Wrote frames origin off r (made input.val back symbol addend fde) ∧
      ∀ (out : Slice Std.U8) (w : R), out.val.length = input.val.length → Inv w →
      ∃ q w' out', _root_.bald_eh_frame_runs.stores.relocate false inst w first last input none out = ok (q,w',out') ∧
        out'.val.length = input.val.length ∧ (∀ e, q = .Err e → Bad e) ∧ (q = .Ok () → Inv w' ∧ ∃ done_ : Slice Std.U8,
          _root_.bald_eh_frame_runs.stores.link false out' back = ok done_ ∧ done_.val = made input.val back symbol addend fde ∧
            (r.span.start < 2^63 ∧ frames+off+8 < 2^63 → ∃ v, LinkReference.Frames.relative r.span.start (frames+off+8) = .ok v)) := by
  have size := reads.length
  have long_ : 12 ≤ input.val.length := by omega
  have small : input.val.length < 4294967301 := by
    have a := reads.size
    have b := below ((input.val.drop 0).take 4)
    have c : 256^((input.val.drop 0).take 4).length ≤ 256^4 := Nat.pow_le_pow_right (by omega) (by simp)
    unfold LeFields.word at a
    omega
  refine ⟨made_exact input reads isFde isCie target room points,fun out w len inv => ?_⟩
  obtain ⟨place,o,isPlace,ran,isPc⟩ := stored_exact symbol fde addend (frames+off) isFde room
  let pc : Std.U32 := match o with | some v => UScalar.cast .U32 v | none => 0#u32
  have isPc : stored symbol addend fde = pc := isPc.trans (by cases o <;> rfl)
  let store : Nat → List Std.U8 → _root_.bald_eh_frame_runs.stores.Store := fun j _ => if j = one then .Word 8#usize pc else .Nothing
  have gives : FrameStores.Gives inst (fun i v => first.val ≤ i ∧ Inv v ∧ (one < i → o.isSome)) store last.val input.val.length Bad := by
    intro i v buf low ⟨from_,held,some_⟩ size
    obtain ⟨q,w',run,bad,is⟩ := code i v buf low from_ held
    refine ⟨q,w',run,bad,fun s h => ?_⟩
    obtain ⟨held,is⟩ := is s h
    by_cases eq : i.val = one
    · rw [ite_eq_left eq] at is
      obtain ⟨offset,place',at_,s',o1,o2,o3,o4,rfl⟩ := is
      obtain ⟨z,found,all⟩ := position_exact offset record 4#usize input.len (by rw [o1]; simp; omega) (by simp; omega)
      obtain rfl : z = some at_ := by rw [found] at o2; simpa only [ok.injEq] using o2
      have here := (all at_).mp rfl
      have eight : at_ = 8#usize := UScalar.eq_of_val_eq (by simp; omega)
      subst eight
      obtain rfl : place' = place := UScalar.eq_of_val_eq (by rw [o3,isPlace,isFde]; simp)
      simp only [EhReloc.store,ran,bind_ok] at o4
      cases o with
      | none => simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual,ok.injEq,reduceCtorEq] at o4
      | some v =>
        simp only [core.option.Try.branch,bind_ok,lift,ok.injEq,Option.some.injEq] at o4
        subst o4
        refine ⟨by simp only [store,eq,ite_true,same,pc],?_,Nat.le_succ_of_le from_,held,fun _ => rfl⟩
        simp only [same,FrameStores.Inside]
        simp; omega
    · rw [ite_eq_right eq] at is
      subst is
      exact ⟨by simp only [store,eq,ite_false],trivial,Nat.le_succ_of_le from_,held,fun h => some_ (by omega)⟩
  obtain ⟨q,w',out',run,same_,bad,held⟩ := FrameStores.fde_exact first last input out len long_ order one from_ upto pc back
      (fun j o _ _ => rfl) gives w ⟨Nat.le_refl _,inv,fun h => by omega⟩
  refine ⟨q,w',out',run,same_,bad,fun h => ?_⟩
  obtain ⟨⟨_,inv',some_⟩,done_,link_,is⟩ := held h
  obtain ⟨v,rfl⟩ := Option.isSome_iff_exists.mp (some_ upto)
  exact ⟨inv',done_,link_,by unfold made; rw [isPc]; exact is,reaches ran target isPlace⟩

/-- A record whose relocations store nothing holds its input's bytes. -/
theorem copied {R E : Type} {inst : _root_.bald_eh_frame_runs.stores.Relocate R E} {Inv : R → Prop} {first last : Std.Usize}
    {record symbol fde : Std.U64} {addend : Std.I64} (input : Slice Std.U8) (order : first.val ≤ last.val)
    {Bad : E → Prop} (code : Code inst Inv first.val last.val last.val record input.len symbol fde addend Bad) (out : Slice Std.U8) (w : R)
    (len : out.val.length = input.val.length) (inv : Inv w) :
    ∃ q w' out', _root_.bald_eh_frame_runs.stores.relocate false inst w first last input none out = ok (q,w',out') ∧
      out'.val.length = input.val.length ∧ (∀ e, q = .Err e → Bad e) ∧ (q = .Ok () → Inv w' ∧ out'.val = input.val) := by
  have gives : FrameStores.Gives inst (fun i v => first.val ≤ i ∧ Inv v) (fun _ _ => .Nothing) last.val input.val.length Bad := by
    intro i v buf low ⟨from_,held⟩ size
    obtain ⟨q,w',run,bad,is⟩ := code i v buf low from_ held
    refine ⟨q,w',run,bad,fun s h => ?_⟩
    obtain ⟨held,is⟩ := is s h
    rw [ite_eq_right (by omega)] at is
    subst is
    exact ⟨rfl,trivial,Nat.le_succ_of_le from_,held⟩
  obtain ⟨q,w',out',run,same_,bad,held⟩ := FrameStores.relocate_exact false first last input out none len (fun _ h => by cases h) order gives w
    ⟨Nat.le_refl _,inv⟩
  refine ⟨q,w',out',run,same_,bad,fun h => ⟨(held h).1.2,?_⟩⟩
  rw [(held h).2,FrameStores.applied_nothing false _ _ _ fun _ _ _ _ => rfl]
  rfl

#print axioms position_exact
#print axioms store_exact
#print axioms wrote
#print axioms copied
end FrameFieldStore
