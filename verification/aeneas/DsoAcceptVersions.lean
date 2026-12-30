import DsoAccept
import DsoVerneed
import DsoTableLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! LLD's check of the version tables, which Bald makes in LLD mode, accepts a table of needed versions with whole records. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open Stub (field unsigned)
open Relr.Elf (number)
open LinkBytes (bytes)
open bald_dso_tables bald_input_policy.versions
open bald_elf_abi (Shdr)
open HashedNames (get_index)
open SystemLink.Stages (wholeAsks wholeNeeds)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem plus16 (x y : Std.U16) (h : x.val + y.val ≤ Std.U16.max) : ∃ z, x + y = ok z ∧ Std.U16.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  obtain ⟨z,run,v⟩ := Straight.result (Std.U16.add_spec h)
  have v : z.val = x.val + y.val := by simpa using v
  refine ⟨z,run,UScalar.eq_of_val_eq ?_,v⟩
  rw [Std.U16.wrapping_add_val_eq,v]
  exact Nat.mod_eq_of_lt (by simp; scalar_tac)

theorem order_little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl

theorem u32_read (k : Std.Usize) (s : Slice Std.U8) (h : k.val + 4 ≤ s.val.length) : ∃ v, u32_at k s = ok v ∧ v.val = unsigned (field s.val k.val 4) := by
  have most := s.property
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize k 4#usize (by show k.val + 4 ≤ _; omega)
  have ee : e.val = k.val + 4 := ee
  obtain ⟨r,cut,val⟩ := Stub.middle s k e (by omega) (by omega)
  obtain ⟨a,copy,same_⟩ := Stub.array (n := 4#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U32.from_le_bytes a,?_,?_⟩
  · unfold u32_at bald_binary_read.endian.ByteOrder.get_at.default
    simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
      Std.bind_ok,bind_tc_ok]
    rw [order_little]; rfl
  · rw [Stub.word32,same_,val,ee]; simp [field]

theorem u16_read (k : Std.Usize) (s : Slice Std.U8) (h : k.val + 2 ≤ s.val.length) : ∃ v, u16_at k s = ok v ∧ v.val = unsigned (field s.val k.val 2) := by
  have most := s.property
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize k 2#usize (by show k.val + 2 ≤ _; omega)
  have ee : e.val = k.val + 2 := ee
  obtain ⟨r,cut,val⟩ := Stub.middle s k e (by omega) (by omega)
  obtain ⟨a,copy,same_⟩ := Stub.array (n := 2#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U16.from_le_bytes a,?_,?_⟩
  · unfold u16_at bald_binary_read.endian.ByteOrder.get_at.default
    simp only [U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
      core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
      Std.bind_ok,bind_tc_ok]
    rw [order_little]; rfl
  · rw [Stub.word16,same_,val,ee]; simp [field]

theorem got {d s : Slice Std.U8} {a z : Std.Usize} (le : a.val ≤ z.val) (fits : z.val ≤ d.val.length)
    (get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok (some s)) : s.val = (d.val.drop a.val).take (z.val-a.val) := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at get
  rw [ite_eq_left ⟨le,fits⟩] at get
  cases same get
  simp [List.slice]

/-- A record of 16 bytes in the section that starts at `start`. -/
theorem record_read {d v : Slice Std.U8} {start size : Nat} (cut : v.val = field d.val start size) (fits : start + size ≤ d.val.length) {at_ : Std.Usize}
    (room : at_.val + 16 ≤ size) (wide : 2^63 ≤ Std.Usize.max) (small : size < 2^32) :
    ∃ s, record v at_ = ok (.Ok s) ∧ s.val.length = 16 ∧ ∀ k n, k + n ≤ 16 → unsigned (field s.val k n) = number (bytes d.val) (start+at_.val+k) n := by
  have len : v.val.length = size := by rw [cut]; simp [field]; omega
  obtain ⟨z,add,z_⟩ := adds (x := at_) (y := 16#usize) (by show at_.val + 16 ≤ _; omega)
  have z_ : z.val = at_.val + 16 := z_
  obtain ⟨s,get⟩ := gets (d := v) (a := at_) (z := z) (by omega) (by omega)
  have is : s.val = field v.val at_.val 16 := by
    rw [got (by omega) (by omega) get,z_]
    simp [field]
  refine ⟨s,?_,by rw [is]; simp [field]; omega,fun k n inside => ?_⟩
  · unfold record
    simp only [add,lift,Std.bind_ok,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,get]
  · rw [is,cut,field_field _ _ _ _ _ inside,field_field _ _ _ _ _ (by omega),LinkFields.number_unsigned _ _ _ (by omega)]
    congr 2; omega

/-- An offset in a table that ends with a zero byte is one of a string. -/
theorem string_read {t : Slice Std.U8} {off : Std.U32} (inside : off.val < t.val.length) (ended : t.val.getLast? = some 0#u8) : string t off = ok (.Ok ()) := by
  have k_ : (UScalar.cast .Usize off : Std.Usize).val = off.val := widened off
  obtain ⟨s,get⟩ := rest (d := t) (a := UScalar.cast .Usize off) (by omega)
  have is : s.val = t.val.drop off.val := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at get
    rw [ite_eq_left (by show (UScalar.cast .Usize off : Std.Usize).val ≤ t.val.length; omega)] at get
    cases same get
    simp [k_]
  have mem : 0#u8 ∈ s.val := by
    rw [is]
    have : (t.val.drop off.val).getLast? = some 0#u8 := by rw [List.getLast?_drop,ite_eq_right (by omega)]; exact ended
    exact List.mem_of_getLast? this
  have any (l : List Std.U8) (h : 0#u8 ∈ l) : List.anyM (m := Result) (core.cmp.PartialEqU8.eq 0#u8) l = ok true := by
    induction l with
    | nil => cases h
    | cons x l ih =>
      rw [List.anyM]
      have one : core.cmp.PartialEqU8.eq 0#u8 x = ok (decide (0#u8 = x)) := rfl
      rw [one]
      by_cases e : 0#u8 = x
      · simp only [e,decide_true,Std.bind_ok,bind_tc_ok]; rfl
      · simp only [e,decide_false,Std.bind_ok,bind_tc_ok]
        exact ih ((List.mem_cons.mp h).resolve_left e)
  unfold string
  simp only [lift,Std.bind_ok,get]
  have found : core.option.Option.is_some_and string.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Bool (some s) () = ok true := by
    show string.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Bool.call_once () s = _
    unfold string.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Bool.call_once core.slice.Slice.contains
    exact any _ mem
  simp only [found,Std.bind_ok,ite_true]

section records
variable {d v t : Slice Std.U8} {start size : Nat} (cut : v.val = field d.val start size) (fits : start + size ≤ d.val.length)
  (wide : 2^63 ≤ Std.Usize.max) (small : size < 2^32) (ended : t.val.length ≠ 0 → t.val.getLast? = some 0#u8)
include wide small

/-- What follows the records of a library: the step to the next one. -/
theorem steps {at_ : Std.Usize} {ordinal i : Std.U32} {need : Slice Std.U8} (len : need.val.length = 16) (near : at_.val ≤ size) (before : ordinal.val < i.val)
    (on : ordinal.val + 1 < i.val → 16 ≤ unsigned (field need.val 12 4)) (count : Std.U16) (a z : Std.U16) (over : ¬ a.val < z.val) (aux : Std.Usize) :
    ∃ r b, verneed_loop0_loop0.body i v t at_ ordinal need count ⟨a,z⟩ aux = ok (.done (r,none,b)) ∧
      verneed_loop0_loop1.body i v t at_ ordinal need count ⟨a,z⟩ aux = ok (.done (r,none,b)) ∧
      (ordinal.val + 1 < i.val → r.val = at_.val + unsigned (field need.val 12 4)) := by
  obtain ⟨o',add,wrap,o_⟩ := Straight.plus32 ordinal 1#u32 (by show ordinal.val + 1 ≤ _; scalar_tac)
  have o_ : o'.val = ordinal.val + 1 := o_
  obtain ⟨n,read,n_⟩ := u32_read 12#usize need (by show 12 + 4 ≤ _; omega)
  have n_ : n.val = unsigned (field need.val 12 4) := n_
  have k_ : (UScalar.cast .Usize n : Std.Usize).val = n.val := widened n
  by_cases more : ordinal.val + 1 < i.val
  · have far := on more
    have small' : n.val < 2^32 := n.bv.isLt
    obtain ⟨r,step,r_⟩ := adds (x := at_) (y := UScalar.cast .Usize n) (by omega)
    have less : (o' < i) = True := eq_true (by show o'.val < i.val; omega)
    have enough : ((UScalar.cast .Usize n : Std.Usize) < 16#usize) = False := eq_false (by show ¬ (UScalar.cast .Usize n : Std.Usize).val < 16; omega)
    refine ⟨r,true,?_,?_,fun _ => by omega⟩
    · unfold verneed_loop0_loop0.body
      simp only [last16 a z over,Std.bind_ok,uncurry,add,wrap,lift,less,ite_true,read,enough,ite_false,step,core.option.Option.Insts.AnyhowContextTNever.context,
        core.result.Result.Insts.CoreOpsTry.branch]
    · unfold verneed_loop0_loop1.body
      simp only [last16 a z over,Std.bind_ok,uncurry,add,wrap,lift,less,ite_true,read,enough,ite_false,step,core.option.Option.Insts.AnyhowContextTNever.context,
        core.result.Result.Insts.CoreOpsTry.branch]
  · have less : (o' < i) = False := eq_false (by show ¬ o'.val < i.val; omega)
    refine ⟨at_,false,?_,?_,fun h => absurd h more⟩
    · unfold verneed_loop0_loop0.body
      simp only [last16 a z over,Std.bind_ok,uncurry,add,wrap,lift,less,ite_false]
    · unfold verneed_loop0_loop1.body
      simp only [last16 a z over,Std.bind_ok,uncurry,add,wrap,lift,less,ite_false]

include cut fits ended in
/-- The records of one library. -/
theorem asks_whole {at_ : Std.Usize} {ordinal i : Std.U32} {need : Slice Std.U8} (len : need.val.length = 16) (near : at_.val ≤ size) (before : ordinal.val < i.val)
    (on : ordinal.val + 1 < i.val → 16 ≤ unsigned (field need.val 12 4)) (total : Std.U16) :
    ∀ (count q : Nat) (a : Std.U16) (aux : Std.Usize), a.val + count = total.val → (count ≠ 0 → start + aux.val = q) →
      wholeAsks (bytes d.val) (start+size) t.val.length count q = true →
      ∃ r b, verneed_loop0_loop0 ⟨a,total⟩ i v t at_ ordinal need total aux = ok (r,none,b) ∧
        (ordinal.val + 1 < i.val → r.val = at_.val + unsigned (field need.val 12 4)) := by
  intro count
  induction count with
  | zero =>
    intro q a aux left _ _
    obtain ⟨r,b,run,_,is⟩ := steps (v := v) (t := t) wide small len near before on total a total (by omega) aux
    exact ⟨r,b,by unfold verneed_loop0_loop0; exact LoopRounds.last run,is⟩
  | succ count ih =>
    intro q a aux left here whole
    have here := here (Nat.succ_ne_zero _)
    unfold wholeAsks at whole
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at whole
    obtain ⟨⟨room,label⟩,next_⟩ := whole
    obtain ⟨a',isA,go⟩ := more16 a total (by omega)
    obtain ⟨s,read,s16,is⟩ := record_read cut fits (at_ := aux) (by omega) wide small
    obtain ⟨n8,read8,n8_⟩ := u32_read 8#usize s (by show 8 + 4 ≤ _; omega)
    have n8_ : n8.val = number (bytes d.val) (q+8) 4 := by rw [n8_,show (8#usize : Std.Usize).val = 8 from rfl,is 8 4 (by decide),here]
    have named := string_read (t := t) (off := n8) (by omega) (ended (by omega))
    obtain ⟨a'',add,wrap,a''_⟩ := plus16 a 1#u16 (by show a.val + 1 ≤ _; scalar_tac)
    have a''_ : a''.val = a.val + 1 := a''_
    by_cases last : count = 0
    · have less : (a'' < total) = False := eq_false (by show ¬ a''.val < total.val; omega)
      obtain ⟨r,b,run,is⟩ := ih 0 a' aux (by omega) (fun h => absurd last h) (by rw [last]; rfl)
      refine ⟨r,b,?_,is⟩
      rw [← run]
      unfold verneed_loop0_loop0
      refine LoopRounds.more ?_
      unfold verneed_loop0_loop0.body
      simp only [go,Std.bind_ok,uncurry,read,core.result.Result.Insts.AnyhowContext.context,core.result.Result.Insts.CoreOpsTry.branch,read8,named,add,wrap,lift,less,ite_false]
    · obtain ⟨far,whole⟩ := next_.resolve_left last
      have less : (a'' < total) = True := eq_true (by show a''.val < total.val; omega)
      obtain ⟨n12,read12,n12_⟩ := u32_read 12#usize s (by show 12 + 4 ≤ _; omega)
      have n12_ : n12.val = number (bytes d.val) (q+12) 4 := by rw [n12_,show (12#usize : Std.Usize).val = 12 from rfl,is 12 4 (by decide),here]
      have k_ : (UScalar.cast .Usize n12 : Std.Usize).val = n12.val := widened n12
      have small' : n12.val < 2^32 := n12.bv.isLt
      obtain ⟨aux',step,aux_⟩ := adds (x := aux) (y := UScalar.cast .Usize n12) (by omega)
      have enough : ((UScalar.cast .Usize n12 : Std.Usize) < 16#usize) = False := eq_false (by show ¬ (UScalar.cast .Usize n12 : Std.Usize).val < 16; omega)
      obtain ⟨r,b,run,is⟩ := ih (q + number (bytes d.val) (q+12) 4) a' aux' (by omega) (fun _ => by omega) whole
      refine ⟨r,b,?_,is⟩
      rw [← run]
      unfold verneed_loop0_loop0
      refine LoopRounds.more ?_
      unfold verneed_loop0_loop0.body
      simp only [go,Std.bind_ok,uncurry,read,core.result.Result.Insts.AnyhowContext.context,core.result.Result.Insts.CoreOpsTry.branch,read8,named,add,wrap,lift,less,ite_true,
        read12,enough,ite_false,step,core.option.Option.Insts.AnyhowContextTNever.context]

include cut fits ended in
/-- The records of all libraries. -/
theorem needs_whole (total : Std.U32) : ∀ (count p : Nat) (a : Std.U32) (at_ : Std.Usize), a.val + count = total.val → (count ≠ 0 → start + at_.val = p) →
    wholeNeeds (bytes d.val) (start+size) t.val.length count p = true → verneed_loop0 ⟨a,total⟩ total v t at_ = ok (.Ok ()) := by
  intro count
  induction count with
  | zero =>
    intro p a at_ left _ _
    unfold verneed_loop0
    refine LoopRounds.last ?_
    unfold verneed_loop0.body
    simp only [last32 a total (by omega),Std.bind_ok,uncurry]
  | succ count ih =>
    intro p a at_ left here whole
    have here := here (Nat.succ_ne_zero _)
    unfold wholeNeeds at whole
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at whole
    obtain ⟨⟨⟨⟨room,revision⟩,label⟩,asks⟩,next_⟩ := whole
    obtain ⟨a',isA,go⟩ := more32 a total (by omega)
    obtain ⟨s,read,s16,is⟩ := record_read cut fits (at_ := at_) (by omega) wide small
    obtain ⟨n0,read0,n0_⟩ := u16_read 0#usize s (by show 0 + 2 ≤ _; omega)
    have n0_ : n0.val = number (bytes d.val) p 2 := by rw [n0_,show (0#usize : Std.Usize).val = 0 from rfl,is 0 2 (by decide),here]; rfl
    have one : (n0 != 1#u16) = false := by
      rw [show n0 = 1#u16 from UScalar.eq_of_val_eq (by rw [n0_,revision]; rfl)]; rfl
    obtain ⟨n4,read4,n4_⟩ := u32_read 4#usize s (by show 4 + 4 ≤ _; omega)
    have n4_ : n4.val = number (bytes d.val) (p+4) 4 := by rw [n4_,show (4#usize : Std.Usize).val = 4 from rfl,is 4 4 (by decide),here]
    have named := string_read (t := t) (off := n4) (by omega) (ended (by omega))
    obtain ⟨n2,read2,n2_⟩ := u16_read 2#usize s (by show 2 + 2 ≤ _; omega)
    have n2_ : n2.val = number (bytes d.val) (p+2) 2 := by rw [n2_,show (2#usize : Std.Usize).val = 2 from rfl,is 2 2 (by decide),here]
    obtain ⟨n8,read8,n8_⟩ := u32_read 8#usize s (by show 8 + 4 ≤ _; omega)
    have n8_ : n8.val = number (bytes d.val) (p+8) 4 := by rw [n8_,show (8#usize : Std.Usize).val = 8 from rfl,is 8 4 (by decide),here]
    have k_ : (UScalar.cast .Usize n8 : Std.Usize).val = n8.val := widened n8
    have small' : n8.val < 2^32 := n8.bv.isLt
    obtain ⟨aux,step,aux_⟩ := adds (x := at_) (y := UScalar.cast .Usize n8) (by omega)
    have next12 : unsigned (field s.val 12 4) = number (bytes d.val) (p+12) 4 := by rw [is 12 4 (by decide),here]
    have on : a.val + 1 < total.val → 16 ≤ unsigned (field s.val 12 4) := fun more => by
      rw [next12]; exact (next_.resolve_left (by omega)).1
    -- What is left after the records of this library.
    have rest_ (r : Std.Usize) (isR : a.val + 1 < total.val → r.val = at_.val + unsigned (field s.val 12 4)) : verneed_loop0 ⟨a',total⟩ total v t r = ok (.Ok ()) := by
      by_cases last : count = 0
      · exact ih 0 a' r (by omega) (fun h => absurd last h) (by rw [last]; rfl)
      · exact ih _ a' r (by omega) (fun _ => by rw [isR (by omega),next12]; omega) (next_.resolve_left last).2
    by_cases none_ : n2 = 0#u16
    · obtain ⟨r,b,_,run,isR⟩ := steps (v := v) (t := t) (at_ := at_) (ordinal := a) (i := total) wide small s16 (by omega) (by omega) on n2 0#u16 n2 (by rw [none_]; decide) aux
      have run : verneed_loop0_loop1 ⟨0#u16,n2⟩ total v t at_ a s n2 aux = ok (r,none,b) := by unfold verneed_loop0_loop1; exact LoopRounds.last run
      rw [← rest_ r isR]
      unfold verneed_loop0
      refine LoopRounds.more ?_
      have zero : (n2 != 0#u16) = false := by rw [none_]; rfl
      unfold verneed_loop0.body
      simp only [go,Std.bind_ok,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch,read0,one,Bool.false_eq_true,ite_false,read4,named,read2,read8,lift,zero,step,
        core.option.Option.Insts.AnyhowContextTNever.context,run]
      split <;> rfl
    · have some_ : n2.val ≠ 0 := fun h => none_ (UScalar.eq_of_val_eq h)
      obtain ⟨far,asks⟩ := asks.resolve_left (by omega)
      obtain ⟨r,b,run,isR⟩ := asks_whole cut fits wide small ended (at_ := at_) (ordinal := a) (i := total) s16 (by omega) (by omega) on n2 n2.val (p + number (bytes d.val) (p+8) 4) 0#u16 aux (by simp)
        (fun _ => by omega) (by rw [n2_]; exact asks)
      rw [← rest_ r isR]
      unfold verneed_loop0
      refine LoopRounds.more ?_
      have zero : (n2 != 0#u16) = true := by simpa using none_
      have enough : ((UScalar.cast .Usize n8 : Std.Usize) < 16#usize) = False := eq_false (by show ¬ (UScalar.cast .Usize n8 : Std.Usize).val < 16; omega)
      unfold verneed_loop0.body
      simp only [go,Std.bind_ok,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch,read0,one,Bool.false_eq_true,ite_false,read4,named,read2,read8,lift,zero,ite_true,enough,step,
        core.option.Option.Insts.AnyhowContextTNever.context,run]
      split <;> rfl
end records

/-- The bytes of a section that is in the file. -/
theorem bytes_read (host : Host σ) {d : Slice Std.U8} {x : Shdr} (fits : x.sh_offset.val + x.sh_size.val ≤ d.val.length) :
    ∃ v, bald_input_policy.versions.bytes d x = ok (.Ok v) ∧ v.val = field d.val x.sh_offset.val x.sh_size.val := by
  have most := d.property
  obtain ⟨a,one,a_⟩ := host.whole x.sh_offset
  obtain ⟨n,two,n_⟩ := host.whole x.sh_size
  obtain ⟨z,add,z_⟩ := adds (x := a) (y := n) (by omega)
  obtain ⟨s,get⟩ := gets (d := d) (a := a) (z := z) (by omega) (by omega)
  refine ⟨s,?_,?_⟩
  · unfold bald_input_policy.versions.bytes
    simp only [one,two,add,lift,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.Insts.AnyhowContextTNever.context,get]
  · rw [got (by omega) (by omega) get,z_,a_,n_]
    simp [field]

/-- LLD's rules for the version tables. -/
structure Checked (d : List Std.U8) (hs : List Shdr) : Prop where
  index : ∀ x ∈ hs, x.sh_type.val = 0x6fffffff → ∃ t, hs[x.sh_link.val]? = some t ∧ t.sh_type.val = 11
  needed : ∀ x ∈ hs, x.sh_type.val = 0x6ffffffe → x.sh_offset.val + x.sh_size.val ≤ d.length ∧ ∃ t, hs[x.sh_link.val]? = some t ∧ Strings d t ∧
    wholeNeeds (bytes d) (x.sh_offset.val+x.sh_size.val) t.sh_size.val x.sh_info.val x.sh_offset.val = true

theorem verneed_accepts (host : Host σ) {d : Slice Std.U8} (small : d.val.length < 2^32) (wide : 2^63 ≤ Std.Usize.max) {hs : Slice Shdr} (good : Checked d.val hs.val)
    {x : Shdr} (mem : x ∈ hs.val) (kind : x.sh_type.val = 0x6ffffffe) : verneed d hs x = ok (.Ok ()) := by
  obtain ⟨fits,t,link,strings,whole⟩ := good.needed x mem kind
  obtain ⟨v,read,v_⟩ := bytes_read host fits
  obtain ⟨s,text,s_⟩ := bytes_read host strings.fits
  have room := strings.fits
  have len : s.val.length = t.sh_size.val := by rw [s_]; simp [field]; omega
  have k_ : (UScalar.cast .Usize x.sh_link : Std.Usize).val = x.sh_link.val := widened x.sh_link
  have three : (t.sh_type != bald_elf_types.SHT_STRTAB) = false := by
    rw [show t.sh_type = bald_elf_types.SHT_STRTAB from UScalar.eq_of_val_eq (by rw [strings.kind,bald_elf_types.SHT_STRTAB]; rfl)]; simp
  have run := needs_whole (t := s) v_ fits wide (by omega) (fun some_ => ((strings.bounded s_).resolve_left fun h => some_ (by rw [h]; rfl)).2) x.sh_info x.sh_info.val
    x.sh_offset.val 0#u32 0#usize (by simp) (fun _ => by simp) (by rw [len]; exact whole)
  unfold verneed
  simp only [read,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift,get_index,k_,link,core.option.Option.Insts.AnyhowContextTNever.context,three,
    Bool.false_eq_true,ite_false,text,run]

/-- Bald's check of the version tables in LLD mode accepts them. -/
theorem check_accepts (host : Host σ) {d : Slice Std.U8} (small : d.val.length < 2^32) (wide : 2^63 ≤ Std.Usize.max) {hs : Slice Shdr} (good : Checked d.val hs.val) (nm : Str) :
    check nm d hs = ok (.Ok ()) := by
  suffices gives : Gives (check nm d hs) fun r => r = .Ok () by obtain ⟨_,run,rfl⟩ := gives; exact run
  unfold check check_loop
  refine .next (P := fun it => it = ⟨hs,0⟩) ⟨_,rfl,rfl⟩ fun it _ it_ => ?_
  subst it_
  refine loop_gives (fun x : core.slice.iter.Iter Shdr => x.slice = hs ∧ x.i ≤ hs.val.length) (fun x => hs.val.length - x.i) _ ?_ _ ⟨rfl,Nat.zero_le _⟩
  rintro ⟨s,i⟩ ⟨same_,top⟩
  dsimp only at same_ top ⊢
  subst same_
  unfold check_loop.body
  cases rest_ : s.val.drop i with
  | nil =>
    refine .next ⟨_,LoopRounds.noItem s i rest_,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    exact ⟨_,rfl,rfl⟩
  | cons h xs =>
    obtain ⟨go,after,mem⟩ := LoopRounds.item s i h xs rest_
    have here : i < s.val.length := by
      by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at rest_; cases rest_
    refine .next ⟨_,go,rfl⟩ fun x _ (x_ : _ = _) => ?_
    subst x_
    dsimp only
    have needs (kind : h.sh_type = bald_elf_types.SHT_GNU_VERNEED) : verneed d s h = ok (.Ok ()) :=
      verneed_accepts host small wide good mem (by rw [kind,bald_elf_types.SHT_GNU_VERNEED]; rfl)
    refine .either (fun kind => ?_) fun _ => ?_
    · obtain ⟨t,link,eleven⟩ := good.index h mem (by rw [kind,bald_elf_types.SHT_GNU_VERSYM]; rfl)
      refine .plain ?_
      have k_ : (UScalar.cast .Usize h.sh_link : Std.Usize).val = h.sh_link.val := widened h.sh_link
      refine .next (P := fun o => o = some t) ⟨_,get_index _ _,by rw [k_]; exact link⟩ fun o _ o_ => ?_
      subst o_
      refine .next (P := fun b => b = true) ⟨_,rfl,decide_eq_true (UScalar.eq_of_val_eq (by rw [eleven,bald_elf_types.SHT_DYNSYM]; rfl))⟩ fun b _ b_ => ?_
      subst b_
      refine .either (fun _ => ?_) fun h => absurd rfl h
      refine .either (fun kind => ?_) fun _ => ⟨_,rfl,⟨rfl,by dsimp only; omega⟩,by dsimp only; omega⟩
      simp only [needs kind,Std.bind_ok,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_,rfl,⟨rfl,by dsimp only; omega⟩,by dsimp only; omega⟩
    · refine .either (fun kind => ?_) fun _ => ⟨_,rfl,⟨rfl,by dsimp only; omega⟩,by dsimp only; omega⟩
      simp only [needs kind,Std.bind_ok,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨_,rfl,⟨rfl,by dsimp only; omega⟩,by dsimp only; omega⟩

#print axioms check_accepts
#print axioms needs_whole
end bald_dynamic
