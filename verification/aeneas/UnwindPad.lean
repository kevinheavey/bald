import LeFields
import MachoLinkRuntimePadding
import MachoUnwindWrite

/-! Bald pads what one object's frames leave before the next one's, so that
the reference reads the whole section and finds every object's frames. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open Relr.Elf (bytes number)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Commons Record Run Padded walk)
namespace UnwindPad

set_option linter.unusedSimpArgs false

theorem step_eq {A B : Type} (x : Result A) (f : A → Result B) : (x >>= f) = Std.bind x f := rfl

/-! What the functions compute -/

theorem slice_run (s : Slice Std.U8) (p n : Std.Usize) : ∃ o, bald_binary_read.slice s p n = ok o ∧
    match o with
    | none => ¬ p.val + n.val ≤ s.val.length
    | some r => p.val + n.val ≤ s.val.length ∧ r.val = (s.val.drop p.val).take n.val := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec p n
  cases h : Std.Usize.checked_add p n with
  | none =>
    rw [h] at add
    simp at add
    refine ⟨none,?_,by dsimp only; omega⟩
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  | some x =>
    rw [h] at add
    have e : x.val = p.val + n.val := by simpa using add.2.1
    by_cases fits : p.val + n.val ≤ s.val.length
    · have le : p.val ≤ x.val := by omega
      refine ⟨some (.from (s.val.slice p.val x.val) (by scalar_tac)),?_,fits,?_⟩
      · simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
          bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
          core.option.Try.branch,e,fits,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
      · simp [List.slice,e]
    · refine ⟨none,?_,fits⟩
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,core.option.FromResidual.from_residual,e,fits]

theorem read_run (s : Slice Std.U8) (p : Std.Usize) : ∃ o, bald_binary_read.read_u32_le s p = ok o ∧
    match o with
    | none => ¬ p.val + 4 ≤ s.val.length
    | some w => p.val + 4 ≤ s.val.length ∧ w.val = LeFields.word s.val p.val := by
  obtain ⟨o,run,is⟩ := slice_run s p 4#usize
  cases o with
  | none =>
    exact ⟨none,by simp [bald_binary_read.read_u32_le,run,core.option.Try.branch,core.option.FromResidual.from_residual],is⟩
  | some r =>
    obtain ⟨fits,is⟩ := is
    have fits : p.val + 4 ≤ s.val.length := fits
    have is : r.val = (s.val.drop p.val).take 4 := is
    obtain ⟨a,copy,same⟩ := Stub.four r (by rw [is]; simp; omega)
    refine ⟨some (core.num.U32.from_le_bytes a),?_,fits,by rw [Stub.word32,same,is]; rfl⟩
    simp [bald_binary_read.read_u32_le,run,core.option.Try.branch,copy,core.result.Result.ok,lift]

theorem zero_run (s : Slice Std.U8) : is_zero s = ok (decide (∀ b ∈ s.val, b.val = 0)) := by
  suffices ∀ n (it : core.slice.iter.Iter Std.U8), it.slice.val.length - it.i = n →
      is_zero_loop it = ok (decide (∀ b ∈ it.slice.val.drop it.i, b.val = 0)) from by
    exact (Straight.pass (x := (⟨s,0⟩ : core.slice.iter.Iter _)) rfl _).trans (this _ ⟨s,0⟩ rfl)
  intro n
  induction n with
  | zero =>
    intro it size
    have ended : ¬ it.i < it.slice.val.length := by omega
    have one : is_zero_loop.body it = ok (done true) := by
      simp [is_zero_loop.body,core.slice.iter.IteratorSliceIter.next,ended]
    unfold is_zero_loop
    rw [loop.eq_def,one]
    simp [List.drop_eq_nil_of_le (show it.slice.val.length ≤ it.i by omega)]
  | succ n ih =>
    intro it size
    have more : it.i < it.slice.val.length := by omega
    rw [List.drop_eq_getElem_cons more]
    have next : core.slice.iter.IteratorSliceIter.next it = ok (some it.slice.val[it.i],⟨it.slice,it.i+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      exact (dite_eq_left (by simpa using more)).trans rfl
    unfold is_zero_loop
    rw [loop.eq_def]
    by_cases z : it.slice.val[it.i].val = 0
    · have one : is_zero_loop.body it = ok (cont ⟨it.slice,it.i+1⟩) := by
        refine (Straight.pass next _).trans (ite_eq_right ?_)
        simp [show it.slice.val[it.i] = 0#u8 from UScalar.eq_of_val_eq z]
      have := ih ⟨it.slice,it.i+1⟩ (by simp only; omega)
      unfold is_zero_loop at this
      rw [one]
      simp only [List.forall_mem_cons,z,true_and]
      exact (Straight.pass rfl _).trans this
    · have one : is_zero_loop.body it = ok (done false) := by
        refine (Straight.pass next _).trans (ite_eq_left ?_)
        simpa using fun e : it.slice.val[it.i] = 0#u8 => z (congrArg UScalar.val e)
      rw [one]
      simp only [List.forall_mem_cons,z,false_and,decide_false]
      exact (Straight.pass rfl _).trans rfl

theorem min_size : PADDING_CIE_MIN.val = 13 := by simp [PADDING_CIE_MIN]

/-- The bytes of the CIE for a gap, after its length. -/
def body (i : Nat) : Nat := if i = 8 ∨ i = 10 then 1 else if i = 11 then 120 else if i = 12 then 16 else 0

/-- Replaced bytes. -/
theorem set_get (l r : List Std.U8) (z i : Nat) (fit : z + r.length ≤ l.length) :
    (l.setSlice! z r)[i]? = if z ≤ i ∧ i < z + r.length then r[i-z]? else l[i]? := by
  split
  next h => exact List.setSlice!_getElem?_middle _ _ _ _ (by omega)
  next h =>
    by_cases low : i < z
    · exact List.setSlice!_getElem?_prefix _ _ _ _ low
    · exact List.setSlice!_getElem?_suffix _ _ _ _ (by omega)

theorem length_run (g : Slice Std.U8) (small : g.val.length < 2^32) :
    ∃ o, core.option.Option.and_then padding_cie.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32
      (Usize.checked_sub (Slice.len g) 4#usize) () = ok o ∧
    match o with
    | none => g.val.length < 4
    | some n => 4 ≤ g.val.length ∧ n.val = g.val.length - 4 := by
  have spec := Std.Usize.checked_sub_bv_spec (Slice.len g) 4#usize
  have size : (Slice.len g).val = g.val.length := by simp
  cases h : Usize.checked_sub (Slice.len g) 4#usize with
  | none =>
    rw [h] at spec
    exact ⟨none,rfl,by have : (Slice.len g).val < 4 := spec; dsimp only; omega⟩
  | some n =>
    rw [h] at spec
    have le : 4 ≤ (Slice.len g).val := spec.1
    have is : (Slice.len g).val = n.val + 4 := by have := spec.2.1; have four : (4#usize).val = 4 := rfl; omega
    obtain ⟨r,run,good,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
    have top : Std.U32.max = 2^32 - 1 := by scalar_tac
    obtain ⟨m,rfl,ism⟩ := good (by omega)
    refine ⟨some m,?_,by omega,by omega⟩
    simp only [core.option.Option.and_then,
      padding_cie.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32,
      padding_cie.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,step_eq,run,bind_ok]
    rfl

theorem small_gap (g : Slice Std.U8) (h : g.val.length < 13) : padding_cie g = ok (false,g) := by
  obtain ⟨o,run,is⟩ := length_run g (by omega)
  have less : Slice.len g < PADDING_CIE_MIN := by
    change (Slice.len g).val < _; rw [min_size]; simpa using h
  unfold padding_cie
  dsimp only [lift]
  refine (Straight.pass rfl _).trans ((Straight.pass run _).trans ?_)
  cases o with
  | none => rfl
  | some n => exact ite_eq_left less

theorem large_gap (g : Slice Std.U8) (h : 13 ≤ g.val.length) (small : g.val.length < 2^32) :
    ∃ r, padding_cie g = ok (true,r) ∧ r.val.length = g.val.length ∧ LeFields.word r.val 0 = g.val.length - 4 ∧
      ∀ i, 4 ≤ i → (h : i < r.val.length) → r.val[i].val = body i := by
  obtain ⟨o,run,is⟩ := length_run g small
  cases o with
  | none => dsimp only at is; omega
  | some n =>
  obtain ⟨_,isn⟩ := is
  have less : ¬ Slice.len g < PADDING_CIE_MIN := by
    change ¬ (Slice.len g).val < _; rw [min_size]; simpa using h
  have max : ¬ n = core.num.U32.MAX := by
    intro e
    have := congrArg UScalar.val e
    have top : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]
    omega
  obtain ⟨z,fill,zlen,isz⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 g 0#u8 (by simp [core.clone.CloneU8]))
  have zlen : z.val.length = g.val.length := zlen
  obtain ⟨⟨a,back⟩,cut,_,alen,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨4#usize⟩ z (by change 4 ≤ z.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a (LeFields.bytes n) (by
    change a.val.length = (LeFields.bytes n).val.length
    rw [LeFields.bytes_length]; exact alen))
  subst same
  have isy : (back (LeFields.bytes n)).val = LeFields.set z.val 0 n := put _
  let y := back (LeFields.bytes n)
  have isy : y.val = LeFields.set z.val 0 n := isy
  have ylen : y.val.length = g.val.length := by rw [isy,LeFields.set_length]; exact zlen
  obtain ⟨⟨d,back'⟩,cut',_,dlen,put'⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨8#usize,PADDING_CIE_MIN⟩ y
      (by change 8 ≤ PADDING_CIE_MIN.val; rw [min_size]; decide)
      (by change PADDING_CIE_MIN.val ≤ y.val.length; rw [min_size]; omega))
  let five := Array.to_slice (Array.make 5#usize [1#u8,0#u8,1#u8,120#u8,16#u8])
  have five_val : five.val = [1#u8,0#u8,1#u8,120#u8,16#u8] := by simp [five,Array.to_slice,Array.make]
  obtain ⟨e,copy',same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 d five (by
    change d.val.length = five.val.length
    have : d.val.length = PADDING_CIE_MIN.val - 8 := dlen
    rw [five_val,this,min_size]; rfl))
  subst same
  have isr : (back' five).val = y.val.setSlice! 8 five.val := by rw [put',Slice.setSlice!_val]; rfl
  have get := fun i => set_get y.val five.val 8 i (by rw [five_val]; simp only [List.length_cons,List.length_nil]; omega)
  refine ⟨back' five,?_,by rw [isr]; simp [ylen],?_,?_⟩
  · unfold padding_cie
    dsimp only [lift]
    refine (Straight.pass rfl _).trans ((Straight.pass run _).trans ((ite_eq_right less).trans ((ite_eq_right max).trans ?_)))
    refine (Straight.pass fill _).trans ((Straight.pass cut _).trans ?_)
    refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass copy _).trans ?_))
    refine (Straight.pass cut' _).trans ((Straight.pass rfl _).trans ((Straight.pass copy' _).trans rfl))
  · have word : LeFields.word (back' five).val 0 = LeFields.word y.val 0 := by
      unfold LeFields.word
      congr 1
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_take,List.getElem?_drop]
      split
      next low => rw [isr,get,ite_eq_right (by omega)]
      next => rfl
    rw [word,isy,LeFields.word_self _ _ _ (by omega),isn]
  · intro i low fits
    have all : ∀ j, 4 ≤ j → j < g.val.length → y.val[j]? = some 0#u8 := by
      intro j l r
      rw [isy,LeFields.set_other _ _ _ _ (by omega) (by omega),isz]
      rw [List.getElem?_replicate]; exact ite_eq_left r
    have fits' : i < g.val.length := by simpa [isr,ylen] using fits
    have here : (back' five).val[i]? = some (back' five).val[i] := List.getElem?_eq_getElem fits
    have value : (back' five).val[i]? = _ := (congrArg (·[i]?) isr).trans (get i)
    rw [value,five_val] at here
    simp only [List.length_cons,List.length_nil] at here
    unfold body
    by_cases mid : 8 ≤ i ∧ i < 8 + (0+1+1+1+1+1)
    · rw [ite_eq_left mid] at here
      have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp at here <;> simp [← here]
    · rw [ite_eq_right mid,all i low fits'] at here
      have no : ¬ (i = 8 ∨ i = 10) ∧ ¬ i = 11 ∧ ¬ i = 12 := by omega
      simp only [no,ite_false]
      rw [← Option.some.inj here]; rfl

/-! The file that holds the section -/

/-- The file has the bytes of `l` from the `i`th to the `j`th, with the
first of them all at `o`. -/
def Shows (b : ByteArray) (o : Nat) (l : List Std.U8) (i j : Nat) : Prop :=
  o + l.length ≤ b.size ∧ ∀ k, i ≤ k → k < j → ∀ h : k < l.length, bytes b (o+k) = l[k].val

theorem Shows.word {b : ByteArray} (s : Shows b o l i j) (low : i ≤ k) (high : k+4 ≤ j) (fits : k+4 ≤ l.length) :
    number b (o+k) 4 = LeFields.word l k := by
  have at_ := fun n (h : n < 4) => s.2 (k+n) (by omega) (by omega) (by omega)
  have a := at_ 0 (by omega); have b' := at_ 1 (by omega); have c := at_ 2 (by omega); have d := at_ 3 (by omega)
  have zero : ∀ p, number b p 0 = 0 := fun p => by simp [number,Relr.Store.read,Relr.value]
  simp only [MachoLink.Tables.number_succ,zero]
  rw [show o+k+1 = o+(k+1) by omega,show o+(k+1)+1 = o+(k+2) by omega,show o+(k+2)+1 = o+(k+3) by omega,
    show o+k = o+(k+0) by omega,a,b',c,d]
  unfold LeFields.word
  rw [List.drop_eq_getElem_cons (by omega : k < l.length),List.drop_eq_getElem_cons (by omega : k+1 < l.length),
    List.drop_eq_getElem_cons (by omega : k+1+1 < l.length),List.drop_eq_getElem_cons (by omega : k+1+1+1 < l.length)]
  simp only [List.take_succ_cons,List.take_zero,Stub.unsigned]
  rfl

theorem usize_top : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  have : Std.Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Std.Usize.max,UScalarTy.numBits,Std.Usize.numBits]
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

theorem saturates (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min Std.Usize.max (x.val + y.val) := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add UScalar.val
  rw [BitVec.toNat_ofNat,show UScalar.max .Usize = Std.Usize.max by scalar_tac]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) usize_top)

/-- The next position after a record of `n` bytes. -/
def after (at_ : Std.Usize) (n : Std.U32) : Std.Usize :=
  core.num.Usize.saturating_add (core.num.Usize.saturating_add at_ 4#usize) (UScalar.cast .Usize n)

theorem after_value (at_ : Std.Usize) (n : Std.U32) : (after at_ n).val = min Std.Usize.max (at_.val + 4 + n.val) := by
  have cast : (UScalar.cast .Usize n).val = n.val := by scalar_tac
  rw [after,saturates,saturates,cast]
  have : (4#usize).val = 4 := rfl
  omega

theorem step_run {s : Slice Std.U8} {at_ e : Std.Usize} {n : Std.U32} (last : Option (Std.Usize × Std.U32))
    (read : bald_binary_read.read_u32_le s at_ = ok (some n)) : records_end_loop.body s e at_ last =
      if n = 0#u32 then ok (done (at_,last)) else if n = core.num.U32.MAX then ok (done (at_,last))
      else if after at_ n > e then ok (done (at_,last)) else ok (cont (after at_ n,some (at_,n))) :=
  (Straight.pass read _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _)))

theorem most : core.num.U32.MAX.val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]

theorem big : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac

theorem stops {s : Slice Std.U8} {at_ e : Std.Usize} (last : Option (Std.Usize × Std.U32))
    (small : s.val.length < 0xfffffff0) (le : e.val ≤ s.val.length)
    (h : at_.val = e.val ∨ at_.val + 4 ≤ e.val ∧ LeFields.word s.val at_.val = 0) :
    records_end_loop at_ s e last = ok (at_,last) := by
  have := big
  obtain ⟨o,read,is⟩ := read_run s at_
  have body : records_end_loop.body s e at_ last = ok (done (at_,last)) := by
    cases o with
    | none => exact (Straight.pass read _).trans rfl
    | some n =>
      rw [step_run last read]
      obtain ⟨_,isn⟩ := is
      split
      · rfl
      next some =>
        split
        · rfl
        · refine ite_eq_left ?_
          have : n.val ≠ 0 := fun h => some (UScalar.eq_of_val_eq h)
          change e.val < (after at_ n).val
          rw [after_value]
          rcases h with h | h <;> omega
  unfold records_end_loop
  rw [loop.eq_def]
  dsimp only
  rw [body]
  exact Straight.pass rfl _

/-- The last record of what was read, which can grow. -/
def Ends (s : List Std.U8) (rs : List Record) (z : Nat) : Option (Std.Usize × Std.U32) → Prop
  | none => rs = []
  | some (y,n) => ∃ h : rs ≠ [], (rs.getLast h).offset = y.val ∧ y.val+4+n.val = z ∧ n.val = LeFields.word s y.val

/-- The loop follows the reference's records. -/
theorem follows {b : ByteArray} {t : Table} {s : Slice Std.U8} {e : Std.Usize} {i : Nat}
    (small : s.val.length < 0xfffffff0) (le : e.val ≤ s.val.length) (shows : Shows b t.offset s.val i e.val)
    {p q : Nat} {C D : Commons} {rs : List Record} (r : Run b t p C rs q D) :
    ∀ (at_ : Std.Usize) last (z : Nat), t.offset + at_.val = p → t.offset + z = q → i ≤ at_.val → z ≤ e.val →
      ∃ (at' : Std.Usize) (last' : Option (Std.Usize × Std.U32)), at'.val = z ∧
        records_end_loop at_ s e last = records_end_loop at' s e last' ∧
        (rs = [] ∧ last' = last ∨ rs ≠ [] ∧ Ends s.val rs z last') := by
  induction r with
  | none =>
    intro at_ last z hp hq _ _
    exact ⟨at_,last,by omega,rfl,.inl ⟨rfl,rfl⟩⟩
  | @some p C f D rs q E sound room one rest ih =>
    intro at_ last z hp hq low high
    have len := rest.le
    subst hp
    have word := shows.word low (by omega) (by omega)
    obtain ⟨o,read,iso⟩ := read_run s at_
    cases o with
    | none => dsimp only at iso; omega
    | some n =>
    obtain ⟨_,isn⟩ := iso
    have := big
    have go := after_value at_ n
    have top := most
    have body : records_end_loop.body s e at_ last = ok (cont (after at_ n,some (at_,n))) := by
      rw [step_run last read]
      have a : ¬ n = 0#u32 := fun h => by have := congrArg UScalar.val h; have zero : (0#u32).val = 0 := rfl; omega
      have b : ¬ n = core.num.U32.MAX := fun h => by have := congrArg UScalar.val h; omega
      have c : ¬ after at_ n > e := by change ¬ e.val < (after at_ n).val; omega
      simp only [a,b,c,ite_false]
    obtain ⟨at',last',is,run,tail⟩ := ih (after at_ n) (some (at_,n)) z (by omega) hq (by omega) high
    refine ⟨at',last',is,?_,.inr ⟨by simp,?_⟩⟩
    · rw [← run]
      conv => lhs; unfold records_end_loop
      rw [loop.eq_def]
      dsimp only
      rw [body]
      exact Straight.pass rfl _
    · rcases tail with ⟨rfl,rfl⟩ | ⟨some,tail⟩
      · cases rest
        exact ⟨by simp,by simp,by omega,isn⟩
      · cases last' with
        | none => exact absurd tail some
        | some l =>
          obtain ⟨_,a,b,c⟩ := tail
          exact ⟨by simp,by rw [List.getLast_cons some]; exact a,b,c⟩

theorem no_gap {s : Slice Std.U8} {st e a : Std.Usize} {old last : Option (Std.Usize × Std.U32)}
    (run : records_end s st e old = ok (a,last)) (none : e.val ≤ a.val) : pad_gap s st e old = ok (last,s) := by
  unfold pad_gap
  exact (Straight.pass run _).trans (ite_eq_left none)

theorem to_gap {s : Slice Std.U8} {e a : Std.Usize} (some : a.val < e.val) (le : e.val ≤ s.val.length) :
    ∃ (g : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,e⟩ = ok (g,back) ∧
      g.val.length = e.val - a.val ∧ (∀ r, (back r).val = s.val.setSlice! a.val r.val) ∧
      g.val = (s.val.drop a.val).take (e.val - a.val) := by
  obtain ⟨⟨g,back⟩,cut,is,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,e⟩ s (by change a.val ≤ e.val; omega) le)
  exact ⟨g,back,cut,len,fun r => by rw [put,Slice.setSlice!_val],by simpa [List.slice] using is⟩

theorem check_zero {s : Slice Std.U8} {e a : Std.Usize} (some : a.val < e.val) (le : e.val ≤ s.val.length)
    (zero : ∀ i, a.val ≤ i → i < e.val → ∀ h : i < s.val.length, s.val[i].val = 0) : ∃ g,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,e⟩ = ok g ∧ is_zero g = ok true := by
  obtain ⟨g,cut,is⟩ := Stub.middle s a e (by omega) le
  refine ⟨g,cut,(zero_run g).trans ?_⟩
  congr 1
  refine decide_eq_true fun b mem => ?_
  rw [is] at mem
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  simp only [List.length_take,List.length_drop] at h
  simp only [List.getElem_take,List.getElem_drop]
  exact zero _ (by omega) (by omega) _

theorem gap_size {e a : Std.Usize} (some : a.val < e.val) (small : e.val < 2^32) : ∃ (k : Std.Usize) (n : Std.U32),
    e - a = ok k ∧ Std.Usize.wrapping_sub e a = k ∧
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from k = ok (.Ok n) ∧ n.val = e.val - a.val := by
  obtain ⟨k,sub,wsub,isk⟩ := Straight.minusSize e a (by omega)
  have top : Std.U32.max = 2^32 - 1 := by scalar_tac
  obtain ⟨r,narrow,good,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec k)
  obtain ⟨n,rfl,isn⟩ := good (by omega)
  exact ⟨k,n,sub,wsub,narrow,isn.trans isk⟩

theorem fills {s : Slice Std.U8} {st e a : Std.Usize} {old last : Option (Std.Usize × Std.U32)}
    (run : records_end s st e old = ok (a,last)) (large : a.val + 13 ≤ e.val) (le : e.val ≤ s.val.length)
    (small : s.val.length < 0xfffffff0)
    (zero : ∀ i, a.val ≤ i → i < e.val → ∀ h : i < s.val.length, s.val[i].val = 0) :
    ∃ r m, pad_gap s st e old = ok (some (a,m),r) ∧ m.val = e.val - a.val - 4 ∧
      r.val.length = s.val.length ∧ LeFields.word r.val a.val = e.val - a.val - 4 ∧
      (∀ i, a.val + 4 ≤ i → i < e.val → ∀ h : i < r.val.length, r.val[i].val = body (i - a.val)) ∧
      ∀ i, ¬ (a.val ≤ i ∧ i < e.val) → r.val[i]? = s.val[i]? := by
  obtain ⟨g,back,cut,len,put,_⟩ := to_gap (s := s) (a := a) (e := e) (by omega) le
  obtain ⟨g',cut',all⟩ := check_zero (by omega) le zero
  obtain ⟨r,pad,rlen,word,rest⟩ := large_gap g (by omega) (by omega)
  have get := fun i => set_get s.val r.val a.val i (by omega)
  have size : (back r).val.length = s.val.length := by rw [put]; simp
  obtain ⟨k,k',sub,wsub,narrow,isk'⟩ := gap_size (a := a) (e := e) (by omega) (by omega)
  obtain ⟨m,less,wless,ism⟩ := Straight.minus32 k' 4#u32 (by change 4 ≤ k'.val; omega)
  have ism : m.val = e.val - a.val - 4 := by rw [ism,isk']; rfl
  refine ⟨back r,m,?_,ism,size,?_,?_,?_⟩
  · unfold pad_gap
    refine (Straight.pass run _).trans ((ite_eq_right (by change ¬ e.val ≤ a.val; omega)).trans ?_)
    refine (Straight.pass cut' _).trans ((Straight.pass all _).trans ((ite_eq_left rfl).trans ?_))
    simp only [step_eq,lift,sub,wsub,bind_ok,narrow,core.result.Result.ok,core.option.Try.branch]
    refine (Straight.pass cut _).trans ((Straight.pass pad _).trans ((ite_eq_left rfl).trans ?_))
    simp only [step_eq,lift,less,wless,bind_ok]
  · have : LeFields.word (back r).val a.val = LeFields.word r.val 0 := by
      unfold LeFields.word
      congr 1
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_take,List.getElem?_drop]
      split
      · rw [put,get,ite_eq_left (by omega)]; congr 1; omega
      · rfl
    rw [this,word,len]
  · intro i low high h
    have here : (back r).val[i]? = _ := (congrArg (·[i]?) (put r)).trans ((get i).trans (ite_eq_left (by omega)))
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega : i - a.val < r.val.length)] at here
    rw [Option.some.inj here]
    exact rest _ (by omega) _
  · intro i out
    rw [put,get,ite_eq_right (by omega)]

theorem back_same (l : List Std.U8) (a e : Nat) (le : a ≤ e) (fit : e ≤ l.length) :
    l.setSlice! a ((l.drop a).take (e - a)) = l := by
  have len : ((l.drop a).take (e - a)).length = e - a := by simp; omega
  apply List.ext_getElem?
  intro i
  rw [set_get _ _ _ _ (by omega)]
  split
  next h => rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]; congr 1; omega
  next => rfl

theorem grows {s : Slice Std.U8} {st e a y : Std.Usize} {n : Std.U32} {old : Option (Std.Usize × Std.U32)}
    (run : records_end s st e old = ok (a,some (y,n))) (more : a.val < e.val) (few : e.val < a.val + 13)
    (le : e.val ≤ s.val.length) (small : s.val.length < 0xfffffff0) (room : y.val + 4 ≤ s.val.length) (fits : n.val + (e.val - a.val) < 2^32 - 1)
    (zero : ∀ i, a.val ≤ i → i < e.val → ∀ h : i < s.val.length, s.val[i].val = 0) :
    ∃ r m, pad_gap s st e old = ok (some (y,m),r) ∧ m.val = n.val + (e.val - a.val) ∧ r.val = LeFields.set s.val y.val m := by
  obtain ⟨g,back,cut,len,put,isg⟩ := to_gap more le
  obtain ⟨g',cut',all⟩ := check_zero more le zero
  have pad := small_gap g (by omega)
  have same : back g = s := by
    apply Slice.eq_iff _ _ |>.mpr
    rw [put,isg]
    exact back_same _ _ _ (by omega) le
  obtain ⟨k,k',sub,wsub,narrow,isk'⟩ := gap_size (a := a) (e := e) (by omega) (by omega)
  have top : Std.U32.max = 2^32 - 1 := by scalar_tac
  have add := Std.U32.checked_add_bv_spec n k'
  cases sum : Std.U32.checked_add n k' with
  | none => rw [sum] at add; have add : Std.U32.max < n.val + k'.val := add; omega
  | some m =>
  rw [sum] at add
  have ism : m.val = n.val + k'.val := add.2.1
  have not_max : (m != core.num.U32.MAX) = true := by
    simp only [bne_iff_ne,ne_eq]
    intro h; have := congrArg UScalar.val h; have := most; omega
  obtain ⟨n4,a4,back4,r,plus,wplus,cut4,copy,isr,value⟩ := LeFields.put s y m room
  refine ⟨r,m,?_,by omega,value⟩
  unfold pad_gap
  refine (Straight.pass run _).trans ((ite_eq_right (by change ¬ e.val ≤ a.val; omega)).trans ?_)
  refine (Straight.pass cut' _).trans ((Straight.pass all _).trans ((ite_eq_left rfl).trans ?_))
  simp only [step_eq,lift,sub,wsub,bind_ok,narrow,core.result.Result.ok,core.option.Try.branch]
  refine (Straight.pass cut _).trans ((Straight.pass pad _).trans ((ite_eq_right (by decide)).trans ?_))
  simp only [step_eq,lift,bind_ok,sum,core.option.Option.filter,
    pad_gap.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once,not_max,ite_true,same,uncurry,plus,wplus]
  refine (Straight.pass cut4 _).trans ?_
  refine (Straight.pass copy _).trans (congrArg (fun r => ok (some (y,m),r)) isr)

/-! What the reference reads -/

theorem Shows.carry {b c : ByteArray} {o i j k : Nat} {l m : List Std.U8} (s : Shows b o l i j) (r : Shows c o m i j)
    (low : i ≤ k) (high : k < j) (fit : k < l.length) (same : m[k]? = l[k]?) : bytes c (o+k) = bytes b (o+k) := by
  have fit' : k < m.length := by
    have := List.getElem?_eq_getElem fit
    rw [this] at same
    exact (List.getElem?_eq_some_iff.mp same).1
  rw [s.2 k low high fit,r.2 k low high fit']
  rw [List.getElem?_eq_getElem fit,List.getElem?_eq_getElem fit'] at same
  rw [Option.some.inj same]

theorem number_zero {b : ByteArray} : ∀ n p, (∀ i, p ≤ i → i < p+n → bytes b i = 0) → number b p n = 0
  | 0, p, _ => by simp [number,Relr.Store.read,Relr.value]
  | n+1, p, h => by
    rw [MachoLink.Tables.number_succ,h p (Nat.le_refl _) (by omega),number_zero n (p+1) fun i l r => h i (by omega) (by omega)]

/-- Some file has these bytes. -/
theorem shown (s : List Std.U8) (o j : Nat) : ∃ c, Shows c o s 0 j := by
  have size : (List.replicate o (0 : UInt8) ++ s.map fun x => UInt8.ofNat x.val).length = o + s.length := by simp
  refine ⟨MachoLink.Tables.file (List.replicate o 0 ++ s.map fun x => UInt8.ofNat x.val),
    by rw [MachoLink.Tables.file_size,size],fun k _ _ h => ?_⟩
  rw [MachoLink.Tables.file_byte (by omega),List.getElem_append_right (by simp)]
  have := s[k].hBounds
  have : s[k].val < 256 := this
  simp [Nat.mod_eq_of_lt this]

/-- The last record that the loop knows ends at `z`. -/
def Tail (s : List Std.U8) (z : Nat) : Option (Std.Usize × Std.U32) → Prop
  | none => True
  | some (y,n) => y.val+4+n.val = z ∧ n.val = LeFields.word s y.val

/-- It is the last one that the reference reads. -/
def Last (ss : List Record) : Option (Std.Usize × Std.U32) → Prop
  | none => ss = []
  | some (y,_) => ∃ h : ss ≠ [], (ss.getLast h).offset = y.val

/-- The reference reads the section up to `z`, with the records `rs`. -/
def Reads (t : Table) (s : List Std.U8) (z : Nat) (rs : List Record) (last : Option (Std.Usize × Std.U32)) : Prop :=
  ∀ c, Shows c t.offset s 0 z → ∃ ss D, Run c t t.offset [] ss (t.offset+z) D ∧ Padded rs ss ∧ Last ss last

/-- One object's part, after all those before it. The reference reads its
records before, and after that they reach to the next part. -/
theorem joins {b : ByteArray} {t : Table} {s : Slice Std.U8} {st e : Std.Usize} {rs before : List Record}
    {old : Option (Std.Usize × Std.U32)}
    (small : s.val.length < 0xfffffff0) (le : st.val ≤ e.val) (fit : e.val ≤ s.val.length)
    (shows : Shows b t.offset s.val st.val e.val)
    (ok : walk b t (t.offset+e.val) (t.offset+st.val) [] #[] = .ok rs.toArray)
    (known : Tail s.val st.val old) (reads : Reads t s.val st.val before old)
    (cover : old = none → rs ≠ [] ∨ st.val+13 ≤ e.val ∨ st.val = e.val) :
    ∃ r new, pad_gap s st e old = .ok (new,r) ∧ r.val.length = s.val.length ∧
      (∀ i, e.val ≤ i → r.val[i]? = s.val[i]?) ∧ Tail r.val e.val new ∧ Reads t r.val e.val (before ++ rs) new ∧
      (new = none → old = none ∧ rs = [] ∧ st.val = e.val) := by
  have room := shows.1
  obtain ⟨rs',q,D,run,same_rs,inside,stop⟩ := MachoLink.Runtime.Frames.walk_run (by omega) (by omega) ok
  have same_rs : rs = rs' := by simpa using congrArg Array.toList same_rs
  subst same_rs
  have low := run.le
  obtain ⟨z,rfl⟩ : ∃ z, q = t.offset+z := ⟨q-t.offset,by omega⟩
  obtain ⟨a,last,isa,go,kind⟩ := follows small fit shows run st old z rfl rfl (Nat.le_refl _) (by omega)
  have known' : Tail s.val z last := by
    rcases kind with ⟨rfl,rfl⟩ | ⟨some,ends⟩
    · have := run.empty
      rwa [show z = st.val by omega]
    · cases last with
      | none => trivial
      | some l => obtain ⟨_,_,x,y⟩ := ends; exact ⟨x,y⟩
  have fresh : last = none → old = none ∧ rs = [] := by
    rintro rfl
    rcases kind with ⟨rfl,h⟩ | ⟨some,ends⟩
    · exact ⟨h.symm,rfl⟩
    · exact absurd ends some
  have reads' : Reads t s.val z (before ++ rs) last := fun c again => by
    obtain ⟨ss,E,first,pad,ends⟩ := reads c ⟨again.1,fun i l r => again.2 i l (by omega)⟩
    have next := (run.same (c := c) (by have := again.1; omega) fun i l r => by
      obtain ⟨k,rfl⟩ : ∃ k, i = t.offset+k := ⟨i-t.offset,by omega⟩
      rw [shows.2 k (by omega) (by omega) (by omega),again.2 k (by omega) (by omega) (by omega)]).extend E
    refine ⟨ss ++ rs,_,first.append next,pad.append (Padded.refl rs),?_⟩
    rcases kind with ⟨rfl,rfl⟩ | ⟨some,tail⟩
    · simpa using ends
    · cases last with
      | none => exact absurd tail some
      | some l =>
        obtain ⟨h,x,_⟩ := tail
        exact ⟨by simp [h],by rw [List.getLast_append_of_ne_nil _ h]; exact x⟩
  by_cases done : z = e.val
  · have found : records_end s st e old = .ok (a,last) := go.trans (stops last small fit (.inl (by omega)))
    subst done
    refine ⟨s,last,no_gap found (by omega),rfl,fun _ _ => rfl,known',reads',fun h => ?_⟩
    obtain ⟨x,y⟩ := fresh h
    subst y
    exact ⟨x,rfl,by have := run.empty; omega⟩
  · obtain ⟨four,zeros⟩ : t.offset+z+4 ≤ t.offset+e.val ∧ ∀ i, t.offset+z ≤ i → i < t.offset+e.val → bytes b i = 0 := by
      rcases stop with h | h
      · omega
      · exact h
    have word : LeFields.word s.val z = 0 := by
      rw [← shows.word (by omega) (by omega) (by omega)]
      exact number_zero 4 _ fun i l r => zeros i l (by omega)
    have found : records_end s st e old = .ok (a,last) :=
      go.trans (stops last small fit (.inr ⟨by omega,by rw [isa]; exact word⟩))
    have zero : ∀ i, a.val ≤ i → i < e.val → ∀ h : i < s.val.length, s.val[i].val = 0 := fun i l r h => by
      rw [← shows.2 i (by omega) r h]; exact zeros _ (by omega) (by omega)
    by_cases large : a.val+13 ≤ e.val
    · obtain ⟨r,m,go,ism,len,length,rest,same⟩ := fills found large fit small zero
      refine ⟨r,some (a,m),go,len,fun i out => same i (by omega),⟨by omega,by omega⟩,fun c again => ?_,nofun⟩
      obtain ⟨ss,E,old',pad,_⟩ := reads' c ⟨by have := again.1; omega,fun i l r' h => by
        rw [again.2 i l (by omega) (by omega)]
        have := same i (by omega)
        rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega)] at this
        rw [Option.some.inj this]⟩
      have new : ∀ i, 4 ≤ i → i < e.val-z → bytes c (t.offset+z+i) = body i := fun i l r => by
        rw [Nat.add_assoc,again.2 (z+i) (by omega) (by omega) (by omega),rest (z+i) (by omega) (by omega)]
        congr 1; omega
      obtain ⟨m',gap⟩ := MachoLink.Runtime.Frames.gap_run (c := c) (t := t) (C := E) (g := e.val-z) (z := t.offset+z)
        (by omega) (by omega) (by have := again.1; omega)
        (by rw [again.word (by omega) (by omega) (by omega),← isa]; omega)
        (number_zero 4 _ fun i l r => by
          obtain ⟨k,rfl⟩ : ∃ k, i = t.offset+z+k := ⟨i-(t.offset+z),by omega⟩
          rw [new k (by omega) (by omega)]
          unfold body
          have no : ¬ (k = 8 ∨ k = 10) ∧ ¬ k = 11 ∧ ¬ k = 12 := by omega
          simp only [no,ite_false])
        (new 8 (by omega) (by omega)) (new 9 (by omega) (by omega)) (new 10 (by omega) (by omega))
        (new 11 (by omega) (by omega))
      rw [show t.offset+z+(e.val-z) = t.offset+e.val by omega] at gap
      refine ⟨_,_,old'.append gap,?_,by simp,by simp; omega⟩
      have := pad.append (Padded.extra (o := t.offset+z-t.offset) .nil)
      simpa using this
    · cases last with
      | none =>
        obtain ⟨x,rfl⟩ := fresh rfl
        have := run.empty
        have := cover x
        simp only [ne_eq,not_true_eq_false,false_or] at this; omega
      | some l =>
      obtain ⟨y,n⟩ := l
      obtain ⟨length,value⟩ := known'
      have reach : n.val < 2^32 := n.hBounds
      obtain ⟨r,m,go,ism,isr⟩ := grows found (by omega) (by omega) fit small (by omega) (by omega) zero
      have len : r.val.length = s.val.length := by rw [isr,LeFields.set_length]
      have other : ∀ i, ¬ (y.val ≤ i ∧ i < y.val+4) → r.val[i]? = s.val[i]? := fun i out => by
        rw [isr]; exact LeFields.set_other _ _ _ _ (by omega) (by omega)
      have wordr : LeFields.word r.val y.val = m.val := by rw [isr]; exact LeFields.word_self _ _ _ (by omega)
      refine ⟨r,some (y,m),go,len,fun i out => other i (by omega),⟨by omega,wordr.symm⟩,fun c again => ?_,nofun⟩
      obtain ⟨d,shows'⟩ := shown s.val t.offset e.val
      obtain ⟨ss,E,run',pad,some,offset⟩ := reads' d ⟨shows'.1,fun i l r => shows'.2 i l (by omega)⟩
      obtain ⟨ss',E',grown,pad',some',offset'⟩ := run'.grow (c := c) (k := e.val-z) some (by have := again.1; omega)
        (fun x hx hp h => by
          have : x = t.offset+y.val := by
            have : (ss.getLast some).offset = x-t.offset := by rw [h]
            omega
          subst this
          refine ⟨?_,?_,fun i l r out => ?_⟩
          · rw [again.word (by omega) (by omega) (by omega),shows'.word (by omega) (by omega) (by omega),wordr]
            omega
          · rw [shows'.word (by omega) (by omega) (by omega)]; omega
          · obtain ⟨k,rfl⟩ : ∃ k, i = t.offset+k := ⟨i-t.offset,by omega⟩
            exact shows'.carry again (by omega) (by omega) (by omega) (other k (by omega)))
        (fun i l r => by
          obtain ⟨k,rfl⟩ : ∃ k, i = t.offset+k := ⟨i-t.offset,by omega⟩
          rw [shows'.carry again (by omega) (by omega) (by omega) (other k (by omega)),
            shows'.2 k (by omega) (by omega) (by omega)]
          exact zero _ (by omega) (by omega) _)
      rw [show t.offset+z+(e.val-z) = t.offset+e.val by omega] at grown
      exact ⟨ss',E',grown,pad.trans pad',some',offset'.trans offset⟩

/-- The reference reads each object's part, which goes from one start to the
next, or to the end of the section. -/
def Parts (b : ByteArray) (t : Table) : List Std.Usize → List (List Record) → Prop
  | [s], [rs] => s.val ≤ t.size ∧ walk b t (t.offset+t.size) (t.offset+s.val) [] #[] = .ok rs.toArray
  | s :: e :: rest, rs :: more => s.val ≤ e.val ∧ e.val ≤ t.size ∧
    walk b t (t.offset+e.val) (t.offset+s.val) [] #[] = .ok rs.toArray ∧ Parts b t (e :: rest) more
  | _, _ => False

/-- The first part that takes any space has a record or room for a CIE, if
another part comes after it. -/
def Opens : List Std.Usize → List (List Record) → Prop
  | s :: e :: rest, rs :: more => rs ≠ [] ∨ s.val+13 ≤ e.val ∨ s.val = e.val ∧ Opens (e :: rest) more
  | _, _ => True

theorem min_run (a : Std.Usize) (s : Slice Std.U8) (le : a.val ≤ s.val.length) :
    core.cmp.impls.OrdUsize.min a (Slice.len s) = a := by
  apply UScalar.eq_of_val_eq
  have : (Slice.len s).val = s.val.length := by simp
  simp only [core.cmp.impls.OrdUsize.min]
  split
  next less => have less : (Slice.len s).val < a.val := less; omega
  next => rfl

theorem onward {b : ByteArray} {t : Table} {s : Slice Std.U8} {starts : Slice Std.Usize}
    (size : t.size = s.val.length) (small : t.size < 0xfffffff0) (shows : Shows b t.offset s.val 0 t.size) :
    ∀ (l : List Std.Usize) (parts : List (List Record)) (first : Std.Usize) (rest : List Std.Usize) (k : Nat)
      (next : Std.Usize) (now : Slice Std.U8) (before : List Record) (old : Option (Std.Usize × Std.U32)), l = first :: rest → starts.val.drop k = l →
      next.val = k+1 → Parts b t l parts → now.val.length = s.val.length →
      (∀ i, first.val ≤ i → now.val[i]? = s.val[i]?) →
      Tail now.val first.val old → Reads t now.val first.val before old → (old = none → Opens l parts) →
      ∃ r, pad_contribution_gaps_loop now starts old next = .ok r ∧ r.val.length = s.val.length ∧
        ∀ c, Shows c t.offset r.val 0 t.size → ∃ all, MachoLink.Runtime.Frames.read c t = .ok all ∧
          Padded (before ++ parts.flatten) all := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons st tail ih =>
    intro parts first rest k next now before old shape here isn read len same known sofar opens
    cases shape
    have count := congrArg List.length here
    simp only [List.length_drop,List.length_cons] at count
    have slen : (Slice.len starts).val = starts.val.length := by simp
    match tail, parts, read with
    | [], [rs], ⟨inside,ok⟩ =>
      have stop : pad_contribution_gaps_loop.body starts now old next = .ok (done now) :=
        ite_eq_right (by change ¬ next.val < (Slice.len starts).val; simp only [List.length_nil] at count; omega)
      refine ⟨now,?_,len,fun c again => ?_⟩
      · unfold pad_contribution_gaps_loop
        rw [loop.eq_def]
        dsimp only
        rw [stop]
        exact Straight.pass rfl _
      · obtain ⟨ss,D,first,pad,_⟩ := sofar c ⟨again.1,fun i l r => again.2 i l (by omega)⟩
        have room := shows.1
        obtain ⟨rs',q,E,run,e,le,ends⟩ := MachoLink.Runtime.Frames.walk_run (by omega) (by omega) ok
        have e : rs = rs' := by simpa using congrArg Array.toList e
        subst e
        have low := run.le
        have carry : ∀ i, t.offset+st.val ≤ i → i < t.offset+t.size → bytes c i = bytes b i := fun i l r => by
          obtain ⟨j,rfl⟩ : ∃ j, i = t.offset+j := ⟨i-t.offset,by omega⟩
          exact shows.carry again (by omega) (by omega) (by omega) (same j (by omega))
        have new := (run.same (c := c) (by have := again.1; omega) fun i l r => carry i l (by omega)).extend D
        refine ⟨ss ++ rs,?_,by simpa using pad.append (Padded.refl rs)⟩
        unfold MachoLink.Runtime.Frames.read
        rw [(first.append new).walk le,MachoLink.Runtime.Frames.walk_end (by
          rcases ends with h | ⟨h,z⟩
          · exact .inl h
          · exact .inr ⟨h,fun i l r => by rw [carry i (by omega) r]; exact z i l r⟩)]
        simp
    | e :: rest, rs :: more, ⟨le,inside,ok,onto⟩ =>
      simp only [List.length_cons] at count
      have at0 : starts.val[k]? = some st := by
        have := congrArg (·[0]?) here; simpa using this
      have at1 : starts.val[k+1]? = some e := by
        have := congrArg (·[1]?) here; simpa using this
      obtain ⟨fit0,is0⟩ := List.getElem?_eq_some_iff.mp at0
      obtain ⟨fit1,is1⟩ := List.getElem?_eq_some_iff.mp at1
      obtain ⟨e',get1,ise⟩ := Straight.result (Slice.index_usize_spec starts next (by change next.val < starts.val.length; omega))
      have ise : e' = e := by rw [ise,← is1]; congr 1
      subst ise
      obtain ⟨prev,sub,wsub,isp⟩ := Straight.minusSize next 1#usize (by change 1 ≤ next.val; omega)
      have isp : prev.val = next.val - 1 := isp
      obtain ⟨f',get0,isf⟩ := Straight.result (Slice.index_usize_spec starts prev (by change prev.val < starts.val.length; omega))
      have isf : f' = st := by rw [isf,← is0]; congr 1; omega
      subst isf
      have most : starts.val.length ≤ Std.Usize.max := starts.property
      obtain ⟨after,add,wadd,isa⟩ := Straight.plusSize next 1#usize (by change next.val + 1 ≤ _; omega)
      have isa : after.val = next.val + 1 := isa
      obtain ⟨r,new,pad,rlen,rest_same,known',joined,fresh⟩ := joins (b := b) (t := t) (s := now) (by omega) le (by omega)
        ⟨by rw [len]; exact shows.1,fun i l r h => by
          rw [shows.2 i (by omega) (by omega) (by omega)]
          have := same i l
          rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega : i < s.val.length)] at this
          rw [Option.some.inj this]⟩ ok known sofar
        (fun h => by rcases opens h with h | h | h; exacts [.inl h,.inr (.inl h),.inr (.inr h.1)])
      have go : pad_contribution_gaps_loop.body starts now old next = .ok (cont (r,new,after)) := by
        unfold pad_contribution_gaps_loop.body
        refine (ite_eq_left (by change next.val < (Slice.len starts).val; omega)).trans ?_
        refine (Straight.pass get1 _).trans ?_
        simp only [step_eq,lift,bind_ok,min_run _ now (by omega : e'.val ≤ now.val.length),sub,wsub,get0,pad,add,wadd,uncurry]
      obtain ⟨last,run,length,final⟩ := ih more e' rest (k+1) after r (before ++ rs) new rfl (by
          rw [← List.drop_drop,here]; rfl) (by omega) onto (by omega)
        (fun i l => (rest_same i l).trans (same i (by omega))) known' joined (fun h => by
          obtain ⟨x,y,z⟩ := fresh h
          rcases opens x with h | h | h
          · exact absurd y h
          · omega
          · exact h.2)
      refine ⟨last,?_,length,fun c again => by simpa using final c again⟩
      rw [← run]
      conv => lhs; unfold pad_contribution_gaps_loop
      rw [loop.eq_def]
      dsimp only
      rw [go]
      exact Straight.pass rfl _

/-- If the reference reads each object's part, then after the padding it
reads the whole section. It finds the same records, where a program may end
in more instructions that do nothing, and perhaps CIEs without functions. -/
theorem padded {b : ByteArray} {t : Table} {s : Slice Std.U8} {starts : Slice Std.Usize} {parts : List (List Record)}
    (size : t.size = s.val.length) (small : t.size < 0xfffffff0) (shows : Shows b t.offset s.val 0 t.size)
    (first : starts.val.head? = some 0#usize) (read : Parts b t starts.val parts)
    (opens : Opens starts.val parts) :
    ∃ r, pad_contribution_gaps s starts = .ok r ∧ r.val.length = s.val.length ∧
      ∀ c, Shows c t.offset r.val 0 t.size → ∃ all, MachoLink.Runtime.Frames.read c t = .ok all ∧
        Padded parts.flatten all ∧
        ∀ pc, ∃ n, MachoLink.Runtime.Frames.scan all pc =
          (MachoLink.Runtime.Frames.scan parts.flatten pc).map (MachoLink.Runtime.Frames.Frame.grown n) := by
  obtain ⟨rest,shape⟩ : ∃ rest, starts.val = 0#usize :: rest := by
    cases h : starts.val with
    | nil => simp [h] at first
    | cons a l => simp [h] at first; exact ⟨l,by rw [first]⟩
  obtain ⟨r,run,len,final⟩ := onward size small shows starts.val parts 0#usize rest 0 1#usize s [] none shape rfl rfl read rfl
    (fun _ _ => rfl) trivial (fun c _ => ⟨[],[],.none,.nil,rfl⟩) (fun _ => opens)
  refine ⟨r,run,len,fun c again => ?_⟩
  obtain ⟨all,ok,pad⟩ := final c again
  exact ⟨all,ok,pad,pad.scan⟩

#print axioms padded

end UnwindPad
