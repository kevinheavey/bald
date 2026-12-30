import CoffHeader

/-! The string table of an object, which Bald cuts out of the file and searches for its last zero. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open Stub (field unsigned)
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffSymbols CoffNames CoffHeader
namespace CoffStrings
set_option linter.unusedSimpArgs false

/-- Bald notes a zero at or after every one from the fifth byte on. -/
theorem last_zero (start : Std.Usize) (s : Slice Std.U8) : ∃ t, StringTable.new start s = ok t ∧ t.start = start ∧ t.bytes = s ∧
    ∀ q, 4 ≤ q → s.val[q]? = some 0#u8 → ∃ n, t.last_nul = some n ∧ q ≤ n.val := by
  unfold StringTable.new
  by_cases long : 4 ≤ s.val.length
  · have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨4#usize⟩ = ok (some (s.drop 4#usize)) := by
      change core.slice.index.SliceIndexRangeFromUsizeSlice.get _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
      exact ite_eq_left (by simpa using long)
    have dv : (s.drop 4#usize).val = s.val.drop 4 := by simp
    generalize s.drop 4#usize = d at got dv
    have top := s.property
    by_cases none_ : d.val.reverse.findIdx (· == 0#u8) < d.val.length
    · have search : memchr_1.memchr.memrchr 0#u8 d = ok (some (Usize.ofNatCore (d.val.length-1-d.val.reverse.findIdx (· == 0#u8)) (by have := d.property; scalar_tac))) := by
        unfold memchr_1.memchr.memrchr
        rw [dite_eq_left none_]
      generalize hz : (Usize.ofNatCore (d.val.length-1-d.val.reverse.findIdx (· == 0#u8)) (by have := d.property; scalar_tac) : Std.Usize) = z at search
      have zv : z.val = d.val.length-1-d.val.reverse.findIdx (· == 0#u8) := by rw [← hz]; simp
      have dl : d.val.length = s.val.length-4 := by rw [dv,List.length_drop]
      obtain ⟨w,w1,w2,wv⟩ := Straight.plusSize z 4#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
      refine ⟨⟨start,s,some w⟩,?_,rfl,rfl,fun q four zero => ⟨w,rfl,?_⟩⟩
      · simp only [got,core.option.Option.and_then,core.option.Option.map,StringTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionUsize,
          StringTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionUsize.call_once,search,
          StringTable.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize,StringTable.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once,
          w1,w2,lift,bind_ok,bind_tc_ok]
      · have at_ : d.val[q-4]? = some 0#u8 := by rw [dv,List.getElem?_drop,show 4+(q-4) = q by omega]; exact zero
        have lt : q-4 < d.val.length := (List.getElem?_eq_some_iff.mp at_).1
        have : d.val.reverse.findIdx (· == 0#u8) ≤ d.val.length-1-(q-4) := by
          by_contra more
          have no := List.not_of_lt_findIdx (p := (· == 0#u8)) (xs := d.val.reverse) (i := d.val.length-1-(q-4)) (by omega)
          rw [List.getElem_reverse] at no
          have is : d.val[d.val.length-1-(d.val.length-1-(q-4))]'(by omega) = 0#u8 := by
            have : d.val.length-1-(d.val.length-1-(q-4)) = q-4 := by omega
            simp only [this]
            rw [List.getElem?_eq_getElem lt] at at_; exact Option.some.inj at_
          rw [is] at no; simp at no
        simp only [UScalar.ofNatCore_val_eq] at wv
        show q ≤ w.val
        omega
    · have search : memchr_1.memchr.memrchr 0#u8 d = ok none := by
        unfold memchr_1.memchr.memrchr
        rw [dite_eq_right none_]
      refine ⟨⟨start,s,none⟩,?_,rfl,rfl,fun q four zero => ?_⟩
      · simp only [got,core.option.Option.and_then,core.option.Option.map,StringTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionUsize,
          StringTable.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionUsize.call_once,search,bind_ok,bind_tc_ok]
      · exfalso
        have at_ : d.val[q-4]? = some 0#u8 := by rw [dv,List.getElem?_drop,show 4+(q-4) = q by omega]; exact zero
        apply none_
        have : 0#u8 ∈ d.val.reverse := by rw [List.mem_reverse]; exact List.mem_of_getElem? at_
        have := List.findIdx_lt_length_of_exists (p := (· == 0#u8)) ⟨_,this,by simp⟩
        simpa using this
  · have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s ⟨4#usize⟩ = ok none := by
      change core.slice.index.SliceIndexRangeFromUsizeSlice.get _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get
      exact ite_eq_right (by simpa using long)
    refine ⟨⟨start,s,none⟩,?_,rfl,rfl,fun q four zero => ?_⟩
    · simp only [got,core.option.Option.and_then,core.option.Option.map,bind_ok,bind_tc_ok]
    · have := (List.getElem?_eq_some_iff.mp zero).1; omega

theorem range_end_ok (data : Slice Std.U8) (p n : Std.Usize) (room : p.val+n.val ≤ data.val.length) :
    ∃ e, bald_binary_read.range_end data p n = ok (some e) ∧ e.val = p.val+n.val := by
  have top := data.property
  obtain ⟨v,sum,vv⟩ : ∃ z : Std.Usize, Usize.checked_add p n = some z ∧ z.val = p.val+n.val := by
    have spec := Usize.checked_add_bv_spec p n
    cases e : Usize.checked_add p n with
    | none => rw [e] at spec; simp at spec; scalar_tac
    | some z => rw [e] at spec; simp at spec; exact ⟨z,rfl,spec.2.1⟩
  refine ⟨v,?_,vv⟩
  have : v ≤ data.len := by rw [UScalar.le_equiv]; simp; omega
  simp [bald_binary_read.range_end,lift,sum,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
    bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,this]
  simpa using this

theorem word_ok (data : Slice Std.U8) (p : Std.Usize) (room : p.val+4 ≤ data.val.length) :
    ∃ v, bald_binary_read.read_u32_le data p = ok (some v) ∧ v.val = number (bytes data.val) p.val 4 := by
  obtain ⟨s,cut,sv⟩ := slice_at data p 4#usize (by simpa using room)
  simp only [UScalar.ofNatCore_val_eq] at sv
  have len : s.val.length = (4#usize : Std.Usize).val := by rw [sv,field,List.length_take,List.length_drop]; simp only [UScalar.ofNatCore_val_eq]; omega
  let a : Std.Array Std.U8 4#usize := .from s.val len
  refine ⟨core.num.U32.from_le_bytes a,?_,?_⟩
  · unfold bald_binary_read.read_u32_le
    have : s.length = (4#usize : Std.Usize).val := len
    have copy : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok a) := dite_eq_left this
    simp only [cut,core.option.Try.branch,copy,core.result.Result.ok,lift,bind_ok,bind_tc_ok]
  · rw [Stub.word32,LinkFields.number_unsigned _ _ _ room,← sv]
    simp [a]

/-- **Every long name of the Lean linker is in Bald's string table.** -/
theorem strings_exact {name_ : Str} {data : Slice Std.U8} {start : Std.Usize} {present : Bool} {t : StringTable} {h : PeLink.Header}
    (run : StringTable.read name_ data start present = ok (.Ok t)) (at_ : start.val = h.table+h.rows*h.width) (there : h.table ≠ 0 → present = true) :
    Strings data h t := by
  intro offset title found
  obtain ⟨room,four,inside,zero,_⟩ := long_text found
  have given : h.table ≠ 0 := by
    unfold PeLink.longName at found
    obtain ⟨_,some_,_⟩ := CoreLink.bind_ok.mp found
    simpa using CoreLink.require_ok.mp some_
  rw [← at_] at room zero inside ⊢
  generalize hs : number (bytes data.val) start.val 4 = size at *
  obtain ⟨v,word,vv⟩ := word_ok data start (by omega)
  have wide : (UScalar.cast .Usize v : Std.Usize).val = size := by
    rw [UScalar.cast_val_eq,← hs,← vv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  obtain ⟨e,stop,ev⟩ := range_end_ok data start (UScalar.cast .Usize v) (by rw [wide]; exact room)
  rw [wide] at ev
  obtain ⟨s,cut,sv⟩ := Stub.middle data start e (by omega) (by omega)
  have sv : s.val = field data.val start.val size := by rw [sv]; simp [field,ev]
  obtain ⟨u,made,_,ub,last⟩ := last_zero start s
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,e⟩ = ok s := cut
  have n0 : ¬ (UScalar.cast .Usize v : Std.Usize) = 0#usize := fun e => by have := congrArg UScalar.val e; rw [wide] at this; simp at this; omega
  have n4 : ¬ (UScalar.cast .Usize v : Std.Usize) < 4#usize := by rw [UScalar.lt_equiv,wide]; simp only [UScalar.ofNatCore_val_eq]; omega
  have ran : StringTable.read name_ data start present = ok (.Ok u) := by
    unfold StringTable.read
    simp only [there given,ite_true,word,core.option.Option.Insts.AnyhowContextTNever.with_context,core.result.Result.Insts.CoreOpsTry.branch,lift,bne_iff_ne,ne_eq,n0,not_false_eq_true,n4,ite_false,
      stop,cut,made,bind_ok,bind_tc_ok]
  have same : t = u := by
    have := run.symm.trans ran
    simpa using this
  subst same
  refine ⟨four,?_,by rw [ub,sv]⟩
  obtain ⟨i,hi,is⟩ := List.mem_iff_getElem.mp zero
  have len : i < size-offset := by rw [field,List.length_take] at hi; omega
  obtain ⟨n,hn,le⟩ := last (offset+i) (by omega) (by
    rw [sv,field,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
    have := List.getElem?_eq_getElem hi
    rw [is,field,List.getElem?_take,ite_eq_left len,List.getElem?_drop] at this
    rw [← this]; congr 1; omega)
  exact ⟨n,hn,by omega⟩

theorem range_end_inv {data : Slice Std.U8} {p n e : Std.Usize} (run : bald_binary_read.range_end data p n = ok (some e)) :
    e.val = p.val+n.val ∧ e.val ≤ data.val.length := by
  unfold bald_binary_read.range_end at run
  cases sum : Usize.checked_add p n with
  | none => simp [sum,lift,core.option.Option.filter] at run
  | some v =>
    have spec := Usize.checked_add_bv_spec p n
    rw [sum] at spec
    simp [sum,lift,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once] at run spec
    obtain ⟨le,rfl⟩ := run
    exact ⟨spec.2.1,le⟩

/-- Bald keeps where the table starts, and it lies in the file. -/
theorem start_exact {name_ : Str} {data : Slice Std.U8} {start : Std.Usize} {present : Bool} {t : StringTable}
    (run : StringTable.read name_ data start present = ok (.Ok t)) (inside : start.val ≤ data.val.length) :
    t.start = start ∧ Window data t := by
  have made : ∀ {s : Slice Std.U8}, s.val = field data.val start.val s.val.length → start.val+s.val.length ≤ data.val.length → (StringTable.new start s >>= fun st => (ok (.Ok st) : Result (core.result.Result StringTable anyhow.Error))) = ok (.Ok t) →
      t.start = start ∧ Window data t := by
    intro s sv fits run
    obtain ⟨u,h,is,ub,_⟩ := last_zero start s
    rw [h] at run
    have : u = t := by simpa using run
    rw [← this]
    exact ⟨is,by unfold Window; rw [is,ub]; exact ⟨sv,fits⟩⟩
  have part : ∀ {n e : Std.Usize} {s : Slice Std.U8}, bald_binary_read.range_end data start n = ok (some e) →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,e⟩ = ok s →
      s.val = field data.val start.val s.val.length ∧ start.val+s.val.length ≤ data.val.length := by
    intro n e s stop cut
    obtain ⟨ev,le⟩ := range_end_inv stop
    obtain ⟨s',cut',sv⟩ := Stub.middle data start e (by omega) le
    have cut' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data ⟨start,e⟩ = ok s' := cut'
    have : s = s' := by have := cut.symm.trans cut'; simpa using this
    subst this
    have len : s.val.length = e.val-start.val := by rw [sv,List.length_take,List.length_drop]; omega
    rw [len]
    exact ⟨sv,by omega⟩
  unfold StringTable.read at run
  split at run
  · obtain ⟨o,_,run⟩ := back run
    obtain ⟨r,context,run⟩ := back run
    obtain ⟨cf,branch,run⟩ := back run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    simp only [lift,bind_ok,bind_tc_ok] at run
    split at run
    · split at run
      · exfalso; repeat obtain ⟨_,_,run⟩ := back run
        simp at run
      · obtain ⟨e,stop,run⟩ := back run
        cases e with
        | none => exfalso; repeat obtain ⟨_,_,run⟩ := back run
                  simp at run
        | some e => obtain ⟨_,cut,run⟩ := back run; exact made (part stop cut).1 (part stop cut).2 run
    · obtain ⟨e,stop,run⟩ := back run
      cases e with
      | none => exfalso; repeat obtain ⟨_,_,run⟩ := back run
                simp at run
      | some e => obtain ⟨_,cut,run⟩ := back run; exact made (part stop cut).1 (part stop cut).2 run
  · simp only [lift,bind_ok,bind_tc_ok] at run
    exact made (by simp [field]; rfl) (by simpa using inside) run

#print axioms strings_exact
#print axioms last_zero
end CoffStrings
