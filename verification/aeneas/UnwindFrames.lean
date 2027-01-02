import UnwindCommon
import UnwindPad

/-! Bald's list of the functions in `__eh_frame` is what the reference reads there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open CoreLink (require_ok)
open Relr.Elf (bytes number)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Common Commons Frame Record Run common record frame width value walk walk_run)
namespace UnwindFrames
set_option linter.unusedSimpArgs false

theorem number_moved {b : ByteArray} {o : Nat} {s : List Std.U8} (holds : Holds b o s) : ∀ (n k : Nat), k+n ≤ s.length →
    number (LinkBytes.bytes s) k n = number b (o+k) n
  | 0, _, _ => by simp [number,Relr.Store.read,Relr.value]
  | n+1, k, h => by
    have own := (Holds.own s).same k (by omega)
    rw [Nat.zero_add] at own
    rw [MachoLink.Tables.number_succ,MachoLink.Tables.number_succ,own,holds.same k (by omega),number_moved holds n (k+1) (by omega)]
    rfl

theorem number_word {b : ByteArray} {o : Nat} {s : List Std.U8} (holds : Holds b o s) (k : Nat) (h : k+4 ≤ s.length) :
    number b (o+k) 4 = LeFields.word s k :=
  UnwindPad.Shows.word (i := 0) (j := s.length) ⟨holds.room,fun k _ _ h => holds.same k h⟩ (by omega) (by omega) h

theorem value_moved {b : ByteArray} {o : Nat} {s : List Std.U8} (holds : Holds b o s) {e k a stop v q : Nat}
    (ok_ : value b e (o+k) a stop = .ok (v,q)) (fit : stop ≤ o+s.length) :
    value (LinkBytes.bytes s) e k a s.length = .ok (v,q-o) ∧ ∃ n, width (e%16) = .ok n ∧ q = o+k+n ∧ q ≤ stop := by
  unfold value at ok_ ⊢
  simp only [CoreLink.bind_ok,require_ok,decide_eq_true_eq] at ok_ ⊢
  obtain ⟨n,wide,_,low,ok_⟩ := ok_
  rw [← number_moved holds n k (by omega)] at ok_
  have q : q = o+k+n := by
    split at ok_
    · cases ok_; rfl
    · cases ok_; rfl
    · cases ok_
  subst q
  refine ⟨⟨n,wide,(),by omega,?_⟩,n,wide,rfl,low⟩
  split at ok_
  · cases ok_; rw [show o+k+n-o = k+n by omega]; rfl
  · cases ok_; rw [show o+k+n-o = k+n by omega]; rfl
  · cases ok_

/-- A plain number does not depend on where it is loaded. -/
theorem value_plain {b : ByteArray} {e p a stop : Nat} (h : e < 16) (a' : Nat) : value b e p a stop = value b e p a' stop := by
  unfold value
  rw [show e/16%8 = 0 by omega]; rfl

/-! The records -/

abbrev Records := bald_eh_frame_read.Records
abbrev next := bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next

theorem word_run (d : Slice Std.U8) (i p : Std.Usize) (h : p.val+4 ≤ d.val.length) :
    ∃ w, bald_eh_frame_read.Records.u32 ⟨d,i,false,false⟩ p = ok (some w) ∧ w.val = LeFields.word d.val p.val := by
  obtain ⟨o,run,is⟩ := UnwindPad.read_run d p
  cases o with
  | none => exact absurd h is
  | some w =>
    refine ⟨w,?_,is.2⟩
    simp [bald_eh_frame_read.Records.u32,run,core.option.Option.map,
      bald_eh_frame_read.Records.u32.closure.Insts.CoreOpsFunctionFnOnceTupleU32U32.call_once]

private theorem joined (a b : List Std.U8) : Stub.unsigned (a ++ b) = Stub.unsigned a + 256 ^ a.length * Stub.unsigned b := by
  induction a with
  | nil => simp [Stub.unsigned]
  | cons x a ih => simp only [List.cons_append,Stub.unsigned,ih,List.length_cons,Nat.pow_succ]; ring

/-- The reader takes a record's length and its id in one read of eight bytes. -/
theorem header_run (d : Slice Std.U8) (i p : Std.Usize) : ∃ o, bald_eh_frame_read.Records.u64 ⟨d,i,false,false⟩ p = ok o ∧
    match o with
    | none => ¬ p.val+8 ≤ d.val.length
    | some h => p.val+8 ≤ d.val.length ∧ (UScalar.cast .U32 h : Std.U32).val = LeFields.word d.val p.val ∧
        h.val/2^32 = LeFields.word d.val (p.val+4) := by
  obtain ⟨o,run,is⟩ := UnwindPad.slice_run d p 8#usize
  cases o with
  | none =>
    exact ⟨none,by simp [bald_eh_frame_read.Records.u64,bald_binary_read.read_u64_le,run,core.option.Try.branch,
      core.option.FromResidual.from_residual,core.option.Option.map],is⟩
  | some r =>
    obtain ⟨fits,is⟩ := is
    have fits : p.val+8 ≤ d.val.length := fits
    have is : r.val = (d.val.drop p.val).take 8 := is
    obtain ⟨a,copy,same⟩ := Stub.array (n := 8#usize) r (by rw [is]; simp; omega)
    refine ⟨some (core.num.U64.from_le_bytes a),?_,fits,?_⟩
    · simp [bald_eh_frame_read.Records.u64,bald_binary_read.read_u64_le,run,core.option.Try.branch,copy,core.result.Result.ok,lift,
        core.option.Option.map,bald_eh_frame_read.Records.u64.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
    have whole : (core.num.U64.from_le_bytes a).val = Stub.unsigned ((d.val.drop p.val).take 8) := by rw [Stub.word64,same,is]
    have four : ((d.val.drop p.val).take 4).length = 4 := by simp; omega
    have low : Stub.unsigned ((d.val.drop p.val).take 4) < 2^32 := by
      rw [← Stub.little]
      exact (BitVec.isLt _).trans_eq (by rw [List.length_map,four])
    rw [show 8 = 4+4 by rfl,List.take_add,joined,four,List.drop_drop] at whole
    rw [UScalar.cast_val_eq]
    change _ % 2^32 = Stub.unsigned _ ∧ _ = Stub.unsigned _
    omega

theorem in_range (a b v : Std.U32) :
    core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      { start := a, «end» := b } v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  have le : core.cmp.impls.PartialOrdU32.le a v = decide (a.val ≤ v.val) := rfl
  have lt : core.cmp.impls.PartialOrdU32.lt v b = decide (v.val < b.val) := rfl
  by_cases h : a.val ≤ v.val <;> simp [core.ops.range.Range.contains,le,lt,h]

theorem next_record (d : Slice Std.U8) (i : Std.Usize) (long : 4 < LeFields.word d.val i.val) (short : LeFields.word d.val i.val < 0xfffffff0)
    (fit : i.val+4+LeFields.word d.val i.val ≤ d.val.length) :
    ∃ (e at_ : Std.Usize) (part : Slice Std.U8) (id : Std.U64),
      next ⟨d,i,false,false⟩ = ok (some (.Ok (.Record ⟨i,part,id,.Dwarf32,at_⟩)),⟨d,e,false,false⟩) ∧
      e.val = i.val+4+LeFields.word d.val i.val ∧ at_.val = i.val+4 ∧ id.val = LeFields.word d.val (i.val+4) ∧
      part.val = (d.val.drop i.val).take (4+LeFields.word d.val i.val) := by
  have cap := d.property
  obtain ⟨o,read,is⟩ := header_run d i i
  cases o with
  | none => exact absurd (by omega) is
  | some h =>
  obtain ⟨-,low,high⟩ := is
  generalize number_eq : (UScalar.cast .U32 h : Std.U32) = n at low
  rw [← low] at long short fit ⊢
  have guard : (4#u32 : Std.U32).val ≤ n.val ∧ n.val < (4294967280#u32 : Std.U32).val := by
    change 4 ≤ n.val ∧ n.val < 4294967280; omega
  have size : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  obtain ⟨total,plus,wrap,totals⟩ := Straight.plusSize (UScalar.cast .Usize n) 4#usize (by rw [size]; change _+4 ≤ _; omega)
  have totals : total.val = n.val+4 := by rw [totals,size]; rfl
  obtain ⟨o,slice,part_is⟩ := UnwindPad.slice_run d i total
  cases o with
  | none => exact absurd (by omega) part_is
  | some part =>
  obtain ⟨-,parts⟩ := part_is
  obtain ⟨p,plus4,wrap4,ps⟩ := Straight.plusSize i 4#usize (by change _+4 ≤ _; omega)
  have length : (Slice.len part).val = total.val := by
    simp only [Slice.len_val,Slice.length,parts,List.length_take,List.length_drop]; omega
  obtain ⟨e,add,wadd,es⟩ := Straight.plusSize i (Slice.len part) (by omega)
  let id : Std.U64 := ⟨h.bv >>> (32#i32 : Std.I32).toNat⟩
  let record : bald_eh_frame_read.Record := ⟨i,part,id,.Dwarf32,p⟩
  have ordinary : bald_eh_frame_read.Records.ordinary ⟨d,i,false,false⟩ = ok (some record) := by
    simp only [bald_eh_frame_read.Records.ordinary,Bool.false_eq_true,ite_false,read,number_eq,bind_ok,bind_tc_ok,core.option.Try.branch,lift,in_range,guard,
      and_self,decide_true,ite_true,plus,wrap,slice,Straight.shr h 32#i32 (by decide),Straight.shrU64 h 32#i32 (by decide),plus4,wrap4]
    rfl
  have ends : bald_eh_frame_read.Record.end record = ok e := by simp only [record,bald_eh_frame_read.Record.end,add,wadd,lift]
  have some_ : ¬ i ≥ Slice.len d := by change ¬ (Slice.len d).val ≤ i.val; simp; omega
  refine ⟨e,p,part,id,?_,by omega,ps,?_,by rw [parts,totals,Nat.add_comm]⟩
  · simp only [next,bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,Bool.false_eq_true,ite_false,some_,ordinary,bind_ok,
      bind_tc_ok,ends]
    rfl
  · change (h.bv >>> (32#i32 : Std.I32).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact high

/-- Without eight bytes, or with a length that is not a plain one, the general reader answers. -/
theorem next_general (d : Slice Std.U8) (i : Std.Usize) (some_ : ¬ i ≥ Slice.len d)
    (other : i.val+8 ≤ d.val.length → LeFields.word d.val i.val < 4) :
    next ⟨d,i,false,false⟩ = bald_eh_frame_read.Records.general ⟨d,i,false,false⟩ := by
  have skip : bald_eh_frame_read.Records.ordinary ⟨d,i,false,false⟩ = ok none := by
    obtain ⟨o,read,is⟩ := header_run d i i
    cases o with
    | none => simp [bald_eh_frame_read.Records.ordinary,read,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some h =>
      obtain ⟨fits,low,-⟩ := is
      have few := other fits
      generalize number_eq : (UScalar.cast .U32 h : Std.U32) = n at low
      have guard : ¬ ((4#u32 : Std.U32).val ≤ n.val ∧ n.val < (4294967280#u32 : Std.U32).val) := by
        change ¬ (4 ≤ n.val ∧ _); omega
      simp only [bald_eh_frame_read.Records.ordinary,Bool.false_eq_true,ite_false,read,number_eq,core.option.Try.branch,lift,bind_ok,bind_tc_ok,in_range,guard,
        decide_false]
  simp only [next,bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,Bool.false_eq_true,ite_false,some_,skip,bind_ok,bind_tc_ok]

/-- A zero word is skipped. -/
theorem next_zero (d : Slice Std.U8) (i : Std.Usize) (fit : i.val+4 ≤ d.val.length) (zero : LeFields.word d.val i.val = 0) :
    ∃ e : Std.Usize, next ⟨d,i,false,false⟩ = ok (some (.Ok (.Terminator i)),⟨d,e,false,false⟩) ∧ e.val = i.val+4 := by
  have cap := d.property
  obtain ⟨n,first,ns⟩ := word_run d i i (by omega)
  obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize i 4#usize (by change _+4 ≤ _; omega)
  have some_ : ¬ i ≥ Slice.len d := by change ¬ (Slice.len d).val ≤ i.val; simp; omega
  rw [next_general d i some_ (by omega)]
  have zero : n = 0#u32 := UScalar.eq_of_val_eq (ns.trans zero)
  refine ⟨p,?_,ps⟩
  unfold bald_eh_frame_read.Records.general
  simp only [Bool.false_eq_true,ite_false,some_,first,bind_ok,bind_tc_ok,zero,ite_true,plus,wrap,lift]

/-- The section ends, perhaps after a few zeros. -/
theorem next_end (d : Slice Std.U8) (i : Std.Usize) (few : d.val.length < i.val+4) (zeros : ∀ k, i.val ≤ k → (h : k < d.val.length) → d.val[k].val = 0) :
    ∃ r, next ⟨d,i,false,false⟩ = ok (none,r) := by
  by_cases some_ : i ≥ Slice.len d
  · simp only [next,bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,Bool.false_eq_true,ite_false,some_,ite_true]; exact ⟨_,rfl⟩
  rw [next_general d i some_ (by omega)]
  unfold bald_eh_frame_read.Records.general
  have lt : i.val < d.val.length := by
    have : ¬ (Slice.len d).val ≤ i.val := some_
    simpa using this
  obtain ⟨o,run,is⟩ := UnwindPad.read_run d i
  have none_ : o = none := by
    cases o with
    | none => rfl
    | some w => exact absurd is.1 (by omega)
  subst none_
  have word : bald_eh_frame_read.Records.u32 ⟨d,i,false,false⟩ i = ok none := by
    simp [bald_eh_frame_read.Records.u32,run,core.option.Option.map]
  obtain ⟨r,cut,part⟩ := Stub.tail d i (by omega)
  simp only [Bool.false_eq_true,ite_false,some_,word,bind_ok,bind_tc_ok,core.slice.index.Slice.index,cut,core.slice.Slice.iter]
  rw [core.slice.iter.IteratorSliceIter.all_eq _ _ (fun b => decide (b = 0#u8)) (fun _ => rfl)]
  have all : (r.val.drop 0).all (fun b => decide (b = 0#u8)) = true := by
    rw [List.drop_zero,part,List.all_eq_true]
    intro x mem
    obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.length_drop] at h
    have := zeros (i.val+k) (by omega) (by omega)
    simp only [List.getElem_drop,decide_eq_true_eq]
    exact UScalar.eq_of_val_eq this
  simp only [bind_ok,bind_tc_ok,uncurry,all,ite_true]
  exact ⟨_,rfl⟩

/-- The bytes after a record's CIE pointer. -/
theorem body_run (d : Slice Std.U8) {i at_ : Std.Usize} {part : Slice Std.U8} {id : Std.U64} {n : Nat} (long : 4 ≤ n) (fit : i.val+4+n ≤ d.val.length)
    (at_is : at_.val = i.val+4) (is : part.val = (d.val.drop i.val).take (4+n)) :
    ∃ s, bald_eh_frame_read.Record.body ⟨i,part,id,.Dwarf32,at_⟩ = ok s ∧ s.val = (d.val.drop (i.val+8)).take (n-4) := by
  have cap := d.property
  obtain ⟨lead,sub,wsub,leads⟩ := Straight.minusSize at_ i (by omega)
  obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize lead 4#usize (by change _+4 ≤ _; omega)
  have ps : p.val = lead.val+4 := ps
  obtain ⟨s,cut,ss⟩ := Stub.tail part p (by rw [is]; simp; omega)
  refine ⟨s,?_,?_⟩
  · unfold bald_eh_frame_read.Record.body
    simp only [sub,wsub,lift,bind_ok,bind_tc_ok,bald_eh_frame_read.Format.id_size,plus,wrap,core.slice.index.Slice.index,cut]
  · rw [ss,is,List.drop_take,List.drop_drop,show p.val = 8 by omega]
    congr 1; omega

/-! The CIE of a record -/

theorem cie_found {cies : Slice (Std.Usize × Std.U8)} (sorted : cies.val.Pairwise fun a b => a.1.val < b.1.val) {y : Std.Usize} {e : Std.U8}
    (mem : (y,e) ∈ cies.val) {r : bald_eh_frame_read.Record} (is : y.val+r.id.val = r.id_offset.val) :
    cie_encoding cies r = ok (some e) := by
  have mx := cies.property
  obtain ⟨m,narrow,ms⟩ := small_size r.id (by have := r.id_offset.hBounds; scalar_tac)
  have sub := Usize.checked_sub_bv_spec r.id_offset m
  have back : Usize.checked_sub r.id_offset m = some y := by
    cases c : Usize.checked_sub r.id_offset m with
    | none => rw [c] at sub; have : r.id_offset.val < m.val := by simpa using sub
              omega
    | some z => rw [c] at sub; obtain ⟨_,s,_⟩ := sub; exact congrArg some (UScalar.eq_of_val_eq (by omega))
  obtain ⟨j,h,item⟩ := List.mem_iff_getElem.mp mem
  have same (k : Nat) (hk : k < cies.val.length) (eq : cies.val[k].1.val = y.val) : k = j := by
    rcases Nat.lt_trichotomy k j with lt | rfl | lt
    · have := List.pairwise_iff_getElem.mp sorted k j hk h lt; rw [item] at this; simp only at this; omega
    · rfl
    · have := List.pairwise_iff_getElem.mp sorted j k h hk lt; rw [item] at this; simp only at this; omega
  obtain ⟨⟨z,f⟩,last⟩ : ∃ p, cies.val.getLast? = some p := by
    cases l : cies.val.getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp l] at h; simp at h
    | some p => exact ⟨p,rfl⟩
  unfold cie_encoding
  simp only [bald_eh_frame_read.Record.impl.id_offset,bald_eh_frame_read.Record.impl.id,narrow,core.result.Result.ok,core.option.Try.branch,bind_ok,
    bind_tc_ok,lift,back,core.slice.Slice.last,last]
  by_cases here : z = y
  · subst here
    refine (ite_eq_left rfl).trans ?_
    rw [List.getLast?_eq_getElem?] at last
    have lt : cies.val.length-1 < cies.val.length := by omega
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at last
    have := same _ lt (by rw [last])
    simp only [this,item,Prod.mk.injEq] at last
    rw [last.2]
  · refine (ite_eq_right here).trans ?_
    let cmp := core.slice.Slice.binary_search_by_key.compare
      cie_encoding.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeU8Usize core.cmp.OrdUsize y
    have step (b : Std.Usize × Std.U8) : cmp.call_mut () b = ok (compare b.1.val y.val,()) := by
      obtain ⟨_,_⟩ := b
      simp [cmp,cie_encoding.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeU8Usize.call_mut,core.cmp.OrdUsize]
    have order : core.slice.Slice.binary_search_by.ordered cmp cies () j (j+1) := by
      intro k x
      rw [step]
      by_cases c : k < j
      · have := List.pairwise_iff_getElem.mp sorted k j x h c
        rw [item] at this
        rw [Nat.compare_eq_lt.mpr this,ite_eq_left c]
      · rw [ite_eq_right c]
        by_cases d : k < j+1
        · have : k = j := by omega
          subst this
          rw [Nat.compare_eq_eq.mpr (by rw [item]),ite_eq_left d]
        · have := List.pairwise_iff_getElem.mp sorted j k h x (by omega)
          rw [item] at this
          rw [Nat.compare_eq_gt.mpr this,ite_eq_right d]
    have run := core.slice.Slice.binary_search_by.eq cmp _ () j (j+1) (Nat.le_succ j) (by omega) order
    have run : core.slice.Slice.binary_search_by_key cie_encoding.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeU8Usize core.cmp.OrdUsize
      cies y () = _ := run
    rw [run]
    have item' : cies.val[j]? = some (y,e) := by rw [List.getElem?_eq_getElem h,item]
    simp only [core.slice.Slice.binary_search_by.answer,Nat.lt_succ_self,ite_true,core.result.Result.ok,core.option.Try.branch,
      Nat.add_sub_cancel,bind_ok,bind_tc_ok,Slice.index_usize]
    rw [show cies[Usize.ofNatCore j (by scalar_tac)]? = some (y,e) from item']
    exact Std.bind_ok _ _

/-! The functions -/

/-- Bald knows the CIEs that the reference has read. -/
structure Knows (o i : Nat) (C : Commons) (cies : List (Std.Usize × Std.U8)) : Prop where
  all : ∀ x c, C.lookup x = some c → ∃ p ∈ cies, x = o+p.1.val ∧ c.pointer = p.2.val
  sorted : cies.Pairwise fun a b => a.1.val < b.1.val
  before : ∀ p ∈ cies, p.1.val < i

theorem Knows.later {o i j : Nat} (k : Knows o i C cies) (h : i ≤ j) : Knows o j C cies :=
  ⟨k.all,k.sorted,fun p m => Nat.lt_of_lt_of_le (k.before p m) h⟩

theorem Knows.more {o i j : Nat} {at_ : Std.Usize} {e : Std.U8} {c : Common} (k : Knows o i C cies) (is : at_.val = i) (h : i < j)
    (code : e.val = c.pointer) : Knows o j ((o+i,c) :: C) (cies ++ [(at_,e)]) := by
  refine ⟨fun x d found => ?_,?_,fun p mem => ?_⟩
  · rw [List.lookup_cons] at found
    split at found
    · next same =>
      cases found
      exact ⟨(at_,e),by simp,by simp only [is]; exact eq_of_beq same,code.symm⟩
    · obtain ⟨p,mem,r⟩ := k.all x d found
      exact ⟨p,List.mem_append_left _ mem,r⟩
  · refine List.pairwise_append.mpr ⟨k.sorted,List.pairwise_singleton _ _,fun a m b n => ?_⟩
    rw [List.mem_singleton.mp n]
    have := k.before a m
    simp only; omega
  · rcases List.mem_append.mp mem with m | m
    · have := k.before p m; omega
    · rw [List.mem_singleton.mp m]; simp only; omega

/-- A function that the section describes: its address, the offset of its record and its length. -/
def listed (rs : List Record) : List (Nat × Nat × Nat) := rs.filterMap fun r => r.frame.map fun f => (f.start,r.offset,f.stop-f.start)

def shown (l : List Fde) : List (Nat × Nat × Nat) := l.map fun f => (f.address.val,f.offset.val,f.length.val)

theorem frame_range {b : ByteArray} {t : Table} {c : Common} {p stop : Nat} {f : Frame} (h : frame b t c p stop = .ok f) :
    ∃ start size q r, value b c.pointer p (t.address+(p-t.offset)) stop = .ok (start,q) ∧ value b (c.pointer%16%8) q 0 stop = .ok (size,r) ∧
      f.start = start ∧ f.stop = start+size := by
  unfold frame at h
  simp only [CoreLink.bind_ok,require_ok] at h
  obtain ⟨⟨start,q⟩,one,⟨size,r⟩,two,_,_,h⟩ := h
  refine ⟨start,size,q,r,one,two,?_⟩
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · simp only [CoreLink.bind_ok,require_ok] at h
    obtain ⟨_,_,_,_,h⟩ := h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · simp only [CoreLink.bind_ok,require_ok] at h
      obtain ⟨_,_,h⟩ := h
      split at h
      · cases h; exact ⟨rfl,rfl⟩
      · simp only [CoreLink.bind_ok,require_ok] at h
        obtain ⟨_,_,_,_,h⟩ := h
        cases h; exact ⟨rfl,rfl⟩

/-- A pointer that the reference reads in the section is the one that Bald reads. -/
theorem pointer_run {b : ByteArray} {d : Slice Std.U8} {o : Nat} (holds : Holds b o d.val) {e : Std.U8} {k : Std.Usize} {base : Std.U64}
    {stop v q : Nat} (h : value b e.val (o+k.val) (base.val+k.val) stop = .ok (v,q)) (fit : stop ≤ o+d.val.length) :
    ∃ w : Std.U64, read_encoded d k e base = ok (some w) ∧ w.val = v := by
  obtain ⟨moved,-⟩ := value_moved holds h fit
  obtain ⟨r,run,is⟩ := FrameValue.value_read d k e base
  rw [moved] at is
  cases r with
  | none => simp [Except.toOption] at is
  | some w => exact ⟨w,run,by simpa [Except.toOption] using is⟩

theorem fde_run {b : ByteArray} {d : Slice Std.U8} {t : Table} {base : Std.U64} {from_ : Std.Usize} (holds : Holds b (t.offset+from_.val) d.val)
    (loads : base.val = t.address+from_.val) (few : from_.val+d.val.length < 2^32) {cies : Slice (Std.Usize × Std.U8)} {i at_ : Std.Usize} {part : Slice Std.U8} {id : Std.U64} {e : Std.U8} {c : Common}
    (cie : cie_encoding cies ⟨i,part,id,.Dwarf32,at_⟩ = ok (some e)) (code : c.pointer = e.val) (at_is : at_.val = i.val+4) {stop : Nat} {f : Frame}
    (run : frame b t c (t.offset+from_.val+i.val+8) stop = .ok f) (fit : stop ≤ t.offset+from_.val+d.val.length) :
    ∃ r, fde d base from_ cies ⟨i,part,id,.Dwarf32,at_⟩ = ok (some r) ∧ r.address.val = f.start ∧ r.offset.val = from_.val+i.val ∧ r.length.val = f.stop-f.start := by
  have cap := d.property
  obtain ⟨start,size,q,r,one,two,rfl,ends⟩ := frame_range run
  rw [code] at one two
  rw [show t.address+(t.offset+from_.val+i.val+8-t.offset) = t.address+from_.val+(i.val+8) by omega,Nat.add_assoc _ i.val 8] at one
  obtain ⟨-,n,wide,q_is,q_fit⟩ := value_moved holds one fit
  have pos := MachoLink.Runtime.Frames.width_pos wide
  obtain ⟨p,plus,wrap,ps⟩ := Straight.plusSize at_ 4#usize (by change _+4 ≤ _; omega)
  have ps : p.val = i.val+8 := by have : p.val = at_.val+4 := ps; omega
  rw [← ps,← loads] at one
  obtain ⟨address,first,firsts⟩ := pointer_run holds one fit
  obtain ⟨i',plus0,wrap0,is'⟩ := Straight.plusSize from_ i (by scalar_tac)
  obtain ⟨small,narrow,smalls⟩ : ∃ u : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i' = ok (.Ok u) ∧ u.val = i'.val := by
    obtain ⟨o,run,fits,-⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i')
    obtain ⟨m,rfl,val⟩ := fits (by scalar_tac)
    exact ⟨m,run,val⟩
  obtain ⟨s,sized,ss⟩ := FrameValue.size_read e
  rw [wide] at ss
  obtain ⟨s,rfl⟩ : ∃ y, s = some y := by cases s with
    | none => simp [Except.toOption] at ss
    | some y => exact ⟨y,rfl⟩
  have ss : s.val = n := by simpa [Except.toOption] using ss
  obtain ⟨p',plus',wrap',ps'⟩ := Straight.plusSize p s (by omega)
  have low : (e &&& 7#u8).val = e.val%16%8 := by
    have : ∀ v : BitVec 8, (v &&& 7#8).toNat = v.toNat%16%8 := by decide
    exact this e.bv
  rw [show q = t.offset+from_.val+p'.val by omega,← low,value_plain (by omega) (base.val+p'.val)] at two
  obtain ⟨length,second,seconds⟩ := pointer_run holds two fit
  refine ⟨⟨address,small,length⟩,?_,firsts,smalls.trans is',by simp only; omega⟩
  unfold fde
  simp only [cie,core.option.Try.branch,bind_ok,bind_tc_ok,bald_eh_frame_read.Record.impl.id_offset,bald_eh_frame_read.Record.impl.offset,plus,wrap,plus0,wrap0,lift,first,
    narrow,core.result.Result.ok,sized,plus',wrap',second,core.option.Option.unwrap_or]

theorem dwarf32 : core.cmp.PartialEq.ne.trait_default bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat .Dwarf32 .Dwarf32 = ok false := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq]

/-- Bald's loop goes through the reference's records. -/
theorem follows {b : ByteArray} {d : Slice Std.U8} {t : Table} {base : Std.U64} {from_ : Std.Usize} (holds : Holds b (t.offset+from_.val) d.val)
    (loads : base.val = t.address+from_.val) (few : from_.val+d.val.length < 2^32) {p q : Nat} {C D : Commons} {rs : List Record} (r : Run b t p C rs q D) :
    ∀ (i : Std.Usize) (cies : alloc.vec.Vec (Std.Usize × Std.U8)) (out : alloc.vec.Vec Fde), t.offset+from_.val+i.val = p → q ≤ t.offset+from_.val+d.val.length →
      Knows (t.offset+from_.val) i.val C cies.val → out.val.length+cies.val.length ≤ i.val →
      ∃ (j : Std.Usize) (cies' : alloc.vec.Vec (Std.Usize × Std.U8)) (out' : alloc.vec.Vec Fde), t.offset+from_.val+j.val = q ∧
        shown out'.val = shown out.val ++ listed rs ∧
        fde_offsets_loop d base from_ cies out ⟨d,i,false,false⟩ = fde_offsets_loop d base from_ cies' out' ⟨d,j,false,false⟩ := by
  have cap := d.property
  induction r with
  | none => intro i cies out at_ _ _ _; exact ⟨i,cies,out,at_,by simp [listed],rfl⟩
  | @some p C f D rs q E sound room one rest ih =>
    intro i cies out at_ fit knows count
    have low := rest.le
    subst at_
    have word := number_word holds i.val (by omega)
    rw [word] at sound low one rest ih
    obtain ⟨e,at_,part,id,step,es,ats,ids,parts⟩ := next_record d i sound.1 sound.2 (by omega)
    have word' := number_word holds (i.val+4) (by omega)
    unfold record at one
    dsimp only at one
    rw [Nat.add_assoc (t.offset+from_.val) i.val 4,word',← ids] at one
    have here : t.offset+from_.val+(i.val+4)+LeFields.word d.val i.val = t.offset+from_.val+e.val := by omega
    rw [here] at one
    rw [show t.offset+from_.val+i.val+4+LeFields.word d.val i.val = t.offset+from_.val+e.val by omega] at ih
    split at one
    next zero =>
      have zero : id = 0#u64 := UScalar.eq_of_val_eq (eq_of_beq zero)
      simp only [CoreLink.bind_ok] at one
      obtain ⟨m,run,x⟩ := one
      cases x
      obtain ⟨s,body,ss⟩ := body_run d (id := id) (by omega) (by omega) ats parts
      have part_holds := holds.part (i.val+8) (LeFields.word d.val i.val-4) (by omega)
      rw [← ss,← Nat.add_assoc] at part_holds
      obtain ⟨c,encoding,cs⟩ := encoding_read part_holds (stop := t.offset+from_.val+e.val) (by rw [ss]; simp; omega) run
      obtain ⟨cies1,push,pushes⟩ := Straight.result (alloc.vec.Vec.push_spec cies (i,c) (by scalar_tac))
      obtain ⟨j,cies',out',js,outs,again⟩ := ih e cies1 out rfl fit (by rw [pushes]; exact knows.more rfl (by omega) cs) (by rw [pushes]; simp; omega)
      refine ⟨j,cies',out',js,by rw [outs]; simp [listed],?_⟩
      rw [← again]
      unfold fde_offsets_loop
      refine LoopRounds.more ?_
      unfold fde_offsets_loop.body
      simp only [step,bind_ok,bind_tc_ok,uncurry,bald_eh_frame_read.Record.impl.format,dwarf32,Bool.false_eq_true,ite_false,bald_eh_frame_read.Record.is_cie,zero,
        decide_true,ite_true]
      rw [← zero]
      simp only [body,encoding,bald_eh_frame_read.Record.impl.offset,push,bind_ok,bind_tc_ok]
    next zero =>
      have other : ¬ id = 0#u64 := fun h => zero (by rw [h]; rfl)
      split at one
      next c found =>
        split at found
        next back =>
          simp only [CoreLink.bind_ok] at one
          obtain ⟨g,run,x⟩ := one
          cases x
          obtain ⟨⟨y,code⟩,mem,place,pointer⟩ := knows.all _ _ found
          simp only at place pointer
          have view : (alloc.vec.Vec.deref cies).val = cies.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
          have place : y.val+id.val = at_.val := by omega
          have cie := cie_found (cies := alloc.vec.Vec.deref cies) (by rw [view]; exact knows.sorted) (by rw [view]; exact mem)
            (r := ⟨i,part,id,.Dwarf32,at_⟩) place
          obtain ⟨r,made,a,o,l⟩ := fde_run (part := part) holds loads few cie pointer ats run (by omega)
          obtain ⟨out1,push,pushes⟩ := Straight.result (alloc.vec.Vec.push_spec out r (by scalar_tac))
          obtain ⟨j,cies',out',js,outs,again⟩ := ih e cies out1 rfl fit (knows.later (by omega)) (by rw [pushes]; simp; omega)
          refine ⟨j,cies',out',js,?_,?_⟩
          · rw [outs,pushes]; simp [listed,shown,a,o,l]; omega
          rw [← again]
          unfold fde_offsets_loop
          refine LoopRounds.more ?_
          unfold fde_offsets_loop.body
          simp only [step,bind_ok,bind_tc_ok,uncurry,bald_eh_frame_read.Record.impl.format,dwarf32,Bool.false_eq_true,ite_false,bald_eh_frame_read.Record.is_cie,other,
            decide_false,made,push]
        next => cases found
      next => cases one

theorem word_zero {l : List Std.U8} {i : Nat} (fit : i+4 ≤ l.length) (zeros : ∀ k, i ≤ k → (h : k < l.length) → l[k].val = 0) : LeFields.word l i = 0 := by
  rw [← number_word (Holds.own l) i fit]
  have own := Holds.own l
  have : ∀ n p, i ≤ p → p+n ≤ l.length → number (LinkBytes.bytes l) (0+p) n = 0 := by
    intro n
    induction n with
    | zero => intro p _ _; simp [number,Relr.Store.read,Relr.value]
    | succ n ih =>
      intro p low fit
      rw [MachoLink.Tables.number_succ,own.same p (by omega),zeros p low (by omega),Nat.add_assoc,ih (p+1) (by omega) (by omega)]
  exact this 4 i (Nat.le_refl _) fit

/-- The loop ends at the end or at zeros. -/
theorem ends_run {d : Slice Std.U8} {base : Std.U64} {from_ : Std.Usize} (cies : alloc.vec.Vec (Std.Usize × Std.U8)) (out : alloc.vec.Vec Fde) :
    ∀ (n : Nat) (i : Std.Usize), d.val.length-i.val = n → (∀ k, i.val ≤ k → (h : k < d.val.length) → d.val[k].val = 0) →
      fde_offsets_loop d base from_ cies out ⟨d,i,false,false⟩ = ok out := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i size zeros
    by_cases more : i.val+4 ≤ d.val.length
    · obtain ⟨e,step,es⟩ := next_zero d i more (word_zero more zeros)
      have again := ih (d.val.length-e.val) (by omega) e rfl fun k l => zeros k (by omega)
      unfold fde_offsets_loop at again ⊢
      refine (LoopRounds.more ?_).trans again
      simp only [fde_offsets_loop.body,step,bind_ok,bind_tc_ok,uncurry]
    · obtain ⟨r,step⟩ := next_end d i (by omega) zeros
      unfold fde_offsets_loop
      refine LoopRounds.last ?_
      simp only [fde_offsets_loop.body,step,bind_ok,bind_tc_ok,uncurry]

/-- If the reference can read a part of the section by itself, then Bald lists the same functions there in the same order. -/
theorem frames_read {b : ByteArray} {d : Slice Std.U8} {t : Table} {base : Std.U64} {from_ : Std.Usize} (holds : Holds b (t.offset+from_.val) d.val)
    (loads : base.val = t.address+from_.val) (few : from_.val+d.val.length < 2^32) {rs : Array Record}
    (run : walk b t (t.offset+from_.val+d.val.length) (t.offset+from_.val) [] #[] = .ok rs) :
    ∃ v, fde_offsets d base from_ = ok v ∧ shown v.val = listed rs.toList := by
  have fit := holds.room
  obtain ⟨rs,q,D,path,rfl,inside,rest⟩ := walk_run (by omega) (by omega) run
  have none_ : (alloc.vec.Vec.new (Std.Usize × Std.U8)).val = [] := by simp [alloc.vec.Vec.new]
  have none' : (alloc.vec.Vec.new Fde).val = [] := by simp [alloc.vec.Vec.new]
  obtain ⟨j,cies,v,js,vs,same⟩ := follows holds loads few path 0#usize (.new _) (.new _) rfl (by omega)
    ⟨fun x c h => by simp at h,by rw [none_]; exact .nil,fun p h => by rw [none_] at h; simp at h⟩ (by rw [none_,none']; exact Nat.zero_le _)
  refine ⟨v,?_,by rw [vs,none']; simp [shown]⟩
  have done := ends_run (d := d) (base := base) (from_ := from_) cies v _ j rfl fun k l h => by
    rcases rest with e | ⟨_,zeros⟩
    · omega
    · rw [← holds.same k h]; exact zeros _ (by omega) (by omega)
  unfold fde_offsets
  exact (Straight.pass rfl _).trans (same.trans done)

#print axioms frames_read
end UnwindFrames
