import ParLaws
import LeFields
import EhFrameHdr
import LinkReferenceUnwind

/-! The bytes of a whole `.eh_frame_hdr`, however its rows are divided among threads. -/
open Aeneas Aeneas.Std Result ControlFlow bald_par bald_eh_frame_hdr
namespace FrameHeader
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- `x` as an offset from `base`, in 32 bits. -/
def low (x base : Std.U64) : Std.U32 := UScalar.cast .U32 (core.num.U64.wrapping_sub x base)

/-- A signed 32-bit offset from `base` leads to `x`. -/
def Near (x base : Std.U64) : Prop := -2^31 ≤ (core.num.U64.wrapping_sub x base).bv.toInt ∧
  (core.num.U64.wrapping_sub x base).bv.toInt < 2^31

abbrev octets (v : Std.U32) : List Std.U8 := (LeFields.bytes v).val

def row (base : Std.U64) (r : Std.U64 × Std.U64) : List Std.U8 := octets (low r.1 base) ++ octets (low r.2 base)

@[simp] theorem octets_length (v : Std.U32) : (octets v).length = 4 := LeFields.bytes_length v

@[simp] theorem row_length (base : Std.U64) (r : Std.U64 × Std.U64) : (row base r).length = 8 := by simp [row]

theorem rows_length (base : Std.U64) (rs : List (Std.U64 × Std.U64)) : (rs.flatMap (row base)).length = 8*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih,row_length,List.length_cons]; omega

theorem word_near (x base : Std.U64) (h : Near x base) :
    word false (core.num.U64.wrapping_sub x base) = ok (some (low x base)) := by
  unfold Near at h
  unfold low
  generalize core.num.U64.wrapping_sub x base = d at h ⊢
  have hi : (UScalar.hcast .I64 d : Std.I64).val = d.bv.toInt := by
    change (d.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq]
  have fits : -2^31 ≤ (UScalar.hcast .I64 d : Std.I64).val ∧ (UScalar.hcast .I64 d : Std.I64).val < 2^31 := by
    rw [hi]; exact ⟨h.1,h.2⟩
  simp only [word,Bool.false_eq_true,ite_false,lift,bind_ok,bald_binary_write.signed32,
    core.convert.num.TryFromI32I64.try_from]
  rw [dite_eq_left fits]
  simp only [bind_ok,bind_tc_ok,core.result.Result.ok,core.option.Option.map,
    bald_binary_write.signed32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once]
  refine congrArg (fun v => ok (some v)) ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
  change (BitVec.ofInt 32 (UScalar.hcast .I64 d : Std.I64).val).signExtend 32 = d.bv.setWidth 32
  rw [hi,BitVec.signExtend_eq]
  apply BitVec.eq_of_toNat_eq
  have := d.bv.isLt
  rw [BitVec.toNat_ofInt,BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_cond]
  change d.bv.toNat < 2^64 at this
  change (Int.toNat ((if 2*d.bv.toNat < 2^64 then (d.bv.toNat : Int) else (d.bv.toNat : Int)-((2^64 : Nat) : Int)) % ((2^32 : Nat) : Int))) = _
  split <;> omega

/-- Storing past `front` leaves it alone. -/
theorem set_after (front rest : List Std.U8) (v : Std.U32) (room : 4 ≤ rest.length) :
    LeFields.set (front ++ rest) front.length v = front ++ octets v ++ rest.drop 4 := by
  rw [LeFields.split _ _ _ (by simp; omega)]
  simp [List.drop_append]

theorem put_little (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val+4 ≤ out.val.length) :
    ∃ r, put false out k v = ok r ∧ r.val = LeFields.set out.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,rfl,is⟩ := LeFields.put out k v room
  refine ⟨_,?_,is⟩
  simp only [put,lift,bind_ok,Bool.false_eq_true,ite_false,add,wadd,cut]
  exact Straight.pass copy _

/-- One run of rows fills exactly its part of the table. -/
theorem run_written (out : Slice Std.U8) (table : Slice (Std.U64 × Std.U64)) (base : Std.U64)
    (size : out.val.length = 8*table.val.length) (near : ∀ r ∈ table.val, Near r.1 base ∧ Near r.2 base) :
    ∃ r, rows false false out table base = ok (.Ok (),r) ∧ r.val = table.val.flatMap (row base) := by
  have top := out.property
  have fine : rows false false out table base ⦃ r => r.1 = .Ok () ∧ r.2.val = table.val.flatMap (row base) ⦄ := by
    unfold rows rows_loop
    apply loop.spec_decr_nat (fun s => table.val.length-s.2.val) (fun s => s.2.val ≤ table.val.length ∧
      s.1.val = (table.val.take s.2.val).flatMap (row base) ++ out.val.drop (8*s.2.val))
    · rintro ⟨o,k⟩ ⟨le,is⟩
      simp only at le is ⊢
      by_cases more : k.val < table.val.length
      · have got : Slice.index_usize table k = ok table.val[k.val] := by
          simp [Slice.index_usize,more]
        have grown := List.take_succ_eq_append_getElem more
        obtain ⟨n1,n2⟩ := near _ (List.getElem_mem more)
        generalize table.val[k.val] = r at got grown n1 n2
        obtain ⟨code,record⟩ := r
        have len : o.val.length = 8*table.val.length := by
          rw [is,List.length_append,rows_length]; simp; omega
        obtain ⟨p,mul,wmul,pis⟩ := Straight.timesSize k 8#usize (by change k.val*8 ≤ _; omega)
        change p.val = k.val*8 at pis
        obtain ⟨q,add,wadd,qis⟩ := Straight.plusSize p 4#usize (by change _+4 ≤ _; omega)
        change q.val = p.val+4 at qis
        obtain ⟨j,succ,wsucc,jis⟩ := Straight.plusSize k 1#usize (by change _+1 ≤ _; omega)
        change j.val = k.val+1 at jis
        obtain ⟨o1,run1,is1⟩ := put_little o p (low code base) (by omega)
        have len1 : o1.val.length = o.val.length := by rw [is1,LeFields.set_length]
        obtain ⟨o2,run2,is2⟩ := put_little o1 q (low record base) (by omega)
        have step : rows_loop.body false false table base o k = ok (cont (o2,j)) := by
          simp only [rows_loop.body]
          rw [ite_eq_left (show k < Slice.len table by simpa using more)]
          simp only [got,bind_ok,lift,mul,wmul,add,wadd,succ,wsucc]
          refine (Straight.pass (word_near code base n1) _).trans ?_
          refine (Straight.pass (word_near record base n2) _).trans ?_
          exact (Straight.pass run1 _).trans (Straight.pass run2 _)
        rw [step,WP.spec_ok]
        change (j.val ≤ table.val.length ∧ o2.val = (table.val.take j.val).flatMap (row base) ++ out.val.drop (8*j.val)) ∧
          table.val.length-j.val < table.val.length-k.val
        have front : ((table.val.take k.val).flatMap (row base)).length = p.val := by rw [rows_length]; simp; omega
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [is2,is1,is]
        have rest : (out.val.drop (8*k.val)).length ≥ 8 := by simp; omega
        rw [← front,set_after _ _ _ (by omega)]
        have front2 : q.val = ((table.val.take k.val).flatMap (row base) ++ octets (low code base)).length := by
          simp only [List.length_append,front,octets_length]; omega
        rw [front2,set_after _ _ _ (by simp at rest ⊢; omega)]
        rw [show 8*j.val = 8*k.val+(4+4) by omega,jis,grown,List.flatMap_append]
        simp only [List.flatMap_cons,List.flatMap_nil,row,List.append_nil,List.append_assoc,List.drop_drop,Nat.add_assoc]
      · simp only [rows_loop.body]
        rw [ite_eq_right (show ¬ k < Slice.len table by simpa using more)]
        have : k.val = table.val.length := by omega
        simp only [WP.spec_ok,is,this,true_and]
        simp [← size]
    · simp
  obtain ⟨⟨a,r⟩,run,rfl,is⟩ := Straight.result fine
  exact ⟨r,run,is⟩

/-- The header as one list of bytes. -/
def header (base frames : Std.U64) (count : Std.U32) (table : List (Std.U64 × Std.U64)) : List Std.U8 :=
  [1#u8,0x1b#u8,3#u8,0x3b#u8] ++ octets (low frames (core.num.U64.wrapping_add base 4#u64)) ++ octets count ++
    table.flatMap (row base)

private theorem run_size : RUN.val = 4096 := by unfold RUN; rfl

private theorem lead_size : LEAD.val = 12 := by unfold LEAD; rfl

/-- What the runs hold together. -/
private theorem gathered (base : Std.U64) : ∀ (os : List (Slice Std.U8)) (ts : List (Slice (Std.U64 × Std.U64)))
    (ys : List (core.result.Result Unit Far × Slice Std.U8)), os.length = ts.length →
    List.Forall₂ (fun (x : Slice Std.U8 × Slice (Std.U64 × Std.U64)) y =>
      y.1 = .Ok () ∧ y.2.val = x.2.val.flatMap (row base) ∧ y.2.val.length = x.1.val.length) (os.zip ts) ys →
    (∀ y ∈ ys, y.1 = .Ok ()) ∧ (ys.map (·.2)).map (·.val.length) = os.map (·.val.length) ∧
      ((ys.map (·.2)).map (·.val)).flatten = (ts.map (·.val)).flatten.flatMap (row base)
  | [], [], _, _, .nil => by simp
  | o :: os, t :: ts, _, len, .cons ⟨a,b,c⟩ rest => by
    obtain ⟨p,q,r⟩ := gathered base os ts _ (by simpa using len) rest
    refine ⟨by simpa [a] using p,by simpa [c] using q,?_⟩
    simp only [List.map_cons,List.flatten_cons,List.flatMap_append,r,b]

/-- The rows that all threads write together. -/
theorem table_written (par : Par) (out : Slice Std.U8) (table : Slice (Std.U64 × Std.U64)) (base : Std.U64) (n : Std.Usize)
    (width : n.val = 8*4096) (size : out.val.length = 8*table.val.length)
    (near : ∀ r ∈ table.val, Near r.1 base ∧ Near r.2 base) :
    ∃ after : rayon.slice.chunks.ChunksMut Std.U8,
      rayon.iter.ParallelIterator.try_for_each.default
        (rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair
          (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
          (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64)))
        (write.closure.Insts.CoreOpsFunctionFnTuplePairMut3SliceU8Shared4SlicePairU64U64ResultTupleFar false false)
        (core.result.Result.Insts.RayonIterPrivateTryTResultNeverE Unit Far) ⟨⟨par,out,n⟩,⟨par,table,RUN⟩⟩ base =
          ok (.Ok (),⟨after,⟨par,table,RUN⟩⟩) ∧ after.slice.val = table.val.flatMap (row base) := by
  have pos : 0 < n.val := by omega
  have pos' : 0 < RUN.val := by rw [run_size]; decide
  have count : (pieces n.val out).length = (pieces RUN.val table).length := by
    simp only [ParLaws.pieces_length,run_size,width]; omega
  have each_run : ∀ p ∈ (pieces n.val out).zip (pieces RUN.val table), ∃ y, rows false false p.1 p.2 base = ok y ∧
      (y.1 = .Ok () ∧ y.2.val = p.2.val.flatMap (row base) ∧ y.2.val.length = p.1.val.length) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hi
    rw [List.getElem_zip]
    have a := ParLaws.pieces_get n.val out i (by omega)
    have b := ParLaws.pieces_get RUN.val table i (by omega)
    have sizes : (pieces n.val out)[i].val.length = 8*(pieces RUN.val table)[i].val.length := by
      rw [a,b]; simp only [List.length_take,List.length_drop,run_size,width,size]; omega
    obtain ⟨r,run,is⟩ := run_written (pieces n.val out)[i] (pieces RUN.val table)[i] base sizes (by
      intro r hr
      rw [b] at hr
      exact near r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))
    exact ⟨_,run,rfl,is,by rw [is,rows_length,sizes]⟩
  obtain ⟨ys,run,all⟩ := ParLaws.each_ok (fun p : Slice Std.U8 × Slice (Std.U64 × Std.U64) => rows false false p.1 p.2 base)
    _ _ each_run
  obtain ⟨fine,lens,whole⟩ := gathered base _ _ _ count all
  obtain ⟨after,put,is⟩ := ParLaws.lends_chunks_mut par out n pos (ys.map (·.2)) lens
  refine ⟨after,?_,by rw [is,whole,ParLaws.pieces_flatten _ pos']⟩
  refine ParLaws.try_for_each_ok (lends := inferInstance)
    (inst := rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
      (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64)))
    (fn := write.closure.Insts.CoreOpsFunctionFnTuplePairMut3SliceU8Shared4SlicePairU64U64ResultTupleFar false false)
    (stops := core.result.Result.Insts.RayonIterPrivateTryTResultNeverE Unit Far) base
    (ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64))
      (ParLaws.gives_chunks_mut par out n) (ParLaws.gives_chunks par table RUN)) run
    (fun y h => by rw [fine y h]; rfl) ?_
  change Std.bind (Lends.put _ _) _ = _
  rw [put]; simp

/-- The threads that write the rows of the header, each in its part of `out`. -/
abbrev threads (par : Par) (out : Slice Std.U8) (n : Std.Usize) (table : Slice (Std.U64 × Std.U64)) (base : Std.U64) :=
  rayon.iter.ParallelIterator.try_for_each.default
    (rayon.iter.zip.Zip.Insts.RayonIterParallelIteratorPair
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
      (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64)))
    (write.closure.Insts.CoreOpsFunctionFnTuplePairMut3SliceU8Shared4SlicePairU64U64ResultTupleFar false false)
    (core.result.Result.Insts.RayonIterPrivateTryTResultNeverE Unit Far) ⟨⟨par,out,n⟩,⟨par,table,RUN⟩⟩ base

/-- What `write` does before the threads start. -/
theorem prepared (par : Par) (out : Slice Std.U8) (base frames : Std.U64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (size : out.val.length = 12+8*table.val.length) (back : Near frames (core.num.U64.wrapping_add base 4#u64)) :
    ∃ (s : Slice Std.U8) (restore : Slice Std.U8 → Slice Std.U8) (n : Std.Usize), n.val = 8*4096 ∧ s.val.length = 8*table.val.length ∧
      write false false par out base frames table count = (threads par s n table base >>= fun x => ok (x.1,restore x.2.a.slice)) ∧
      ∀ s' : Slice Std.U8, s'.val.length = s.val.length → (restore s').val = [1#u8,0x1b#u8,3#u8,0x3b#u8] ++
        octets (low frames (core.num.U64.wrapping_add base 4#u64)) ++ octets count ++ s'.val := by
  have top := out.property
  have near0 := word_near _ _ back
  have update (o : Slice Std.U8) (i : Std.Usize) (v : Std.U8) (h : i.val < o.val.length) :
      ∃ r, Slice.update o i v = ok r ∧ r.val = o.val.set i.val v := by
    exact ⟨_,by simp [Slice.update,h]; rfl,by simp⟩
  -- The first twelve bytes.
  obtain ⟨o1,run1,is1⟩ := update out 0#usize 1#u8 (by change 0 < _; omega)
  obtain ⟨o2,run2,is2⟩ := update o1 1#usize 27#u8 (by rw [is1,List.length_set]; change 1 < _; omega)
  obtain ⟨o3,run3,is3⟩ := update o2 2#usize 3#u8 (by rw [is2,is1]; simp only [List.length_set]; change 2 < _; omega)
  obtain ⟨o4,run4,is4⟩ := update o3 3#usize 59#u8 (by rw [is3,is2,is1]; simp only [List.length_set]; change 3 < _; omega)
  have four : o4.val = [1#u8,0x1b#u8,3#u8,0x3b#u8] ++ out.val.drop 4 := by
    rw [is4,is3,is2,is1]
    match h : out.val with
    | a :: b :: c :: d :: l => rfl
    | [] | [_] | [_,_] | [_,_,_] => exfalso; rw [h] at size; simp only [List.length_cons,List.length_nil] at size; omega
  obtain ⟨o5,run5,is5⟩ := put_little o4 4#usize (low frames (core.num.U64.wrapping_add base 4#u64)) (by
    rw [four]; simp; omega)
  obtain ⟨o6,run6,is6⟩ := put_little o5 8#usize count (by
    rw [is5,LeFields.set_length,four]; simp; omega)
  have twelve : o6.val = [1#u8,0x1b#u8,3#u8,0x3b#u8] ++ octets (low frames (core.num.U64.wrapping_add base 4#u64)) ++
      octets count ++ out.val.drop 12 := by
    have five := set_after [1#u8,0x1b#u8,3#u8,0x3b#u8] (out.val.drop 4) (low frames (core.num.U64.wrapping_add base 4#u64))
      (by simp; omega)
    rw [← four] at five
    change o5.val = LeFields.set o4.val 4 _ at is5
    change LeFields.set o4.val 4 _ = _ at five
    rw [five] at is5
    have six := set_after ([1#u8,0x1b#u8,3#u8,0x3b#u8] ++ octets (low frames (core.num.U64.wrapping_add base 4#u64)))
      ((out.val.drop 4).drop 4) count (by simp; omega)
    rw [← is5] at six
    change o6.val = LeFields.set o5.val 8 _ at is6
    have eight : ([1#u8,0x1b#u8,3#u8,0x3b#u8] ++ octets (low frames (core.num.U64.wrapping_add base 4#u64))).length = 8 := by simp
    rw [eight] at six
    rw [is6,six,List.drop_drop,List.drop_drop]
  have start : LEAD.val = 12 := lead_size
  have length : o6.val.length = out.val.length := by rw [twelve]; simp; omega
  obtain ⟨⟨s,restore⟩,cut,sv,_,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨LEAD⟩ o6
      (by change LEAD.val ≤ o6.val.length; omega))
  change s.val = o6.val.drop LEAD.val at sv
  change ∀ s' : Slice Std.U8, (restore s').val = o6.val.setSlice! LEAD.val s'.val at put
  have front : ([1#u8,0x1b#u8,3#u8,0x3b#u8] ++ octets (low frames (core.num.U64.wrapping_add base 4#u64)) ++
    octets count).length = 12 := by simp
  have rest : s.val = out.val.drop 12 := by
    rw [sv,start,twelve,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append]
  obtain ⟨n,mul,wmul,width⟩ := Straight.timesSize 8#usize RUN (by
    rw [run_size]
    change 32768 ≤ _
    simp only [Std.Usize.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp only [Std.Usize.numBits_eq,h] <;> omega)
  rw [run_size] at width
  change n.val = 8*4096 at width
  refine ⟨s,restore,n,width,by rw [rest]; simp; omega,?_,fun s' same => ?_⟩
  · unfold write
    simp only [lift,bind_ok]
    refine (Straight.pass near0 _).trans ?_
    refine (Straight.pass run1 _).trans ?_
    refine (Straight.pass run2 _).trans ?_
    refine (Straight.pass run3 _).trans ?_
    refine (Straight.pass run4 _).trans ?_
    refine (Straight.pass run5 _).trans ?_
    refine (Straight.pass run6 _).trans ?_
    refine (Straight.pass (x := (s,restore)) cut _).trans ?_
    simp only [mul,wmul,bind_ok]
    refine (Straight.pass (ParLaws.chunks_mut_ok par s (n := n) (by omega)) _).trans ?_
    refine (Straight.pass (ParLaws.chunks_ok par table (n := RUN) (by rw [run_size]; decide)) _).trans ?_
    obtain ⟨_,zipped⟩ := ParLaws.zip_ok (out := inferInstance)
      (z := (⟨par,table,RUN⟩ : rayon.slice.chunks.Chunks (Std.U64 × Std.U64)))
      (into := .Blanket (rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice (Std.U64 × Std.U64)))
      (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U8)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice (Std.U64 × Std.U64))
      (fun _ => ⟨par,table,RUN⟩) (ParLaws.gives_chunks_mut par s n) fun _ => rfl
    refine (Straight.pass zipped _).trans ?_
    rfl
  · rw [put,start,twelve]
    rw [← front,show ∀ a b c : List Std.U8, b.length = c.length → (a ++ b).setSlice! a.length c = a ++ c by
      intro a b c h
      simp [List.setSlice!,h]]
    rw [same,rest,front]

/-- For addresses in reach the header holds the version, the encodings, the distance to `.eh_frame`,
the number of rows and the rows in their order, however the work is divided. -/
theorem written (par : Par) (out : Slice Std.U8) (base frames : Std.U64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (size : out.val.length = 12+8*table.val.length) (back : Near frames (core.num.U64.wrapping_add base 4#u64))
    (near : ∀ r ∈ table.val, Near r.1 base ∧ Near r.2 base) :
    ∃ r, write false false par out base frames table count = ok (.Ok (),r) ∧ r.val = header base frames count table.val := by
  obtain ⟨s,restore,n,width,len,run,put⟩ := prepared par out base frames table count size back
  obtain ⟨after,all,is⟩ := table_written par s table base n width len near
  refine ⟨restore after.slice,run.trans ((Straight.pass all _).trans rfl),?_⟩
  rw [put _ (by rw [is,rows_length,len]),is]; rfl

/-- An offset that the reference accepts is in reach, and both encode it alike. -/
theorem agrees (x base : Std.U64) (v : Nat) (h : LinkReference.Frames.relative x.val base.val = .ok v) :
    Near x base ∧ (low x base).val = v := by
  have reach : -2147483648 ≤ (x.val : Int)-base.val ∧ (x.val : Int)-base.val < 2147483648 := by
    by_contra c
    simp only [LinkReference.Frames.relative] at h
    have : (decide (-2147483648 ≤ (x.val : Int)-base.val) && decide ((x.val : Int)-base.val < 2147483648)) = false := by
      simpa using c
    rw [this] at h
    cases h
  have is : v = (((x.val : Int)-base.val) % 4294967296).toNat := by
    simp only [LinkReference.Frames.relative] at h
    have : (decide (-2147483648 ≤ (x.val : Int)-base.val) && decide ((x.val : Int)-base.val < 2147483648)) = true := by
      simpa using reach
    rw [this] at h
    cases h
    rfl
  have hx : x.val < 2^64 := x.bv.isLt
  have hb : base.val < 2^64 := base.bv.isLt
  have diff : (core.num.U64.wrapping_sub x base).bv.toNat = (2^64-base.val+x.val) % 2^64 := by
    change (x.bv-base.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  have signed : (core.num.U64.wrapping_sub x base).bv.toInt = (x.val : Int)-base.val := by
    rw [BitVec.toInt_eq_toNat_cond,diff]
    split <;> omega
  refine ⟨⟨by rw [signed]; omega,by rw [signed]; omega⟩,?_⟩
  change ((core.num.U64.wrapping_sub x base).bv.setWidth 32).toNat = v
  rw [BitVec.toNat_setWidth,diff,is]
  omega

/-- Four-byte words of concatenated bytes. -/
theorem word_at (front back : List Std.U8) (v : Std.U32) (k : Nat) (h : front.length = k) :
    LeFields.word (front ++ octets v ++ back) k = v.val := by
  subst h
  rw [LeFields.word,List.append_assoc,List.drop_left,List.take_left' (octets_length v),LeFields.bytes_value]

/-- Every cell of the reference's header holds the reference's value. `table` is the reference's index. -/
theorem refers (par : Par) (out : Slice Std.U8) (base frames : Std.U64) (table : Slice (Std.U64 × Std.U64)) (count : Std.U32)
    (size : out.val.length = 12+8*table.val.length) (rows_ : count.val = table.val.length) (low_ : base.val+4 < 2^64)
    (back : Nat) (toFrames : LinkReference.Frames.relative frames.val (base.val+4) = .ok back)
    (keys ptrs : Nat → Nat)
    (near : ∀ i, (h : i < table.val.length) → LinkReference.Frames.relative table.val[i].1.val base.val = .ok (keys i) ∧
      LinkReference.Frames.relative table.val[i].2.val base.val = .ok (ptrs i)) :
    ∃ r, write false false par out base frames table count = ok (.Ok (),r) ∧ r.val.length = out.val.length ∧
      LeFields.word r.val 0 = 0x3b031b01 ∧ LeFields.word r.val 4 = back ∧ LeFields.word r.val 8 = table.val.length ∧
      ∀ i, i < table.val.length → LeFields.word r.val (12+8*i) = keys i ∧ LeFields.word r.val (16+8*i) = ptrs i := by
  have shift : (core.num.U64.wrapping_add base 4#u64).val = base.val+4 := by
    change (base.val+4) % 2^64 = _
    exact Nat.mod_eq_of_lt low_
  obtain ⟨nearBack,isBack⟩ := agrees frames (core.num.U64.wrapping_add base 4#u64) back (by rw [shift]; exact toFrames)
  obtain ⟨r,run,is⟩ := written par out base frames table count size nearBack (by
    intro x hx
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem hx
    exact ⟨(agrees _ _ _ (near i h).1).1,(agrees _ _ _ (near i h).2).1⟩)
  refine ⟨r,run,by rw [is,header]; simp [rows_length]; omega,?_,?_,?_,?_⟩
  · rw [is]
    change Stub.unsigned [1#u8,0x1b#u8,3#u8,0x3b#u8] = _
    decide
  · rw [is,header,← isBack,List.append_assoc,List.append_assoc,← List.append_assoc]
    exact word_at [1#u8,0x1b#u8,3#u8,0x3b#u8] _ _ 4 rfl
  · rw [is,header,← rows_]
    exact word_at _ _ _ 8 (by simp)
  · intro i h
    have split : table.val = table.val.take i ++ table.val[i] :: table.val.drop (i+1) := by simp
    have at_ := near i h
    rw [is,header]
    have cells : table.val.flatMap (row base) = (table.val.take i).flatMap (row base) ++
        (row base table.val[i] ++ (table.val.drop (i+1)).flatMap (row base)) := by
      conv_lhs => rw [split]
      rw [List.flatMap_append,List.flatMap_cons]
    rw [cells,row]
    have len : ((table.val.take i).flatMap (row base)).length = 8*i := by rw [rows_length]; simp; omega
    constructor
    · rw [← (agrees _ _ _ at_.1).2]
      simp only [← List.append_assoc]
      rw [List.append_assoc _ (octets (low table.val[i].2 base))]
      exact word_at _ _ _ _ (by simp [len]; omega)
    · rw [← (agrees _ _ _ at_.2).2]
      simp only [← List.append_assoc]
      exact word_at _ _ _ _ (by simp [len]; omega)

#print axioms written
#print axioms refers
end FrameHeader
