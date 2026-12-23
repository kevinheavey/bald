import MachoChainRecord

/-! The table of the segments' records. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le record)
open MachoOctets (octets step)
open bald_macho_chain_encoding
namespace MachoChainTable
open MachoChainRecord
set_option linter.unusedSimpArgs false
-- Checked and unchecked translations take different branches.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem deref {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- One segment's record, padded so that the next one is aligned. -/
def info (size format offset : Nat) (starts : List Nat) : List UInt8 :=
  raw ([(4,22+2*starts.length),(2,size),(2,format),(8,offset),(4,0),(2,starts.length)] ++ starts.map (2,·)) ++
    pad (22+2*starts.length)

/-- The records' positions from `at_` on, and the records. -/
def lay (size format : Nat) : Nat → List (Nat × List Nat) → List Nat × List UInt8
  | _, [] => ([],[])
  | at_, (offset,starts) :: r =>
    if starts = [] then (0 :: (lay size format at_ r).1,(lay size format at_ r).2)
    else
      let one := info size format offset starts
      (at_ :: (lay size format (at_+one.length) r).1,one ++ (lay size format (at_+one.length) r).2)

/-- A segment's offset with the starts of its pages. -/
def seen (p : SegmentSpan × alloc.vec.Vec Std.U16) : Nat × List Nat :=
  (p.1.offset.val,p.2.val.map UScalar.val)

theorem lay_length (size format : Nat) : ∀ (r : List (Nat × List Nat)) (at_ : Nat), (lay size format at_ r).1.length = r.length
  | [], _ => rfl
  | (_,starts) :: r, at_ => by
    rw [lay]
    split <;> simp [lay_length size format r]

theorem raw_length (l : List (Nat × Nat)) : (raw l).length = (l.map (·.1)).sum := by
  simp [raw,List.length_flatMap]

theorem info_length (size format offset : Nat) (starts : List Nat) :
    (info size format offset starts).length = 22+2*starts.length + (8-(22+2*starts.length)%8)%8 := by
  have := MachoLink.Tables.many_size 2 starts
  simp only [info,List.length_append,raw_length,List.map_append,List.sum_append,this,pad,List.length_replicate]
  simp

/-- The sum that both kinds of addition give when it is small. -/
theorem sum {a b : Std.Usize} (small : a.val + b.val < 2 ^ 32) :
    (∃ z, a + b = ok z ∧ z.val = a.val + b.val) ∧ (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have big : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def]
    exact Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega)
  constructor
  · obtain ⟨z,h,e⟩ := Straight.result (Std.Usize.add_spec (x := a) (y := b) (by scalar_tac))
    exact ⟨z,h,e⟩
  · rw [Std.Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by omega)]

private theorem walk {size format : Std.U16} {table1 : Std.Usize}
    (segs : Slice SegmentSpan) (pages1 : Slice (alloc.vec.Vec Std.U16)) :
    ∀ (rest : List (SegmentSpan × alloc.vec.Vec Std.U16)) (n : Nat)
      (out records out' records' : Buffer),
      (segs.val.zip pages1.val).drop n = rest → (∀ p ∈ rest, p.2.val.length < 2 ^ 16) →
      records.val.length % 8 = 0 → table1.val + records.val.length + rest.length*131136 < 2 ^ 32 →
      table.segments_table_loop ⟨⟨segs,n⟩,⟨pages1,n⟩⟩ size format out records table1 = ok (out',records') →
      octets out'.val = octets out.val ++
        raw ((lay size.val format.val (table1.val+records.val.length) (rest.map seen)).1.map (4,·)) ∧
      octets records'.val = octets records.val ++
        (lay size.val format.val (table1.val+records.val.length) (rest.map seen)).2
  | [], n, out, records, out', records', h, _, _, _, run => by
    have last : (segs.val.zip pages1.val).length ≤ n := List.drop_eq_nil_iff.mp h
    rw [List.length_zip] at last
    rw [table.segments_table_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.segments_table_loop.body size format table1 ⟨⟨segs,n⟩,⟨pages1,n⟩⟩ out records = _ at turn
    have stop : ∃ i, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter SegmentSpan)
        (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U16)) ⟨⟨segs,n⟩,⟨pages1,n⟩⟩ = ok (none,i) := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      simp only [core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next]
      by_cases a : n < segs.val.length <;> by_cases b : n < pages1.val.length <;> simp [a,b]
      omega
    obtain ⟨i,stop⟩ := stop
    unfold table.segments_table_loop.body at turn
    simp only [stop,bind_ok,uncurry_apply_pair,ok.injEq] at turn
    subst turn
    obtain ⟨rfl,rfl⟩ : out = out' ∧ records = records' := by simpa using run
    simp [raw,lay]
  | x :: rest, n, out, records, out', records', h, few, aligned, bound, run => by
    have less : n < (segs.val.zip pages1.val).length := by
      have := congrArg List.length h
      simp only [List.length_drop,List.length_cons] at this; omega
    rw [List.drop_eq_getElem_cons less,List.cons.injEq,List.getElem_zip] at h
    have both := less
    rw [List.length_zip] at both
    have a : n < segs.val.length := by omega
    have b : n < pages1.val.length := by omega
    have next : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        (core.iter.traits.iterator.IteratorSliceIter SegmentSpan)
        (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U16)) ⟨⟨segs,n⟩,⟨pages1,n⟩⟩ =
          ok (some x,⟨⟨segs,n+1⟩,⟨pages1,n+1⟩⟩) := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      simp [core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next,a,b]
      exact h.1
    rw [table.segments_table_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.segments_table_loop.body size format table1 ⟨⟨segs,n⟩,⟨pages1,n⟩⟩ out records = _ at turn
    unfold table.segments_table_loop.body at turn
    obtain ⟨seg,starts⟩ := x
    simp only [next,bind_ok,uncurry_apply_pair,lift] at turn
    have long := few _ (List.mem_cons_self ..)
    have later : ∀ p ∈ rest, p.2.val.length < 2 ^ 16 := fun p hp => few p (List.mem_cons_of_mem _ hp)
    rw [List.length_cons,Nat.succ_mul] at bound
    have below : table1.val + records.val.length + rest.length*131136 < 2 ^ 32 := Nat.lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) bound
    by_cases none_ : starts.val = []
    · have e : alloc.vec.Vec.is_empty starts = ok true := by simp [alloc.vec.Vec.is_empty,none_]
      simp only [e,bind_ok,ite_true] at turn
      obtain ⟨o,h1,turn⟩ := step turn
      obtain rfl : .cont (⟨⟨segs,n+1⟩,⟨pages1,n+1⟩⟩,o,records) = c := by simpa using turn
      obtain ⟨p,q⟩ := walk segs pages1 rest (n+1) o records out' records' h.2 later aligned below run
      rw [p,q,append32 h1]
      simp [lay,seen,none_,raw]
    · have e : alloc.vec.Vec.is_empty starts = ok false := by simp [alloc.vec.Vec.is_empty,none_]
      simp only [e,bind_ok,Bool.false_eq_true,ite_false] at turn
      have len : (alloc.vec.Vec.len records).val = records.val.length := by simp
      obtain ⟨w,h0,o,h1,m,h2,turn⟩ : ∃ w : Std.U32,
          (table1.val + records.val.length < 2 ^ 32 → w.val = table1.val + records.val.length) ∧
          ∃ o, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (Array.to_slice (core.num.U32.to_le_bytes w)) = ok o ∧
          ∃ m, table.put_segment records size format seg.offset (alloc.vec.Vec.deref starts) = ok m ∧
            ok (.cont (⟨⟨segs,n+1⟩,⟨pages1,n+1⟩⟩,o,m)) = ok c := by
        have fit (small : table1.val + records.val.length < 2 ^ 32) :=
          sum (a := table1) (b := alloc.vec.Vec.len records) (by omega)
        first
          | (obtain ⟨o,h1,turn⟩ := step turn
             obtain ⟨m,h2,turn⟩ := step turn
             refine ⟨_,fun small => ?_,o,h1,m,h2,turn⟩
             rw [UScalar.cast_val_eq,(fit small).2,len]
             exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega))
          | (obtain ⟨w,h0,turn⟩ := step turn
             obtain ⟨o,h1,turn⟩ := step turn
             obtain ⟨m,h2,turn⟩ := step turn
             refine ⟨w,fun small => ?_,o,h1,m,h2,turn⟩
             obtain ⟨z,plus,sum⟩ := (fit small).1
             simp only [plus,bind_ok,ok.injEq] at h0
             rw [← h0,UScalar.cast_val_eq,sum,len]
             exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega))
      obtain rfl : .cont (⟨⟨segs,n+1⟩,⟨pages1,n+1⟩⟩,o,m) = c := by simpa using turn
      have wrote := put_segment (starts := alloc.vec.Vec.deref starts) (by rw [deref]; exact long) h2
      have shown : octets m.val = octets records.val ++ info size.val format.val seg.offset.val (starts.val.map UScalar.val) := by
        have : pad (records.val.length + 22 + 2*starts.val.length) = pad (22 + 2*starts.val.length) := by
          unfold pad; congr 1; omega
        simp only [deref] at wrote
        rw [wrote,this]
        simp [info,List.map_map,Function.comp_def]
      have grown : m.val.length = records.val.length +
          (info size.val format.val seg.offset.val (starts.val.map UScalar.val)).length := by
        simpa using congrArg List.length shown
      have even : (info size.val format.val seg.offset.val (starts.val.map UScalar.val)).length % 8 = 0 := by
        rw [info_length]; omega
      have short : (info size.val format.val seg.offset.val (starts.val.map UScalar.val)).length ≤ 131136 := by
        rw [info_length,List.length_map]; simp only at long; omega
      obtain ⟨p,q⟩ := walk segs pages1 rest (n+1) o m out' records' h.2 later (by omega) (by omega) run
      have place := h0 (by omega)
      have some_ : starts.val.map UScalar.val ≠ [] := by simpa using none_
      have open_ : lay size.val format.val (table1.val+records.val.length) (((seg,starts) :: rest).map seen) =
          ((table1.val+records.val.length) :: (lay size.val format.val (table1.val+m.val.length) (rest.map seen)).1,
            info size.val format.val seg.offset.val (starts.val.map UScalar.val) ++
              (lay size.val format.val (table1.val+m.val.length) (rest.map seen)).2) := by
        rw [List.map_cons,show seen (seg,starts) = (seg.offset.val,starts.val.map UScalar.val) from rfl,lay,
          ite_eq_right some_,grown]
        simp only [Nat.add_assoc]
      rw [p,q,append32 h1,shown,open_,place]
      simp [raw]

private theorem wide {n : Std.Usize} (few : n.val < 2 ^ 29) :
    (∃ w z, 4#usize * n = ok w ∧ 4#usize + w = ok z ∧ z.val = 4 + 4*n.val) ∧
    (Std.Usize.wrapping_add 4#usize (Std.Usize.wrapping_mul 4#usize n)).val = 4 + 4*n.val := by
  have big : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def]
    exact Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega)
  have four : (4#usize : Std.Usize).val = 4 := rfl
  constructor
  · obtain ⟨w,h1,e1⟩ := Straight.result (Std.Usize.mul_spec (x := 4#usize) (y := n) (by scalar_tac))
    obtain ⟨z,h2,e2⟩ := Straight.result (Std.Usize.add_spec (x := 4#usize) (y := w) (by scalar_tac))
    exact ⟨w,z,h1,h2,by rw [e2,e1,four]⟩
  · have a : 4*n.val < UScalar.size .Usize := by omega
    have b : 4+4*n.val < UScalar.size .Usize := by omega
    rw [Std.Usize.wrapping_add_val_eq,Std.Usize.wrapping_mul_val_eq,four,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

/-- Room for the count and the positions, up to the first record. -/
def width (n : Nat) : Nat := 8*((4+4*n+7)/8)

/-- The count, the positions and the records of all segments. -/
def starts (size format : Nat) (l : List (Nat × List Nat)) : List UInt8 :=
  raw ((4,l.length) :: (lay size format (width l.length) l).1.map (4,·)) ++
    List.replicate (width l.length-(4+4*l.length)) 0 ++ (lay size format (width l.length) l).2

theorem segments_table {size format : Std.U16} {segs : Slice SegmentSpan}
    {pages1 : Slice (alloc.vec.Vec Std.U16)} {out : Buffer} (each : segs.val.length = pages1.val.length)
    (many : segs.val.length ≤ 2 ^ 13) (few : ∀ p ∈ pages1.val, p.val.length < 2 ^ 16)
    (run : table.segments_table size format segs pages1 = ok out) :
    octets out.val = starts size.val format.val ((segs.val.zip pages1.val).map seen) := by
  have same : ((segs.val.zip pages1.val).map seen).length = segs.val.length := by simp [each]
  rw [starts,same]
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have none_ : (alloc.vec.Vec.new Std.U8).val = [] := rfl
  have count : (Slice.len segs).val = segs.val.length := by simp
  obtain ⟨⟨w,z,times,plus,checked⟩,unchecked⟩ := wide (n := Slice.len segs) (by omega)
  rw [count] at checked unchecked
  unfold table.segments_table at run
  simp only [lift,bind_ok,times,plus] at run
  obtain ⟨t,h1,run⟩ := step run
  obtain ⟨o1,h2,run⟩ := step run
  have iter : core.slice.Slice.iter segs = ok ⟨segs,0⟩ := rfl
  have zipped : core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter SegmentSpan)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (alloc.vec.Vec Std.U16)) ⟨segs,0⟩ pages1 =
        ok ⟨⟨segs,0⟩,⟨pages1,0⟩⟩ := by
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default
    rw [show (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (alloc.vec.Vec Std.U16)).into_iter pages1 =
      ok ⟨pages1,0⟩ from rfl,bind_ok]
  rw [iter,bind_ok,zipped,bind_ok] at run
  obtain ⟨⟨o2,records⟩,h3,run⟩ := step run
  obtain ⟨o3,h4,h5⟩ := step run
  have at_ : t.val = width segs.val.length := by
    rw [next_multiple h1,eight,UScalar.roundUp]
    simp only [checked,unchecked,width]
    omega
  obtain ⟨o3',run',is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 o2 t 0#u8 rfl)
  rw [h4] at run'
  obtain rfl : o3 = o3' := by simpa using run'
  have all := append h5
  have total : o3.val.length = t.val := by rw [is]; simp
  obtain ⟨p,q⟩ := walk segs pages1 _ 0 o1 (alloc.vec.Vec.new Std.U8) o2 records rfl
    (fun p hp => few _ (List.of_mem_zip hp).2) (by rw [none_]; rfl) (by
      rw [none_,List.length_nil,at_,List.drop_zero,List.length_zip]; unfold width; omega) h3
  have cast_ : (UScalar.cast .U32 (Slice.len segs)).val = segs.val.length := by
    rw [UScalar.cast_val_eq,count]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)
  rw [none_,List.length_nil,Nat.add_zero,at_] at p q
  rw [append32 h2,none_,cast_] at p
  have front : o2.val.length = 4+4*segs.val.length := by
    have := congrArg List.length p
    simp only [octets,List.length_map,List.length_append,MachoLink.Tables.le_length,raw_length,List.map_nil,
      List.length_nil,List.map_map] at this
    rw [this,show ((fun x : Nat × Nat => x.1) ∘ fun x : Nat => (4,x)) = fun _ => 4 from rfl]
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,lay_length,List.length_map,List.drop_zero,List.length_zip,each]
    omega
  rw [all]
  simp only [octets,deref,List.map_append] at p q ⊢
  rw [is,List.resize,at_,List.take_of_length_le (by rw [front]; unfold width; omega),front]
  simp only [ge_iff_le,Nat.zero_le,ite_true,List.map_append,List.map_replicate,p]
  simp only [List.map_nil,List.nil_append,List.drop_zero] at q
  simp only [raw,List.map_nil,List.nil_append,List.drop_zero,List.flatMap_cons,List.append_assoc]
  exact congrArg _ (congrArg _ (congrArg _ q))

#print axioms segments_table

end MachoChainTable
