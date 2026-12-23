import PdbMsfWrite
import Straight
import MsfImage

/-! Copying streams to their pages. Every byte lands on the page that the directory names for it, and no other page changes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf_write MsfImage
namespace MsfCopy
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem splice {α} (l : List α) (k : Nat) (x : List α) (room : k+x.length ≤ l.length) (p : Nat) :
    (l.setSlice! k x)[p]? = if k ≤ p ∧ p < k + x.length then x[p-k]? else l[p]? := by
  have fits : min x.length (l.length-k) = x.length := by omega
  simp only [List.setSlice!,fits,List.take_length]
  have t : (l.take k).length = k := by simp; omega
  split_ifs with h
  · rw [List.append_assoc,List.getElem?_append_right (by omega),t,List.getElem?_append_left (by omega)]
  · by_cases low : p < k
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem cast_val (v : Std.U32) : (UScalar.cast .Usize v : Std.Usize).val = v.val := by
  change (v.bv.setWidth System.Platform.numBits).toNat = v.bv.toNat
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt]
  have : v.bv.toNat < 2^32 := v.bv.isLt
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

private theorem index32 (s : Slice Std.U32) (i : Std.Usize) (p : Std.U32) (h : s.val[i.val]? = some p) : Slice.index_usize s i = ok p := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨x,run,xv⟩ := Straight.result (Slice.index_usize_spec s i lt)
  rw [run,xv]; exact congrArg ok e

/-- The end of a run of adjacent pages. -/
private theorem run_run (blocks : Slice Std.U32) (small : ∀ p ∈ blocks.val, p.val < 2^32 - 1) (first : Nat) (n : Nat) : ∀ e : Std.Usize, blocks.val.length - e.val = n →
    first < e.val → e.val ≤ blocks.val.length →
    (∀ i p q, first ≤ i → i < e.val → blocks.val[first]? = some p → blocks.val[i]? = some q → q.val = p.val + (i - first)) →
    ∃ e', write.copy_stream_loop0_loop0 blocks e = ok e' ∧ first < e'.val ∧ e'.val ≤ blocks.val.length ∧
      ∀ i p q, first ≤ i → i < e'.val → blocks.val[first]? = some p → blocks.val[i]? = some q → q.val = p.val + (i - first) := by
  have len : (Slice.len blocks).val = blocks.val.length := by simp
  induction n with
  | zero =>
    intro e size lt le are
    refine ⟨e,?_,lt,le,are⟩
    have over : ¬ e < Slice.len blocks := by change ¬ e.val < (Slice.len blocks).val; omega
    unfold write.copy_stream_loop0_loop0
    rw [loop.eq_def]
    simp only [write.copy_stream_loop0_loop0.body,over,ite_false,bind_ok]
  | succ n ih =>
    intro e size lt le are
    have more : e < Slice.len blocks := by change e.val < (Slice.len blocks).val; omega
    have bound := blocks.property
    have h1 : blocks.val[e.val]? = some blocks.val[e.val] := List.getElem?_eq_getElem (by omega)
    obtain ⟨m,sub,wsub,mv⟩ := Straight.minusSize e 1#usize (by change 1 ≤ e.val; omega)
    have mv : m.val = e.val - 1 := mv
    have h2 : blocks.val[m.val]? = some blocks.val[m.val] := List.getElem?_eq_getElem (by omega)
    generalize blocks.val[e.val] = a at h1
    generalize blocks.val[m.val] = b at h2
    have bs := small b (List.mem_of_getElem? h2)
    obtain ⟨c,add,wadd,cv⟩ := Straight.plus32 b 1#u32 (by change b.val + 1 ≤ _; scalar_tac)
    have cv : c.val = b.val + 1 := cv
    have r1 := index32 blocks e a h1
    have r2 := index32 blocks m b h2
    by_cases same : a = c
    · obtain ⟨e1,add1,wadd1,ev⟩ := Straight.plusSize e 1#usize (by change e.val + 1 ≤ _; have : blocks.val.length ≤ Std.Usize.max := bound; omega)
      have ev : e1.val = e.val + 1 := ev
      obtain ⟨e',go,is⟩ := ih e1 (by omega) (by omega) (by omega) (by
        intro i p q lo hi hp hq
        by_cases old : i < e.val
        · exact are i p q lo old hp hq
        · obtain rfl : i = e.val := by omega
          rw [h1] at hq
          obtain rfl := Option.some.inj hq
          have := are m.val p b (by omega) (by omega) hp h2
          rw [same,cv,this]; omega)
      have step : write.copy_stream_loop0_loop0.body blocks e = ok (cont e1) := by
        simp only [write.copy_stream_loop0_loop0.body,more,ite_true,r1,sub,wsub,r2,add,wadd,same,add1,wadd1,lift,bind_ok,bind_tc_ok]
      refine ⟨e',?_,is⟩
      unfold write.copy_stream_loop0_loop0 at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · refine ⟨e,?_,lt,le,are⟩
      unfold write.copy_stream_loop0_loop0
      rw [loop.eq_def]
      simp only [write.copy_stream_loop0_loop0.body,more,ite_true,r1,sub,wsub,r2,add,wadd,same,ite_false,lift,bind_ok,bind_tc_ok]

/-- What is so once the first `n` pages are written. -/
structure Placed (out out' stream : List Std.U8) (blocks : List Std.U32) (base size n : Nat) : Prop where
  length : out'.length = out.length
  has : ∀ k p, k < stream.length → k / size < n → blocks[k / size]? = some p → out'[(p.val - base) * size + k % size]? = stream[k]?
  rest : ∀ q, (∀ i p, i < n → blocks[i]? = some p → q / size ≠ p.val - base) → out'[q]? = out[q]?

theorem at_page {size a r : Nat} (lt : r < size) : (a * size + r) / size = a ∧ (a * size + r) % size = r := by
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt]; rfl,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt lt]⟩

/-- A stream goes to its pages, wherever `out` starts in the file. -/
theorem stream_run (out stream : Slice Std.U8) (blocks : Slice Std.U32) (base : Std.U32) (size : Std.Usize) (pos : 0 < size.val) (fits : stream.val.length + size.val ≤ Std.Usize.max)
    (count : blocks.val.length = up stream.val.length size.val) (small : ∀ p ∈ blocks.val, p.val < 2^32 - 1) (once : blocks.val.Nodup)
    (from_ : ∀ p ∈ blocks.val, base.val ≤ p.val) (room : ∀ p ∈ blocks.val, (p.val - base.val + 1) * size.val ≤ out.val.length) :
    ∃ out' : Slice Std.U8, write.copy_stream out stream blocks base size = ok out' ∧ Placed out.val out'.val stream.val blocks.val base.val size.val blocks.val.length := by
  have len : (Slice.len blocks).val = blocks.val.length := by simp
  have slen : (Slice.len stream).val = stream.val.length := by simp
  have obound : out.val.length ≤ Std.Usize.max := out.property
  have sbound : stream.val.length ≤ Std.Usize.max := stream.property
  have bbound : blocks.val.length ≤ Std.Usize.max := blocks.property
  have main : ∀ n (cur : Slice Std.U8) (first : Std.Usize), blocks.val.length - first.val = n → first.val ≤ blocks.val.length →
      Placed out.val cur.val stream.val blocks.val base.val size.val first.val →
      ∃ out' : Slice Std.U8, write.copy_stream_loop0 cur stream blocks base size first = ok out' ∧
        Placed out.val out'.val stream.val blocks.val base.val size.val blocks.val.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro cur first e le done_
    by_cases more : first.val < blocks.val.length
    swap
    · have over : ¬ first < Slice.len blocks := by change ¬ first.val < (Slice.len blocks).val; omega
      refine ⟨cur,?_,by rwa [show blocks.val.length = first.val by omega]⟩
      unfold write.copy_stream_loop0
      rw [loop.eq_def]
      simp only [write.copy_stream_loop0.body,over,ite_false,bind_ok]
    have cl := done_.length
    have go1 : first < Slice.len blocks := by change first.val < (Slice.len blocks).val; omega
    obtain ⟨e0,add0,wadd0,e0v⟩ := Straight.plusSize first 1#usize (by change first.val + 1 ≤ _; omega)
    have e0v : e0.val = first.val + 1 := e0v
    obtain ⟨last,run,lt,hi,are⟩ := run_run blocks small first.val _ e0 rfl (by omega) (by omega) (by
      intro i p q lo hi hp hq
      obtain rfl : i = first.val := by omega
      rw [hp] at hq; obtain rfl := Option.some.inj hq; omega)
    have h1 : blocks.val[first.val]? = some blocks.val[first.val] := List.getElem?_eq_getElem more
    generalize blocks.val[first.val] = p at h1
    have r1 := index32 blocks first p h1
    have low := from_ p (List.mem_of_getElem? h1)
    -- The last page of the run.
    have h2 : blocks.val[last.val-1]? = some blocks.val[last.val-1] := List.getElem?_eq_getElem (by omega)
    generalize blocks.val[last.val-1] = z at h2
    have zv := are (last.val-1) p z (by omega) (by omega) h1 h2
    have zroom := room z (List.mem_of_getElem? h2)
    have top : (p.val - base.val) * size.val + (last.val - first.val) * size.val ≤ out.val.length := by
      rw [← Nat.add_mul]; rwa [show z.val - base.val + 1 = p.val - base.val + (last.val - first.val) by omega] at zroom
    have ceil : blocks.val.length * size.val ≤ stream.val.length + size.val - 1 := by rw [count]; exact Nat.div_mul_le_self _ _
    have starts : first.val * size.val < stream.val.length := by
      have := Nat.mul_le_mul_right size.val (show first.val + 1 ≤ blocks.val.length by omega)
      rw [Nat.add_mul] at this; omega
    have split : last.val * size.val = first.val * size.val + (last.val - first.val) * size.val := by rw [← Nat.add_mul]; congr 1; omega
    have one : size.val ≤ (last.val - first.val) * size.val := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨a,mul1,wmul1,av⟩ := Straight.timesSize first size (by omega)
    -- The end of the run may pass the end of the stream, but only within its last page.
    have wide : last.val * size.val ≤ Std.Usize.max := by
      have := Nat.mul_le_mul_right size.val hi; omega
    obtain ⟨b,mul2,wmul2,bv⟩ := Straight.timesSize last size wide
    have minv : (core.cmp.impls.OrdUsize.min b (Slice.len stream)).val = min b.val stream.val.length := by simp
    obtain ⟨chunk,cut,cv⟩ := Stub.middle stream a (core.cmp.impls.OrdUsize.min b (Slice.len stream)) (by omega) (by omega)
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) stream {start := a, «end» := core.cmp.impls.OrdUsize.min b (Slice.len stream)} = ok chunk := cut
    have clen : chunk.val.length = min (last.val * size.val) stream.val.length - first.val * size.val := by rw [cv,List.length_take,List.length_drop]; omega
    obtain ⟨d,sub,wsub,dv⟩ := Straight.minus32 p base low
    have dv' := (cast_val d).trans dv
    obtain ⟨k,mul3,wmul3,kv⟩ := Straight.timesSize (UScalar.cast .Usize d) size (by rw [dv']; omega)
    rw [dv'] at kv
    have chl : (Slice.len chunk).val = chunk.val.length := by simp
    obtain ⟨m,x,back,r,add,wadd,cutm,copy,put,rv⟩ := LeFields.store cur chunk k (Slice.len chunk) chl.symm (by omega)
    have rs : ∀ q, r.val[q]? = if k.val ≤ q ∧ q < k.val + chunk.val.length then chunk.val[q - k.val]? else cur.val[q]? := fun q => by
      rw [rv]; exact splice _ _ _ (by omega) q
    have step : write.copy_stream_loop0.body stream blocks base size cur first = ok (cont (r,last)) := by
      simp only [write.copy_stream_loop0.body,go1,ite_true,add0,wadd0,run,mul1,wmul1,mul2,wmul2,cut,r1,sub,wsub,mul3,wmul3,add,wadd,cutm,copy,put,lift,uncurry,bind_ok,bind_tc_ok]
    have now : Placed out.val r.val stream.val blocks.val base.val size.val last.val := by
      refine ⟨by rw [rv,List.length_setSlice!]; exact cl,?_,?_⟩
      · intro i q hi_ page hq
        have lo_ : i % size.val < size.val := Nat.mod_lt _ pos
        have whole := Nat.div_add_mod i size.val
        rw [Nat.mul_comm] at whole
        rw [rs]
        by_cases old : i / size.val < first.val
        · have apart : ¬ (k.val ≤ (q.val - base.val) * size.val + i % size.val ∧ (q.val - base.val) * size.val + i % size.val < k.val + chunk.val.length) := by
            rintro ⟨lo,hi⟩
            have quot := (at_page (a := q.val - base.val) lo_).1
            have a1 : p.val - base.val ≤ q.val - base.val := by rw [← quot,Nat.le_div_iff_mul_le pos]; omega
            have a2 : q.val - base.val < p.val - base.val + (last.val - first.val) := by
              rw [← quot,Nat.div_lt_iff_lt_mul pos,Nat.add_mul]; omega
            have qb := from_ q (List.mem_of_getElem? hq)
            -- That page would be in the run too.
            let j := first.val + (q.val - p.val)
            have hj : blocks.val[j]? = some blocks.val[j] := List.getElem?_eq_getElem (by omega)
            have jv := are j p _ (by omega) (by omega) h1 hj
            have : blocks.val[j] = q := UScalar.eq_of_val_eq (by rw [jv]; omega)
            rw [this] at hj
            have := (List.Nodup.getElem?_inj (by omega : i / size.val < blocks.val.length) once).mp (hq.trans hj.symm)
            omega
          rw [ite_eq_right apart]
          exact done_.has i q hi_ old hq
        · have qv := are _ p q (by omega) page h1 hq
          have place : (q.val - base.val) * size.val + i % size.val = k.val + (i - first.val * size.val) := by
            rw [kv,qv,show p.val + (i / size.val - first.val) - base.val = (p.val - base.val) + (i / size.val - first.val) by omega,Nat.add_mul,Nat.sub_mul (i / size.val)]
            have := Nat.mul_le_mul_right size.val (show first.val ≤ i / size.val by omega)
            omega
          have before : i < last.val * size.val := (Nat.div_lt_iff_lt_mul pos).mp page
          have after : first.val * size.val ≤ i := (Nat.le_div_iff_mul_le pos).mp (by omega)
          rw [place,ite_eq_left ⟨by omega,by omega⟩,Nat.add_sub_cancel_left,cv,List.getElem?_take_of_lt (by omega),List.getElem?_drop,av]
          congr 1; omega
      · intro q none_
        rw [rs,ite_eq_right]
        · exact done_.rest q fun i p' lt' h => none_ i p' (by omega) h
        · rintro ⟨lo,hi⟩
          have a1 : p.val - base.val ≤ q / size.val := by rw [Nat.le_div_iff_mul_le pos]; omega
          have a2 : q / size.val < p.val - base.val + (last.val - first.val) := by rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul]; omega
          let j := first.val + (q / size.val - (p.val - base.val))
          have hj : blocks.val[j]? = some blocks.val[j] := List.getElem?_eq_getElem (by omega)
          have jv := are j p _ (by omega) (by omega) h1 hj
          exact none_ j _ (by omega) hj (by rw [jv]; omega)
    obtain ⟨out',go,is⟩ := ih _ (by omega) r last rfl hi now
    refine ⟨out',?_,is⟩
    unfold write.copy_stream_loop0 at go ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact go
  obtain ⟨out',go,is⟩ := main _ out 0#usize rfl (Nat.zero_le _) ⟨rfl,fun _ _ _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩
  exact ⟨out',go,is⟩

/-- Data stays on its pages while others change. -/
theorem Placed.keeps {out out' stream : List Std.U8} {blocks : List Std.U32} {size n : Nat} (h : Placed out out' stream blocks 0 size n) (pos : 0 < size)
    {pages : List Std.U32} {data : List Std.U8} (held : Holds out size pages data) (apart : ∀ p ∈ pages, p ∉ blocks) : Holds out' size pages data := by
  refine ⟨held.count,fun k p lt at_ => ?_⟩
  rw [← held.bytes k p lt at_]
  refine h.rest _ fun i q _ hq e => ?_
  rw [(at_page (Nat.mod_lt k pos)).1] at e
  exact apart p (List.mem_of_getElem? at_) (by rw [UScalar.eq_of_val_eq (show p.val = q.val by omega)]; exact List.mem_of_getElem? hq)

/-- All streams, one after another. -/
theorem streams_run {T : Type} (inst : core.convert.AsRef T (Slice Std.U8)) (data : T → Slice Std.U8) (asked : ∀ x, inst.as_ref x = ok (data x))
    (streams : Slice T) (lists : Slice (alloc.vec.Vec Std.U32)) (size : Std.Usize) (pos : 0 < size.val) (blocks : Nat) (n : Nat) :
    ∀ (i : Nat) (out : Slice Std.U8), streams.val.length - i = n → out.val.length = blocks * size.val → blocks < 2^32 →
      List.Forall₂ (fun x (ps : alloc.vec.Vec Std.U32) => ps.val.length = up (data x).val.length size.val ∧ (data x).val.length + size.val ≤ Std.Usize.max)
        (streams.val.drop i) (lists.val.drop i) →
      (∀ p ∈ ((lists.val.drop i).map (·.val)).flatten, p.val < blocks) → ((lists.val.drop i).map (·.val)).flatten.Nodup →
      ∃ out' : Slice Std.U8, write.copy_streams_loop inst ⟨⟨streams,i⟩,⟨lists,i⟩⟩ out size = ok out' ∧ out'.val.length = out.val.length ∧
        List.Forall₂ (fun x (ps : alloc.vec.Vec Std.U32) => Holds out'.val size.val ps.val (data x).val) (streams.val.drop i) (lists.val.drop i) ∧
        ∀ q, (∀ p ∈ ((lists.val.drop i).map (·.val)).flatten, q / size.val ≠ p.val) → out'.val[q]? = out.val[q]? := by
  induction n with
  | zero =>
    intro i out e whole few each inside once
    have none_ : streams.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [none_] at each ⊢
    have none' := List.forall₂_nil_left_iff.mp each
    rw [none']
    have over : ¬ i < streams.val.length := by omega
    refine ⟨out,?_,rfl,.nil,fun _ _ => rfl⟩
    unfold write.copy_streams_loop
    rw [loop.eq_def]
    simp [write.copy_streams_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,over]
  | succ n ih =>
    intro i out e whole few each inside once
    have lt : i < streams.val.length := by omega
    have len := each.length_eq
    rw [List.length_drop,List.length_drop] at len
    have lt' : i < lists.val.length := by omega
    have next : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter T)
        (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec Std.U32)) ⟨⟨streams,i⟩,⟨lists,i⟩⟩ = ok (some (streams.val[i],lists.val[i]),⟨⟨streams,i+1⟩,⟨lists,i+1⟩⟩) := by
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,lt,lt']; exact ⟨rfl,rfl⟩
    rw [List.drop_eq_getElem_cons lt,List.drop_eq_getElem_cons lt'] at each ⊢
    rw [List.drop_eq_getElem_cons lt'] at inside once
    generalize streams.val[i] = x at next each ⊢
    generalize lists.val[i] = ps at next each inside once ⊢
    obtain ⟨⟨count,fits⟩,each'⟩ := List.forall₂_cons.mp each
    rw [List.map_cons,List.flatten_cons] at inside once
    obtain ⟨once1,once2,apart⟩ := List.nodup_append.mp once
    have same : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨mid,copy,placed⟩ := stream_run out (data x) ps.deref 0#u32 size pos fits (by rw [same]; exact count)
      (fun p m => by have := inside p (List.mem_append_left _ (same ▸ m)); omega) (by rw [same]; exact once1) (fun _ _ => Nat.zero_le _)
      (fun p m => by rw [whole]; exact Nat.mul_le_mul_right _ (inside p (List.mem_append_left _ (same ▸ m))))
    rw [same] at placed
    have placed : Placed out.val mid.val (data x).val ps.val 0 size.val ps.val.length := placed
    have held : Holds mid.val size.val ps.val (data x).val := ⟨count,fun k p hk hp => by
      have := placed.has k p hk (List.getElem?_eq_some_iff.mp hp).1 hp
      rwa [Nat.sub_zero] at this⟩
    obtain ⟨out',go,l2,held2,rest⟩ := ih (i+1) mid (by omega) (by rw [placed.length]; exact whole) few each' (fun p m => inside p (List.mem_append_right _ m)) once2
    have step : write.copy_streams_loop.body inst size ⟨⟨streams,i⟩,⟨lists,i⟩⟩ out = ok (cont (⟨⟨streams,i+1⟩,⟨lists,i+1⟩⟩,mid)) := by
      simp only [write.copy_streams_loop.body,next,asked,copy,uncurry,bind_ok,bind_tc_ok]
    refine ⟨out',?_,l2.trans placed.length,List.forall₂_cons.mpr ⟨⟨count,fun k p hk hp => ?_⟩,held2⟩,fun q none_ => ?_⟩
    · unfold write.copy_streams_loop at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · rw [rest,held.bytes k p hk hp]
      intro q m e
      rw [(at_page (Nat.mod_lt k pos)).1] at e
      exact apart p (List.mem_of_getElem? hp) q m (UScalar.eq_of_val_eq e)
    · rw [List.map_cons,List.flatten_cons] at none_
      rw [rest q fun p m => none_ p (List.mem_append_right _ m)]
      exact placed.rest q fun i p _ hp => by rw [Nat.sub_zero]; exact none_ p (List.mem_append_left _ (List.mem_of_getElem? hp))

/-- A list of 32-bit words after some bytes. -/
private theorem push_run (out : alloc.vec.Vec Std.U8) (v : Std.U32) (room : out.val.length + 4 ≤ Std.Usize.max) :
    ∃ r : alloc.vec.Vec Std.U8, bald_pdb_model.push32 out v = ok r ∧ r.val = out.val ++ num v.val := by
  have bytes : (Array.to_slice (core.num.U32.to_le_bytes v)).val = num v.val := by
    unfold num
    rw [show (⟨BitVec.ofNat 32 v.val⟩ : Std.U32) = v from UScalar.eq_of_val_eq (by change (BitVec.ofNat 32 v.val).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.bv.isLt)]
    rfl
  obtain ⟨r,run,rv⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 out (Array.to_slice (core.num.U32.to_le_bytes v)) (fun _ _ => rfl) (by
    have := congrArg List.length bytes
    rw [num_length] at this
    omega))
  exact ⟨r,by simp only [bald_pdb_model.push32,lift,bind_ok,bind_tc_ok,run],by rw [← bytes]; exact rv⟩

private theorem words_run (body : core.slice.iter.Iter Std.U32 → alloc.vec.Vec Std.U8 → Result (ControlFlow (core.slice.iter.Iter Std.U32 × alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8)))
    (is : ∀ it d, body it d = do
      let (o,it') ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => ok (done d)
      | some v => do let d' ← bald_pdb_model.push32 d v; ok (cont (it',d'))) (s : Slice Std.U32) (n : Nat) :
    ∀ (i : Nat) (d : alloc.vec.Vec Std.U8), s.val.length - i = n → d.val.length + 4 * n ≤ Std.Usize.max →
      ∃ r : alloc.vec.Vec Std.U8, loop (fun (it,d) => body it d) (⟨s,i⟩,d) = ok r ∧ r.val = d.val ++ ((s.val.drop i).map (·.val)).flatMap num := by
  induction n with
  | zero =>
    intro i d e _
    have over : ¬ i < s.val.length := by omega
    refine ⟨d,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    rw [loop.eq_def]
    simp [is,core.slice.iter.IteratorSliceIter.next,over]
  | succ n ih =>
    intro i d e room
    have lt : i < s.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    obtain ⟨d',push,dv⟩ := push_run d s.val[i] (by omega)
    obtain ⟨r,go,rv⟩ := ih (i+1) d' (by omega) (by rw [dv,List.length_append,num_length]; omega)
    have step : body ⟨s,i⟩ d = ok (cont (⟨s,i+1⟩,d')) := by rw [is]; simp only [next,push,uncurry,bind_ok,bind_tc_ok]
    refine ⟨r,?_,?_⟩
    · rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · rw [rv,dv,List.drop_eq_getElem_cons lt,List.map_cons,List.flatMap_cons,List.append_assoc]

private theorem lists_run (lists : Slice (alloc.vec.Vec Std.U32)) (n : Nat) : ∀ (i : Nat) (d : alloc.vec.Vec Std.U8), lists.val.length - i = n →
    d.val.length + 4 * ((lists.val.drop i).map (·.val)).flatten.length ≤ Std.Usize.max →
    ∃ r : alloc.vec.Vec Std.U8, write.encode_directory_loop1 ⟨lists,i⟩ d = ok r ∧ r.val = d.val ++ (((lists.val.drop i).map (·.val)).flatten.map (·.val)).flatMap num := by
  induction n with
  | zero =>
    intro i d e _
    have over : ¬ i < lists.val.length := by omega
    refine ⟨d,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    unfold write.encode_directory_loop1
    rw [loop.eq_def]
    simp [write.encode_directory_loop1.body,core.slice.iter.IteratorSliceIter.next,over]
  | succ n ih =>
    intro i d e room
    have lt : i < lists.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨lists,i⟩ = ok (some lists.val[i],⟨lists,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
    rw [List.drop_eq_getElem_cons lt] at room ⊢
    generalize lists.val[i] = ps at next room ⊢
    rw [List.map_cons,List.flatten_cons,List.length_append] at room
    have same : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨d',go1,dv⟩ := words_run write.encode_directory_loop1_loop0.body (fun _ _ => rfl) ps.deref _ 0 d rfl (by rw [same]; omega)
    rw [List.drop_zero,same] at dv
    obtain ⟨r,go,rv⟩ := ih (i+1) d' (by omega) (by rw [dv,List.length_append,flat_length,List.length_map]; omega)
    have step : write.encode_directory_loop1.body ⟨lists,i⟩ d = ok (cont (⟨lists,i+1⟩,d')) := by
      have go1 : write.encode_directory_loop1_loop0 ⟨ps.deref,0⟩ d = ok d' := go1
      simp only [write.encode_directory_loop1.body,next,uncurry,bind_ok,bind_tc_ok,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,go1]
    refine ⟨r,?_,?_⟩
    · unfold write.encode_directory_loop1 at go ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go
    · rw [rv,dv,List.map_cons,List.flatten_cons,List.map_append,List.flatMap_append,List.append_assoc]

/-- The directory's bytes. -/
theorem directory_run (streams : List (List Std.U8)) (sizes : Slice Std.U32) (lists : Slice (alloc.vec.Vec Std.U32)) (capacity : Std.Usize)
    (are : sizes.val.map (·.val) = streams.map (·.length)) (small : 4 * (words streams (lists.val.map (·.val))).length < 2^32) :
    ∃ r : alloc.vec.Vec Std.U8, write.encode_directory sizes lists capacity = ok r ∧ r.val = (words streams (lists.val.map (·.val))).flatMap num := by
  have max32 : (2:Nat)^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have wl : (words streams (lists.val.map (·.val))).length = 1 + streams.length + (lists.val.map (·.val)).flatten.length := by
    simp only [words,List.length_cons,List.length_append,List.length_map]; omega
  have sl : sizes.val.length = streams.length := by simpa using congrArg List.length are
  have lenv : (UScalar.cast .U32 (Slice.len sizes) : Std.U32).val = streams.length := by
    have : (Slice.len sizes).val = sizes.val.length := by simp
    simp [this,sl]; omega
  obtain ⟨a,r1,av⟩ := push_run (alloc.vec.Vec.with_capacity Std.U8 capacity) (UScalar.cast .U32 (Slice.len sizes)) (by change 0 + 4 ≤ _; omega)
  have av : a.val = num streams.length := by rw [av,lenv]; rfl
  obtain ⟨b,r2,bv⟩ := words_run write.encode_directory_loop0.body (fun _ _ => rfl) sizes _ 0 a rfl (by rw [av,num_length]; omega)
  rw [List.drop_zero,are,av] at bv
  obtain ⟨c,r3,cv⟩ := lists_run lists _ 0 b rfl (by rw [bv,List.length_append,num_length,flat_length,List.length_map,List.drop_zero]; omega)
  rw [List.drop_zero,bv] at cv
  refine ⟨c,?_,?_⟩
  · have r2 : write.encode_directory_loop0 ⟨sizes,0⟩ a = ok b := r2
    simp only [write.encode_directory,lift,bind_ok,bind_tc_ok,r1,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,r2,r3]
  · rw [cv,words,List.flatMap_cons,List.flatMap_append,List.append_assoc]

#print axioms stream_run
#print axioms streams_run
#print axioms directory_run
end MsfCopy
