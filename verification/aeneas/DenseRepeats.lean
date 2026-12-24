import ScanRepeats
import BitMemory
import LoopRun
/-! The first pass over the slots of a file. It drops repeats among neighbours, and then all others with one bit for each symbol if the symbols are close together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
set_option linter.unusedSimpArgs false
namespace ScanRepeats
open FirstUses KeepFirst BitMemory
open bald_got_key (GotEntry GotTarget)

deriving instance DecidableEq for bald_input_types.SectionRelocationId
deriving instance DecidableEq for bald_got_key.GotTarget
deriving instance DecidableEq for bald_got_key.GotEntry

variable {F : Type} {inst : core.ops.function.Fn F GotEntry (Option Std.Usize)} {f : F}

/-- The numbers of the entries. Two entries with one number are equal. -/
structure Numbers (inst : core.ops.function.Fn F GotEntry (Option Std.Usize)) (f : F) (number : GotEntry → Option Std.Usize) : Prop where
  call : ∀ e, inst.call f e = ok (number e)
  one : ∀ {a b s}, number a = some s → number b = some s → a = b

/-- The bits hold the kept entries, by their distance from `first`. -/
def Marked (f : F) (number : GotEntry → Option Std.Usize) (first : Std.Usize) (words : Nat) (m : got_demands.classified.closure_1 F) (seen : List GotEntry) : Prop :=
  m.1 = f ∧ m.2.1 = first ∧ m.2.2.val.length = words ∧
    ∀ e s, number e = some s → first.val ≤ s.val → (bit m.2.2.val (s.val-first.val) = true ↔ e ∈ seen)

/-- An entry with a number between these. -/
def Between (number : GotEntry → Option Std.Usize) (first : Std.Usize) (words : Nat) (e : GotEntry) : Prop :=
  ∃ s, number e = some s ∧ first.val ≤ s.val ∧ s.val - first.val < 64*words

theorem marked {number : GotEntry → Option Std.Usize} (h : Numbers inst f number) (first : Std.Usize) (words : Nat) :
    Remembers (got_demands.classified.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4GotEntryBool inst) (Between number first words) (Marked f number first words) where
  call m seen e known now := by
    obtain ⟨t,i,v⟩ := m
    obtain ⟨rfl,rfl,size,holds⟩ := now
    obtain ⟨s,is,low,high⟩ := known
    simp only at size holds low high
    obtain ⟨d,sub,sub',vd⟩ := Straight.minusSize s i low
    have at_ : d.val/64 < v.val.length := by omega
    obtain ⟨q,div,vq⟩ := UScalar.div_spec d (y := 64#usize) (by decide)
    obtain ⟨r,rem,vr⟩ := Straight.result (UScalar.rem_spec d (y := 64#usize) (by decide))
    have vq : q.val = d.val/64 := vq
    have vr : r.val = d.val%64 := vr
    have here : v.val[q.val]? = some v.val[d.val/64] := by rw [vq]; exact List.getElem?_eq_getElem at_
    have small : r.val < 64 := by rw [vr]; exact Nat.mod_lt _ (by decide)
    let w := v.val[d.val/64]
    have get : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v q = ok (w,v.set q) := by
      obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v q (by rw [vq]; exact at_))
      rw [alloc.vec.Vec.index_mut_slice_index,run]
      simp only [w,vq]
    refine ⟨(t,i,v.set q (w ||| ⟨BitVec.twoPow 64 r.val⟩)),?_,rfl,rfl,by simpa using size,?_⟩
    · simp only [core.ops.function.FnMut.dropBack,got_demands.classified.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4GotEntryBool.call_mut,
        h.call,is,core.option.Option.expect,Result.ofOption,sub,sub',div,rem,get,shifted r small,wrapped r small,lift,bind_ok,uncurry]
      have : (w &&& (⟨BitVec.twoPow 64 r.val⟩ : Std.U64) = 0#u64) ↔ e ∉ seen := by
        rw [tested w r.val small,← holds e s is low,← vd]
        unfold bit
        rw [← vq,here,vr]
        simp [w]
      simp only [this]
      exact bind_ok _ _
    · intro a n num low'
      change i.val ≤ n.val at low'
      have old := holds a n num low'
      have := marks (v := v.val) (k := d.val) (w := w) (by rw [← vq]; exact here) (n.val-i.val)
      rw [vr]
      simp only [alloc.vec.Vec.set_val_eq,vq]
      rw [this,Bool.or_eq_true,old,decide_eq_true_eq]
      have same : n.val - i.val = d.val ↔ a = e := by
        rw [vd]
        constructor
        · intro x
          exact h.one num (is.trans (congrArg some (UScalar.eq_of_val_eq (by omega))))
        · rintro rfl
          rw [is] at num; cases num; rfl
      rw [same]
      by_cases old : e ∈ seen
      · simp only [old,ite_true]
        exact ⟨fun x => x.elim id (· ▸ old),.inl⟩
      · simp only [old,ite_false,List.mem_cons]
        exact or_comm

/-- What the pass knows before entry `k`: the entries in front of `written` stand for all that it has read. -/
structure Read (number : GotEntry → Option Std.Usize) (all : List GotEntry) (k : Nat)
    (s : core.ops.range.Range Std.Usize × alloc.vec.Vec GotEntry × Std.Usize × Std.Usize × Std.Usize × Std.Usize × Bool) : Prop where
  at_ : s.1.start.val = k
  stop : s.1.end.val = all.length
  size : s.2.1.val.length = all.length
  behind : s.2.2.2.2.2.1.val ≤ k
  inside : k ≤ all.length
  rest : s.2.1.val.drop k = all.drop k
  same : Same (s.2.1.val.take s.2.2.2.2.2.1.val ++ all.drop k) all
  between : ∀ e ∈ s.2.1.val.take s.2.2.2.2.2.1.val, ∃ n, number e = some n ∧ s.2.2.1.val ≤ n.val ∧ n.val ≤ s.2.2.2.1.val
  previous : 0 < s.2.2.2.2.2.1.val → ∃ e, s.2.1.val[s.2.2.2.2.2.1.val-1]? = some e ∧ number e = some s.2.2.2.2.1

private theorem min_val (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  split <;> rename_i h <;> simp at h ⊢ <;> omega

private theorem max_val (a b : Std.Usize) : (core.cmp.impls.OrdUsize.max a b).val = max a.val b.val := by
  unfold core.cmp.impls.OrdUsize.max
  split <;> rename_i h <;> simp at h ⊢ <;> omega

/-- One more entry is written behind the others. -/
theorem Read.write {number : GotEntry → Option Std.Usize} {all : List GotEntry} {k : Nat} {items : alloc.vec.Vec GotEntry}
    {i j first last previous w w' s first' last' : Std.Usize} {stop : Std.Usize} {m m' : Bool} {e : GotEntry}
    (now : Read number all k (⟨i,stop⟩,items,first,last,previous,w,m)) (lt : k < all.length) (e_ : all[k] = e) (num : number e = some s)
    (j_ : j.val = k+1) (w_ : w'.val = w.val+1) (lo : first'.val = min first.val s.val) (hi : last'.val = max last.val s.val) :
    Read number all (k+1) (⟨j,stop⟩,items.set w e,first',last',s,w',m') := by
  obtain ⟨at_,stop_,size,behind,inside,rest,same,between,prev⟩ := now
  simp only at at_ stop_ size behind rest same between prev
  have room : w.val < items.val.length := by omega
  have front : (items.set w e).val.take w'.val = items.val.take w.val ++ [e] := by
    rw [alloc.vec.Vec.set_val_eq,w_,List.take_set,List.take_add_one,List.getElem?_eq_getElem room]
    rw [List.set_append_right _ _ (by simp)]
    simp [Nat.min_eq_left (Nat.le_of_lt room)]
  refine ⟨j_,stop_,by simpa using size,by simp only; omega,by omega,?_,?_,?_,?_⟩
  · simp only [alloc.vec.Vec.set_val_eq]
    rw [List.drop_set_of_lt (by omega),← List.drop_drop,rest,List.drop_drop]
  · simp only [front,List.append_assoc,List.singleton_append]
    rw [List.drop_eq_getElem_cons lt,e_] at same
    exact same
  · simp only [front]
    intro a mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨n,x,y,z⟩ := between a mem
      exact ⟨n,x,by omega,by omega⟩
    · obtain rfl := List.mem_singleton.1 mem
      exact ⟨s,num,by omega,by omega⟩
  · intro _
    refine ⟨e,?_,num⟩
    simp only [alloc.vec.Vec.set_val_eq,w_,Nat.add_sub_cancel]
    exact List.getElem?_set_self room

private theorem moves (copy : core.marker.Copy GotEntry) (items : alloc.vec.Vec GotEntry) (i w : Std.Usize) (h : w.val ≤ i.val) (k : i.val ≤ items.val.length) :
    ∃ s, core.slice.Slice.copy_within (core.ops.range.BoundsRangeFrom Std.Usize) copy items.slice {start := i} w = ok s ∧
      s.val = items.val.setSlice! w.val (items.val.drop i.val) := by
  have fits : i.val ≤ items.slice.val.length ∧ w.val + (items.slice.val.length - i.val) ≤ items.slice.val.length := by
    change i.val ≤ items.val.length ∧ w.val + (items.val.length - i.val) ≤ items.val.length; omega
  refine ⟨Slice.from (items.slice.val.setSlice! w.val (items.slice.val.drop i.val)) (by simp),?_,by simp [alloc.vec.Vec.val]⟩
  simp only [core.slice.Slice.copy_within,core.ops.range.BoundsRangeFrom.start_bound,
    core.ops.range.BoundsRangeFrom.end_bound,bind_ok,fits,and_self,ite_true]

private theorem put (items : alloc.vec.Vec GotEntry) (w : Std.Usize) (h : w.val < items.val.length) :
    ∃ e, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GotEntry) items w = ok (e,items.set w) := by
  obtain ⟨⟨e,_⟩,run,_,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec items w h)
  exact ⟨e,by rw [alloc.vec.Vec.index_mut_slice_index,run]⟩

/-- The pass over a list keeps its members and their order of first use. -/
theorem classified_same {number : GotEntry → Option Std.Usize} (h : Numbers inst f number) (v : alloc.vec.Vec GotEntry)
    (few : 2*v.val.length ≤ Std.Usize.max) : ∃ b w, got_demands.classified inst v f = ok (b,w) ∧ Same w.val v.val := by
  suffices h : ∃ r : Bool × alloc.vec.Vec GotEntry, got_demands.classified inst v f = ok r ∧ Same r.2.val v.val from h.elim fun r x => ⟨r.1,r.2,x⟩
  unfold got_demands.classified got_demands.classified_loop
  refine LoopRun.run _ v.val.length (Read number v.val) (fun r : Bool × alloc.vec.Vec GotEntry => Same r.2.val v.val) ?_ 0
    (⟨0#usize,v.len⟩,v,core.num.Usize.MAX,0#usize,0#usize,0#usize,true) ⟨rfl,rfl,rfl,Nat.le_refl _,Nat.zero_le _,rfl,by simpa using Same.refl _,by simp,by simp⟩
  rintro k ⟨⟨i,stop⟩,items,first,last,previous,w,m⟩ now
  have ⟨at_,stop_,size,behind,inside,rest,same,between,prev⟩ := now
  simp only at at_ stop_ size behind rest same between prev
  by_cases more : k < v.val.length
  · obtain ⟨j,j_,next⟩ := LoopRounds.number i stop (by omega)
    have here : items.val[i.val]? = some v.val[k] := by
      have := congrArg (·[0]?) rest
      simpa [at_,List.getElem?_drop,List.getElem?_eq_getElem more] using this
    have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice GotEntry) items i = ok v.val[k] := by
      obtain ⟨x,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec items i (by show i.val < items.val.length; omega))
      rw [alloc.vec.Vec.index_slice_index,run]
      rw [List.getElem?_eq_getElem (by omega)] at here
      exact congrArg ok (is.trans (by simpa using here))
    cases num : number v.val[k] with
    | none =>
      right
      let moved : List GotEntry := items.val.setSlice! w.val (items.val.drop i.val)
      have kept : moved.take (w.val+(v.val.length-k)) = items.val.take w.val ++ v.val.drop k := by
        have whole : List.take (v.val.length-k) (List.drop k v.val) = List.drop k v.val := List.take_of_length_le (by simp)
        have part : min (v.val.length-k) (v.val.length-w.val) = v.val.length-k := by omega
        simp only [moved,at_]
        rw [rest]
        unfold List.setSlice!
        rw [← size,List.take_append_of_le_length (by simp; omega),List.take_append,List.length_take,Nat.min_eq_left (by omega),List.take_take]
        simp [size,part,whole]
      obtain ⟨a,plus,plus',va⟩ := Straight.plusSize w v.len (by change w.val + v.val.length ≤ _; omega)
      have va : a.val = w.val+v.val.length := va
      obtain ⟨b,minus,minus',vb⟩ := Straight.minusSize a i (by omega)
      obtain ⟨u,copied,vu⟩ := moves bald_got_key.GotEntry.Insts.CoreMarkerCopy items i w (by omega) (by omega)
      obtain ⟨z,cut,vz⟩ := Straight.result (alloc.vec.Vec.truncate_spec (⟨u⟩ : alloc.vec.Vec GotEntry) b)
      refine ⟨(false,z),?_,?_⟩
      · simp only [got_demands.classified_loop.body,next,read,h.call,num,bind_ok,uncurry,lift,alloc.vec.Vec.deref_mut,copied,plus,plus',minus,minus',cut]
      · show Same z.val v.val
        have : (⟨u⟩ : alloc.vec.Vec GotEntry).val = moved := vu
        rw [vz,this,show b.val = w.val+(v.val.length-k) by omega,kept]
        exact same
    | some s =>
      left
      have sl := min_val first s
      have sh := max_val last s
      by_cases old : w ≠ 0#usize ∧ s = previous
      · obtain ⟨zero,rfl⟩ := old
        have pos : 0 < w.val := Nat.pos_of_ne_zero fun e => zero (UScalar.eq_of_val_eq e)
        refine ⟨(⟨j,stop⟩,items,core.cmp.impls.OrdUsize.min first s,core.cmp.impls.OrdUsize.max last s,s,w,m && decide (s ≥ last)),?_,more,?_⟩
        · simp only [got_demands.classified_loop.body,next,read,h.call,num,bind_ok,uncurry,lift,zero,ite_false,bne_self_eq_false,Bool.false_eq_true]
        · obtain ⟨e,last_,num'⟩ := prev pos
          have twin : e = v.val[k] := h.one num' num
          have front : items.val.take w.val = items.val.take (w.val-1) ++ [e] := by
            have := List.take_add_one (l := items.val) (i := w.val-1)
            rw [show w.val-1+1 = w.val by omega,last_] at this
            simpa using this
          refine ⟨by simp only [j_,at_],stop_,size,by simp only; omega,by omega,?_,?_,?_,fun _ => ⟨e,last_,num'⟩⟩
          · simp only
            rw [← List.drop_drop,rest,List.drop_drop]
          · simp only
            refine Same.trans ?_ same
            rw [List.drop_eq_getElem_cons more,← twin,front,List.append_assoc,List.append_assoc]
            exact (same_repeat e _ _).symm
          · intro a mem
            obtain ⟨n,x,y,z⟩ := between a mem
            exact ⟨n,x,by simp only; omega,by simp only; omega⟩
      · obtain ⟨w',plus,plus',vw⟩ := Straight.plusSize w 1#usize (by change w.val + 1 ≤ _; omega)
        obtain ⟨x,slot⟩ := put items w (by omega)
        refine ⟨(⟨j,stop⟩,items.set w v.val[k],core.cmp.impls.OrdUsize.min first s,core.cmp.impls.OrdUsize.max last s,s,w',m && decide (s ≥ last)),?_,more,
          now.write more rfl num (by omega) vw sl sh⟩
        by_cases zero : w = 0#usize
        · simp only [got_demands.classified_loop.body,next,read,h.call,num,bind_ok,uncurry,lift,zero,ite_true]
          rw [zero] at slot plus plus'
          simp only [slot,plus,plus',lift,bind_ok]
          rfl
        · have ne : (s != previous) = true := by simpa using fun e => old ⟨zero,e⟩
          simp only [got_demands.classified_loop.body,next,read,h.call,num,bind_ok,uncurry,lift,zero,ite_false,ne,ite_true,slot,plus,plus']
  · right
    have over : ¬i.val < stop.val := by omega
    have done_ : k = v.val.length := by omega
    obtain ⟨z,cut,vz⟩ := Straight.result (alloc.vec.Vec.truncate_spec items w)
    have good : Same z.val v.val := by
      rw [vz]; simpa [done_] using same
    have finish_ := LoopRounds.noNumber i stop over
    cases m with
    | true => exact ⟨(true,z),by simp only [got_demands.classified_loop.body,finish_,bind_ok,uncurry,cut,ite_true],good⟩
    | false =>
      have sub := Usize.checked_sub_bv_spec last first
      cases gap : Usize.checked_sub last first with
      | none =>
        exact ⟨(false,z),by simp only [got_demands.classified_loop.body,finish_,bind_ok,uncurry,cut,Bool.false_eq_true,ite_false,lift,gap,
          core.option.Option.and_then],good⟩
      | some d =>
        rw [gap] at sub
        obtain ⟨low,vd,_⟩ := sub
        have add := Usize.checked_add_bv_spec d 1#usize
        cases wide : Usize.checked_add d 1#usize with
        | none =>
          exact ⟨(false,z),by simp only [got_demands.classified_loop.body,finish_,bind_ok,uncurry,cut,Bool.false_eq_true,ite_false,lift,gap,
            core.option.Option.and_then,got_demands.classified.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,wide],good⟩
        | some span =>
          rw [wide] at add
          obtain ⟨_,vs,_⟩ := add
          have vs : span.val = d.val+1 := vs
          by_cases far : span > Usize.saturating_mul v.len 4#usize
          · exact ⟨(false,z),by simp only [got_demands.classified_loop.body,finish_,bind_ok,uncurry,cut,Bool.false_eq_true,ite_false,lift,gap,
              core.option.Option.and_then,got_demands.classified.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,wide,far,ite_true],good⟩
          · obtain ⟨n,ceil,up,_⟩ : ∃ n : Std.Usize, core.num.Usize.div_ceil span 64#usize = ok n ∧ span.val ≤ n.val*(64#usize : Std.Usize).val ∧
                n.val*(64#usize : Std.Usize).val < span.val+(64#usize : Std.Usize).val := Straight.result (UScalar.div_ceil.spec_bounds span 64#usize (by decide))
            have up : span.val ≤ n.val*64 := up
            obtain ⟨seen,make,blank,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 n rfl)
            obtain ⟨r,keep,is⟩ := vector (marked h first n.val) z (f,first,seen) (fun e mem => by
                rw [vz] at mem
                obtain ⟨a,x,y,b⟩ := between e mem
                exact ⟨a,x,y,by omega⟩)
              ⟨rfl,rfl,by simp [blank],fun e s _ _ => by simp only [blank,empty]; simp⟩
            refine ⟨(true,r),?_,(is ▸ same_firsts z.val).trans good⟩
            simp only [got_demands.classified_loop.body,finish_,bind_ok,uncurry,cut,Bool.false_eq_true,ite_false,lift,gap,
              core.option.Option.and_then,got_demands.classified.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,wide,far,ceil,make,keep]

#print axioms classified_same
end ScanRepeats
