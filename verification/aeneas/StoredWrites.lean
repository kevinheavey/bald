import AloneWrites

/-! A patch cuts the writes that meet no other into pieces and stores them on every core. Then it stores the others in their order.
The file has the bytes of all writes one after the other. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_elf
open core.iter.traits.iterator
open PartialLoop (Gives)
open AnyOrder (Apart Covers Cut)
open AloneWrites (Write plain)
namespace StoredWrites
set_option linter.unusedSimpArgs false

private theorem zipped {A B I J : Type} {it : Iterator I A} {jt : Iterator J B} {i j xs ys} (all : it.Yields i xs) :
    jt.Yields j ys → xs.length = ys.length →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt).Yields ⟨i,j⟩ (xs.zip ys) := by
  induction all generalizing j ys with
  | @nil s t stop =>
    intro _ _
    exact .nil (t := ⟨t,j⟩) (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,stop])
  | cons step _ ih =>
    intro other count
    cases other with
    | nil _ => simp at count
    | cons next rest =>
      exact .cons (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,next])
        (ih rest (by simpa using count))

/-- The chunks of `rest`, numbered from `n` on: chunk `k` starts `k` widths after the first. -/
private theorem chunked {T : Type} (width : Std.Usize) (pos : 0 < width.val) (rest : Slice T) (n : Std.Usize)
    (few : n.val + rest.val.length ≤ Std.Usize.max) : ∃ ps : List (Std.Usize × Slice T),
      (IteratorEnumerate (IteratorChunks T)).Yields ⟨⟨rest,width,pos⟩,n⟩ ps ∧
      (∀ p ∈ ps, ∃ k, p.1.val = n.val + k ∧ k * width.val < rest.val.length ∧ p.2.val = (rest.val.drop (k * width.val)).take width.val) ∧
      ∀ k, k * width.val < rest.val.length → ∃ p ∈ ps, p.1.val = n.val + k := by
  generalize e : rest.val.length = size at few ⊢
  induction size using Nat.strongRecOn generalizing rest n with
  | _ size ih =>
    by_cases empty : rest.val = []
    · refine ⟨[],.nil (t := ⟨⟨rest,width,pos⟩,n⟩) ?_,by simp,?_⟩
      · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorChunks.next,empty]
      · intro k h; rw [empty] at e; simp at e; omega
    · have some_ := List.length_pos_of_ne_nil empty
      obtain ⟨m,add,-,next⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
      have next : m.val = n.val + 1 := next
      obtain ⟨⟨o,⟨left,w,q⟩⟩,step,s,rfl,cut,after,same,_,less⟩ := Straight.result
        (core.slice.iter.IteratorChunks.next.spec ⟨rest,width,pos⟩ empty)
      dsimp only at cut after same less
      subst same
      have l : left.val.length = size - w.val := by rw [after,List.length_drop,e]
      obtain ⟨ps,yields,are,all_⟩ := ih left.val.length (by omega) left m rfl (by omega)
      refine ⟨(n,s) :: ps,.cons (t := ⟨⟨left,w,pos⟩,m⟩) ?_ yields,?_,?_⟩
      · change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]
      · intro p mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨0,rfl,by omega,by simpa using cut⟩
        · obtain ⟨k,a,b,c⟩ := are p mem
          refine ⟨k + 1,by omega,by rw [Nat.succ_mul]; omega,?_⟩
          rw [c,after,List.drop_drop,Nat.succ_mul,Nat.add_comm]
      · intro k h
        cases k with
        | zero => exact ⟨_,List.mem_cons_self,rfl⟩
        | succ k =>
          obtain ⟨p,mem,a⟩ := all_ k (by rw [Nat.succ_mul] at h; omega)
          exact ⟨p,List.mem_cons_of_mem _ mem,by omega⟩

private theorem width : ∃ p, PIECE = ok p ∧ p.val = 2^21 := by
  have bits : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 := System.Platform.numBits_eq
  refine ⟨_,by unfold PIECE; exact Straight.shl 2#usize 20#i32 ⟨by decide,by
    change 20 < System.Platform.numBits; omega⟩,?_⟩
  change ((2#usize : Std.Usize).bv <<< 20).toNat = _
  have two : (2#usize : Std.Usize).bv.toNat = 2 := rfl
  rw [BitVec.toNat_shiftLeft,two]
  change (2 <<< 20) % 2 ^ System.Platform.numBits = _
  rcases bits with h | h <;> rw [h] <;> rfl

private theorem offset (start : Std.U64) (n : Std.Usize) (fit : start.val + n.val * 2^21 ≤ Std.Usize.max) :
    ∃ z, piece_offset start n = ok z ∧ z.val = start.val + n.val * 2^21 := by
  obtain ⟨p,is,size⟩ := width
  obtain ⟨m,mul,wrapped,val⟩ := Straight.timesSize n p (by rw [size]; omega)
  have val : m.val = n.val * 2^21 := by rw [← size]; exact val
  have big : Std.Usize.max < 2^64 := by
    have : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by simp [Std.Usize.max,Std.Usize.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [this,h] <;> omega
  have wide : (UScalar.cast .U64 m).val = m.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega)
  have top : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,Std.U64.numBits]
  obtain ⟨z,add,sum,at_⟩ := Straight.plus64 start (UScalar.cast .U64 m) (by omega)
  refine ⟨z,by unfold piece_offset; simp only [is,mul,wrapped,add,sum,lift,bind_ok,bind_tc_ok],?_⟩
  have at_ : z.val = start.val + (UScalar.cast .U64 m).val := at_
  omega

abbrev Piece := Std.U64 × Slice Std.U8
def plainly (p : Piece) : AnyOrder.W Std.U8 := (p.1.val,p.2.val)

/-- `ps` is the write `w`, cut every `size` bytes. -/
private def Pieces (size : Nat) (w : Write) (ps : List Piece) : Prop :=
  (∀ p ∈ ps, ∃ k, k * size < w.2.val.length ∧ plainly p = (w.1.val + k * size,(w.2.val.drop (k * size)).take size)) ∧
    ∀ k, k * size < w.2.val.length → ∃ p ∈ ps, plainly p = (w.1.val + k * size,(w.2.val.drop (k * size)).take size)

private theorem collected {α I : Type} {it : Iterator I α} {i : I} {xs : List α} (yields : it.Yields i xs) :
    Gives (Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec α) i) fun v => v.val = xs := by
  intro v h
  by_cases bound : xs.length ≤ Std.Usize.max
  · obtain ⟨w,run,is⟩ := yields.collect bound
    rw [YieldLoop.same_value (h.symm.trans run)]; exact is
  · simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,
      yields.contents,List.reverse_nil,List.nil_append,bound,↓reduceDIte] at h
    simp at h

/-- The vector that `pieces` returns holds the pieces of each marked write. -/
private theorem pieces_cut (writes : Slice Write) (marks : Slice Bool) (same : marks.val.length = writes.val.length)
    (few : ∀ w ∈ writes.val, w.1.val + w.2.val.length ≤ Std.Usize.max) : Gives (pieces writes marks) fun out =>
      ∃ size, 0 < size ∧ ∃ pss, List.Forall₂ (Pieces size) (((writes.val.zip marks.val).filter (·.2)).map (·.1)) pss ∧ out.val = pss.flatten := by
  have both := zipped (Iterator.Yields.ofSlice writes 0) (Iterator.Yields.ofSlice marks 0) (by simp [same])
  have kept := both.filter pieces.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairShared1PairU64VecU8Shared2BoolBool () (·.2) fun _ _ => rfl
  have alone := kept.map pieces.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared1PairU64VecU8Shared2BoolShared3PairU64VecU8 () (·.1) fun _ _ => rfl
  simp only [List.drop_zero] at alone
  obtain ⟨pss,are,flat⟩ := YieldLoop.flatMap
    (into := core.iter.traits.collect.IntoIterator.Blanket (IteratorMap (IteratorEnumerate (IteratorChunks Std.U8))
      pieces.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6SliceU8PairU64Shared7SliceU8))
    (fn := pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1PairU64VecU8MapEnumerateChunks2U8closure) (Pieces (2^21)) () alone (by
      intro w m
      obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
      have fit := few v.1 (List.of_mem_zip (List.mem_filter.mp n).1).1
      generalize v.1 = w at fit
      obtain ⟨p,is,size⟩ := width
      have view : (alloc.vec.Vec.deref w.2).val = w.2.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
      obtain ⟨ps,yields,each,all_⟩ := chunked p (by omega) (alloc.vec.Vec.deref w.2) 0#usize (by rw [view]; show 0 + _ ≤ _; omega)
      rw [view,size] at each all_
      let g (q : Std.Usize × Slice Std.U8) : Piece := (⟨BitVec.ofNat 64 (w.1.val + q.1.val * 2^21)⟩,q.2)
      have zero : (0#usize).val = 0 := rfl
      have call : ∀ q ∈ ps, piece_offset w.1 q.1 = ok (g q).1 ∧ (g q).1.val = w.1.val + q.1.val * 2^21 := by
        intro q m
        obtain ⟨k,num,lt,_⟩ := each q m
        obtain ⟨z,run,val⟩ := offset w.1 q.1 (by rw [num,zero,Nat.zero_add]; omega)
        have : z = (g q).1 := by
          apply UScalar.eq_of_val_eq
          rw [val]
          show _ = (BitVec.ofNat 64 _).toNat
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by rw [← val]; exact z.bv.isLt)]
        exact ⟨this ▸ run,this ▸ val⟩
      refine ⟨_,_,ps.map g,?_,rfl,yields.map _ w.1 g (fun q m => ?_),?_,?_⟩
      · rcases w with ⟨start,bytes⟩
        change pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1PairU64VecU8MapEnumerateChunks2U8closure.call_mut () (start,bytes) = _
        unfold pieces.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1PairU64VecU8MapEnumerateChunks2U8closure.call_mut
        simp only [is,bind_ok,core.slice.Slice.chunks,show 0 < p.val by omega,↓reduceDIte,Iterator.enumerate.trait_default,
          Iterator.enumerate.default,Iterator.map.default]
        rfl
      · change pieces.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6SliceU8PairU64Shared7SliceU8.call_mut w.1 q = _
        unfold pieces.closure_2.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared6SliceU8PairU64Shared7SliceU8.call_mut
        have run := (call q m).1
        obtain ⟨n,piece⟩ := q
        exact Straight.pass run _
      · intro q m
        obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
        obtain ⟨k,num,lt,cut⟩ := each q n
        refine ⟨k,lt,Prod.ext ?_ cut⟩
        show (g q).1.val = _
        rw [(call q n).2,num,zero,Nat.zero_add]
      · intro k lt
        obtain ⟨q,m,num⟩ := all_ k lt
        refine ⟨g q,List.mem_map_of_mem m,?_⟩
        obtain ⟨k',num',_,cut⟩ := each q m
        obtain rfl : k = k' := by omega
        refine Prod.ext ?_ cut
        show (g q).1.val = _
        rw [(call q m).2,num,zero,Nat.zero_add])
  unfold pieces
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨writes,0⟩ : core.slice.iter.Iter Write) = i := by simpa [core.slice.Slice.iter] using e
  refine Gives.step fun i e => ?_
  obtain rfl : (⟨⟨writes,0⟩,⟨marks,0⟩⟩ : core.iter.adapters.zip.Zip _ _) = i := by
    simpa [Iterator.zip.trait_default,Iterator.zip.default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using e
  refine Gives.step fun i e => ?_
  obtain rfl := YieldLoop.same_value (show ok _ = _ from e)
  refine Gives.step fun i e => ?_
  obtain rfl := YieldLoop.same_value (show ok _ = _ from e)
  refine Gives.step fun i e => ?_
  obtain rfl := YieldLoop.same_value (show ok _ = _ from e)
  exact (collected flat).imp fun out is => ⟨2^21,by decide,pss,are,is⟩

/-- What any order of a patch's stores leaves behind. `cut` are the pieces in the order in which the cores store them. -/
def stored (image : List Std.U8) (writes : List Write) (marks : List Bool) (cut : List Piece) : List Std.U8 :=
  (cut.map plainly ++ ((writes.zip marks).filter (!·.2)).map (plain ·.1)).foldl AnyOrder.put image

/-- **A patch stores what it should.** If the sweep and the cutting return, then storing the pieces in any order and then the other
writes in theirs gives the bytes of all writes one after the other. So each byte is the one of the last write that covers it, or the
old one if none does. -/
theorem stored_exact (image : List Std.U8) (writes : Slice Write) (length : Std.Usize) (is : image.length = length.val) :
    Gives (alone writes length) fun r => ∀ marks, r = some marks → Gives (pieces writes (alloc.vec.Vec.deref marks)) fun out =>
      ∀ cut, cut.Perm out.val → stored image writes.val marks.val cut = (writes.val.map plain).foldl AnyOrder.put image := by
  refine (AloneWrites.alone_exact writes length).imp fun r known marks eq => ?_
  obtain ⟨size,fits,apart⟩ := known marks eq
  have view : (alloc.vec.Vec.deref marks).val = marks.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have top : length.val ≤ Std.Usize.max := by scalar_tac
  refine (pieces_cut writes (alloc.vec.Vec.deref marks) (by rw [view,size]) fun w m => Nat.le_trans (fits w m) top).imp fun out ⟨size_,some_,pss,are,flat⟩ cut perm => ?_
  rw [view] at are
  have zip : (writes.val.map plain).zip marks.val = (writes.val.zip marks.val).map fun v => (plain v.1,v.2) := by
    rw [List.zip_map_left]; rfl
  have holds (b : Bool → Bool) : ((((writes.val.map plain).zip marks.val).filter (b ·.2)).map (·.1)) =
      ((writes.val.zip marks.val).filter (b ·.2)).map (plain ·.1) := by
    rw [zip,List.filter_map,List.map_map]; rfl
  -- Each piece lies in one marked write, and each byte of a marked write is in one of its pieces.
  have whose : ∀ p ∈ cut, ∃ w ∈ ((writes.val.zip marks.val).filter (·.2)).map (·.1), ∃ ps, Pieces size_ w ps ∧ p ∈ ps := by
    intro p m
    have m := perm.mem_iff.mp m
    rw [flat] at m
    obtain ⟨ps,mps,m⟩ := List.mem_flatten.mp m
    obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mps
    have h := List.forall₂_iff_get.mp are
    exact ⟨_,List.getElem_mem (h.1 ▸ lt),_,h.2 k (h.1 ▸ lt) lt,m⟩
  have theirs : ∀ w ∈ ((writes.val.zip marks.val).filter (·.2)).map (·.1), ∃ ps, Pieces size_ w ps ∧ ∀ p ∈ ps, p ∈ cut := by
    intro w m
    obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem m
    have h := List.forall₂_iff_get.mp are
    exact ⟨_,h.2 k lt (h.1 ▸ lt),fun p m => perm.mem_iff.mpr (flat ▸ List.mem_flatten.mpr ⟨_,List.getElem_mem _,m⟩)⟩
  have known : ∀ w ∈ ((writes.val.zip marks.val).filter (·.2)).map (·.1), w ∈ writes.val := by
    intro w m
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    exact (List.of_mem_zip (List.mem_filter.mp n).1).1
  have := AnyOrder.any_order (image := image) (ws := writes.val.map plain) (alone := marks.val) (cut := cut.map plainly) (by simp [size])
    (fun p m => by obtain ⟨w,n,rfl⟩ := List.mem_map.mp m; rw [is]; exact fits w n) ?_ (by rw [zip,List.pairwise_map]; exact apart) ?_
  · unfold stored; rw [← holds (!·)]; exact this
  · intro p m
    obtain ⟨p,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,mw,ps,h,o⟩ := whose p n
    obtain ⟨k,lt,eq⟩ := h.1 p o
    have := fits w (known w mw)
    rw [eq]; simp only [List.length_take,List.length_drop]; omega
  · have kept := holds id
    dsimp only [id] at kept
    rw [kept]
    intro i
    constructor
    · intro p m c
      obtain ⟨p,n,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,mw,ps,h,o⟩ := whose p n
      obtain ⟨k,lt,eq⟩ := h.1 p o
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mw
      refine ⟨plain v.1,List.mem_map_of_mem mv,?_⟩
      rw [eq] at c ⊢
      simp only [Covers,List.length_take,List.length_drop] at c
      refine ⟨⟨by simp only [plain]; omega,by simp only [plain]; omega⟩,?_⟩
      simp only [plain]
      rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
      congr 1; omega
    · intro w m c
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      obtain ⟨ps,h,sub⟩ := theirs v.1 (List.mem_map_of_mem mv)
      simp only [Covers,plain] at c
      have div := Nat.div_add_mod' (i - v.1.1.val) (size_)
      have rem := Nat.mod_lt (i - v.1.1.val) some_
      obtain ⟨p,m,eq⟩ := h.2 ((i - v.1.1.val) / size_) (by omega)
      refine ⟨plainly p,List.mem_map_of_mem (sub p m),?_⟩
      rw [eq]
      simp only [Covers,List.length_take,List.length_drop]
      omega

#print axioms stored_exact
end StoredWrites
