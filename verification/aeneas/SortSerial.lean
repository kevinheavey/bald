import SortDistribute

/-! `serial_ranges`: on one thread, the items in ranges of positions with the same high bits, each sorted by itself. -/
open Aeneas Aeneas.Std Result bald_bucket_sort SortParallel
namespace SortSerial
variable {T F : Type}

/-! ### Is it sorted already? -/

theorem chain_ok {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) : ∀ l : List T, ∃ b, core.slice.Slice.is_sorted.go ord.partialOrdInst l = ok b ∧
      (b = true → l.Pairwise fun a b => below_ b a = false)
  | [] => ⟨true,rfl,fun _ => .nil⟩
  | [a] => ⟨true,rfl,fun _ => by simp⟩
  | a :: b :: rest => by
    obtain ⟨o,cmp,gt⟩ := keys.part a b
    obtain ⟨r,run,good⟩ := chain_ok keys (b :: rest)
    by_cases le : o = .gt
    · refine ⟨false,?_,fun h => by simp at h⟩
      simp [core.slice.Slice.is_sorted.go,cmp,le]
    · refine ⟨r,?_,fun h => ?_⟩
      · rw [← run]
        cases o <;> simp_all [core.slice.Slice.is_sorted.go]
      · have rest_ := good h
        have first_ : below_ b a = false := by simpa using fun h => le (gt.mpr h)
        rw [List.pairwise_cons] at rest_ ⊢
        refine ⟨fun c m => ?_,good h⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact first_
        · exact keys.lt.2.2 a b c first_ (rest_.1 c m)

/-- `is_sorted` returns. If it says yes, the items are in order. -/
theorem sorted_ok {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) (s : Slice T) : ∃ b, core.slice.Slice.is_sorted ord.partialOrdInst s = ok b ∧
      (b = true → s.val.Pairwise fun a b => below_ b a = false) := chain_ok keys s.val

/-! ### The buckets -/

/-- What the counting and the placing loop ask for each item: its bucket. -/
def Finds (ord : core.cmp.Ord T) (copy : core.marker.Copy T) (fn : core.ops.function.Fn F T Std.U64) (f : F) (shift : Std.U32) (base : Std.U64)
    (items : List T) (index : T → Std.Usize) : Prop :=
  ∀ x ∈ items, serial_ranges.closure_1.Insts.CoreOpsFunctionFnTupleShared5TUsize.call ord copy fn (f,shift,base) x = ok (index x)

theorem counted {ord : core.cmp.Ord T} {copy : core.marker.Copy T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {shift : Std.U32} {base : Std.U64}
    {items : Slice T} {index : T → Std.Usize} (finds : Finds ord copy fn f shift base items.val index) :
    ∀ (xs : List T) (i : Nat) (next : alloc.vec.Vec Std.Usize) (out : List Std.Usize) (last : Slice Std.Usize),
      items.val.drop i = xs → walk next.slice (xs.map index) = ok (out,last) →
      serial_ranges_loop0 ord copy fn ⟨items,i⟩ shift base f next = ok ⟨last⟩ := by
  intro xs
  induction xs with
  | nil =>
    intro i next out last hx run
    simp only [List.map_nil,walk,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine LoopRounds.last ?_
    simp only [serial_ranges_loop0.body,LoopRounds.noItem items i hx,bind_ok,uncurry]
  | cons x xs ih =>
    intro i next out last hx run
    obtain ⟨nx,dx,mem⟩ := LoopRounds.item items i x xs hx
    simp only [List.map_cons,walk] at run
    cases step : advance next.slice (index x) with
    | ret r =>
      cases rest : walk r.2 (xs.map index) with
      | ret q =>
        simp only [step,rest,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        refine (LoopRounds.more ?_).trans (ih (i+1) ⟨r.2⟩ q.1 q.2 dx rest)
        simp only [serial_ranges_loop0.body,nx,bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,finds x mem,step]
      | vis e k => simp [step,rest,uncurry] at run
      | div => simp [step,rest,uncurry] at run
    | vis e k => simp [step] at run
    | div => simp [step] at run

/-- The placing loop fills the slots that `advance` gives, and leaves the others as they are. -/
theorem placed {ord : core.cmp.Ord T} {copy : core.marker.Copy T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {shift : Std.U32} {base : Std.U64}
    {items : Slice T} {index : T → Std.Usize} (finds : Finds ord copy fn f shift base items.val index) :
    ∀ (xs : List T) (i : Nat) (next : alloc.vec.Vec Std.Usize) (slots : Slice (Option T)) (out : List Std.Usize) (last : Slice Std.Usize),
      items.val.drop i = xs → walk next.slice (xs.map index) = ok (out,last) → out.Nodup → (∀ s ∈ out, s.val < slots.val.length) →
      ∃ full : Slice (Option T), serial_ranges_loop1 ord copy fn ⟨items,i⟩ shift base f next slots = ok (⟨last⟩,full) ∧
        full.val.length = slots.val.length ∧ out.length = xs.length ∧ (∀ q ∈ out.zip xs, full.val[q.1.val]? = some (some q.2)) ∧
        ∀ s : Std.Usize, s ∉ out → full.val[s.val]? = slots.val[s.val]? := by
  intro xs
  induction xs with
  | nil =>
    intro i next slots out last hx run _ _
    simp only [List.map_nil,walk,ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨slots,LoopRounds.last ?_,rfl,rfl,by simp,fun _ _ => rfl⟩
    simp only [serial_ranges_loop1.body,LoopRounds.noItem items i hx,bind_ok,uncurry]
  | cons x xs ih =>
    intro i next slots out last hx run once room
    obtain ⟨nx,dx,mem⟩ := LoopRounds.item items i x xs hx
    simp only [List.map_cons,walk] at run
    cases step : advance next.slice (index x) with
    | ret r =>
      obtain ⟨at_,after⟩ := r
      cases rest : walk after (xs.map index) with
      | ret q =>
        obtain ⟨more,end_⟩ := q
        simp only [step,rest,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at run
        obtain ⟨rfl,rfl⟩ := run
        rw [List.nodup_cons] at once
        have here := room at_ (by simp)
        obtain ⟨⟨old,back⟩,look,_,put⟩ := Straight.result (Slice.index_mut_usize_spec slots at_ here)
        have lens : (slots.set at_ (some x)).val.length = slots.val.length := by simp
        obtain ⟨full,go,fl,ol,fits,keeps⟩ := ih (i+1) ⟨after⟩ (slots.set at_ (some x)) more end_ dx rest once.2
          (fun s m => by rw [lens]; exact room s (by simp [m]))
        have mine : full.val[at_.val]? = some (some x) := by
          rw [keeps at_ once.1]; simp [here]
        refine ⟨full,(LoopRounds.more ?_).trans go,by rw [fl,lens],by simp [ol],?_,?_⟩
        · simp only [serial_ranges_loop1.body,nx,bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,finds x mem,step,look,
            core.mem.maybe_uninit.MaybeUninit.write]
          rw [show back = _ from put]
        · intro q m
          rw [List.zip_cons_cons,List.mem_cons] at m
          rcases m with rfl | m
          · exact mine
          · exact fits q m
        · intro s no
          rw [List.mem_cons,not_or] at no
          rw [keeps s no.2]
          have : at_.val ≠ s.val := fun e => no.1 (UScalar.eq_of_val_eq e.symm)
          simp [this]
      | vis e k => simp [step,rest,uncurry] at run
      | div => simp [step,rest,uncurry] at run
    | vis e k => simp [step] at run
    | div => simp [step] at run

set_option linter.unusedSimpArgs false in
/-- The starts are the sums of the lengths before them, unless one bucket is too large. -/
theorem starts_run (gs : List Nat) (lengths : Slice Std.Usize) (total : Std.Usize) (tv : total.val = gs.length) (seven : total.val * 7 ≤ Std.Usize.max)
    (all : ∀ x ∈ gs, x < lengths.val.length) (counts : ∀ b (h : b < lengths.val.length), (lengths.val[b]).val = gs.count b)
    (short_ : lengths.val.length < Std.Usize.max) : ∀ (left b : Nat) (out : alloc.vec.Vec Std.Usize) (at_ : Std.Usize), b + left = lengths.val.length →
      nats out.val = (List.range b).map (below gs) → at_.val = below gs b →
      ∃ o, starts_loop ⟨lengths,b⟩ total out at_ = ok o ∧ ∀ v, o = some v → nats v.val = (List.range (lengths.val.length+1)).map (below gs) := by
  intro left
  induction left with
  | zero =>
    intro b out at_ now val here
    obtain rfl : b = lengths.val.length := by omega
    have ol : out.val.length = lengths.val.length := by simpa [nats] using congrArg List.length val
    obtain ⟨full,push,fv⟩ := Straight.result (alloc.vec.Vec.push_spec out total (show out.val.length < _ by omega))
    refine ⟨some full,LoopRounds.last ?_,?_⟩
    · simp only [starts_loop.body,LoopRounds.noItem lengths lengths.val.length (by simp),bind_ok,uncurry,push]
    · rintro v ⟨⟩
      rw [fv,nats,List.map_append,show out.val.map (·.val) = nats out.val from rfl,val,List.range_succ,List.map_append]
      simp only [List.map_cons,List.map_nil,below_all gs _ all,tv]
  | succ left ih =>
    intro b out at_ now val here
    have lt : b < lengths.val.length := by omega
    obtain ⟨nx,_,_⟩ := LoopRounds.item lengths b _ _ (List.drop_eq_getElem_cons lt)
    obtain ⟨i,t1,t2,_⟩ := Straight.timesSize total 7#usize seven
    obtain ⟨i1,div_,_⟩ := Straight.result (Std.Usize.div_spec i (y := 8#usize) (by simp))
    by_cases large : lengths.val[b] > i1
    · refine ⟨none,LoopRounds.last ?_,fun v h => by simp at h⟩
      simp only [starts_loop.body,nx,bind_ok,uncurry,t1,t2,lift,div_,large,ite_true]
    · have ol : out.val.length = b := by simpa [nats] using congrArg List.length val
      have grow := below_succ gs b
      have most : below gs (b+1) ≤ gs.length := List.countP_le_length
      obtain ⟨more,push,mv⟩ := Straight.result (alloc.vec.Vec.push_spec out at_ (show out.val.length < _ by omega))
      obtain ⟨sum,p1,p2,sv⟩ := Straight.plusSize at_ lengths.val[b] (by rw [here,counts b lt]; omega)
      obtain ⟨o,run,good⟩ := ih (b+1) more sum (by omega) (by
        rw [mv,nats,List.map_append,show out.val.map (·.val) = nats out.val from rfl,val,List.range_succ,List.map_append]
        simp [here]) (by rw [sv,here,counts b lt,grow])
      refine ⟨o,(LoopRounds.more ?_).trans run,good⟩
      simp only [starts_loop.body,nx,bind_ok,uncurry,t1,t2,lift,div_,large,ite_false,push,p1,p2]

set_option linter.unusedSimpArgs false in
theorem ne_ok : ∀ xs ys : List Std.Usize, ∃ b, alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne.go core.cmp.PartialEqUsize xs ys = ok b
  | x :: xs, y :: ys => by
    obtain ⟨b,h⟩ := ne_ok xs ys
    simp only [alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne.go,h]
    by_cases e : x = y
    · exact ⟨b,by simp [core.cmp.PartialEqUsize,core.cmp.impls.PartialEqUsize.ne,liftFun2,lift,e]⟩
    · exact ⟨true,by simp [core.cmp.PartialEqUsize,core.cmp.impls.PartialEqUsize.ne,liftFun2,lift,e]⟩
  | [], _ => ⟨false,by simp [alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne.go]⟩
  | _ :: _, [] => ⟨false,by simp [alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne.go]⟩

/-! ### Sorting the ranges in place -/

theorem set_middle (pre b rest new : List T) (len : new.length = b.length) : (pre ++ (b ++ rest)).setSlice! pre.length new = pre ++ (new ++ rest) := by
  have a : min new.length ((pre ++ (b ++ rest)).length - pre.length) = new.length := by simp; omega
  simp only [List.setSlice!,a]
  rw [List.take_left' rfl,List.take_length,← List.append_assoc pre b rest,List.drop_left' (by simp [len]),List.append_assoc]

set_option linter.unusedSimpArgs false in
/-- Range by range, the items are replaced by the sorted ones. -/
theorem sorts_run {ord : core.cmp.Ord T} {fn : core.ops.function.Fn F T Std.U64} {f : F} {below_ : T → T → Bool} {key : T → Std.U64}
    (keys : Keys ord fn f below_ key) (copy : core.marker.Copy T) (starts_ : alloc.vec.Vec Std.Usize) (last : Std.Usize) :
    ∀ (bs : List (List T)) (a : Std.Usize) (v : alloc.vec.Vec T) (pre : List T), a.val + bs.length = last.val → last.val < starts_.val.length →
      v.val = pre ++ bs.flatten → (nats starts_.val).getD a.val 0 = pre.length →
      (∀ i (h : i < bs.length), (nats starts_.val).getD (a.val+i+1) 0 = (nats starts_.val).getD (a.val+i) 0 + bs[i].length) →
      ∃ out new, serial_ranges_loop2 ord copy ⟨a,last⟩ starts_ v = ok out ∧ out.val = pre ++ new.flatten ∧ List.Forall₂ (Sorted below_) bs new := by
  intro bs
  induction bs with
  | nil =>
    intro a v pre now inside whole _ _
    refine ⟨v,[],LoopRounds.last ?_,whole,.nil⟩
    simp only [serial_ranges_loop2.body,LoopRounds.noNumber a last (by simp at now; omega),bind_ok,uncurry]
  | cons b bs ih =>
    intro a v pre now inside whole at_ cuts
    simp only [List.length_cons] at now
    have bounded : starts_.val.length ≤ Std.Usize.max := starts_.property
    obtain ⟨n,nv,next⟩ := LoopRounds.number a last (by omega)
    obtain ⟨n',p1,p2,pv⟩ := Straight.plusSize a 1#usize (by scalar_tac)
    obtain rfl : n = n' := UScalar.eq_of_val_eq (by rw [pv,nv]; rfl)
    obtain ⟨lo,look2,lv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec starts_ a (show a.val < starts_.val.length by omega))
    obtain ⟨hi,look1,hv⟩ := Straight.result (alloc.vec.Vec.index_usize_spec starts_ n (show n.val < starts_.val.length by omega))
    have cut := cuts 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at cut
    have read (i : Nat) (h : i < starts_.val.length) : (nats starts_.val).getD i 0 = (starts_.val[i]).val := by
      simp [nats,List.getD_eq_getElem?_getD,h]
    rw [at_] at cut
    have at' := at_
    rw [read _ (by omega)] at cut at'
    have lv' : lo.val = pre.length := by rw [lv]; exact at'
    have hv' : hi.val = pre.length + b.length := by rw [hv]; simp only [nv]; exact cut
    have fits : hi.val ≤ v.val.length := by rw [whole]; simp; omega
    obtain ⟨⟨range,back⟩,take_,rv,_,put⟩ := Straight.result (alloc.vec.Vec.index_mut_Range_spec v ⟨lo,hi⟩ (show lo.val ≤ hi.val by omega) fits)
    simp only at rv put
    have rv' : range.val = b := by
      rw [rv,List.slice,whole,lv',hv',List.drop_left' rfl]; simp
    have back_ (s : Slice T) (len : s.val.length = b.length) : (back s).val = pre ++ s.val ++ bs.flatten := by
      rw [put s]
      have : (alloc.vec.Vec.setSlice! v lo.val s.val).val = v.val.setSlice! lo.val s.val := by simp [alloc.vec.Vec.setSlice!,alloc.vec.Vec.val]
      rw [this,whole,lv',List.flatten_cons,set_middle _ _ _ _ len,List.append_assoc]
    obtain ⟨yes,asked,good⟩ := sorted_ok keys range
    have go (s : Slice T) (sorted : Sorted below_ b s.val) : ∃ out new, serial_ranges_loop2 ord copy ⟨n,last⟩ starts_ (back s) = ok out ∧
        out.val = pre ++ new.flatten ∧ List.Forall₂ (Sorted below_) (b :: bs) new := by
      have len := sorted.1.length_eq
      obtain ⟨out,new,run,ov,all⟩ := ih n (back s) (pre ++ s.val) (by omega) inside (back_ s len) (by
        rw [nv,read _ (by omega)]; simp only [List.length_append,len]; exact cut) (by
        intro i h
        have := cuts (i+1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [nv,show a.val+1+i+1 = a.val+(i+1)+1 by omega,show a.val+1+i = a.val+(i+1) by omega]
        exact this)
      exact ⟨out,s.val :: new,run,by rw [ov]; simp,.cons sorted all⟩
    cases yes with
    | true =>
      obtain ⟨out,new,run,ov,all⟩ := go range ⟨.of_eq rv',good rfl⟩
      refine ⟨out,new,(LoopRounds.more ?_).trans run,ov,all⟩
      simp only [serial_ranges_loop2.body,next,bind_ok,uncurry,alloc.vec.Vec.index_slice_index,look2,p1,p2,lift,look1,take_,asked,ite_true]
    | false =>
      obtain ⟨⟨s,sorts,good_⟩,_⟩ := range_sorted keys .alone range
      obtain ⟨out,new,run,ov,all⟩ := go s (by rw [← rv']; exact good_)
      refine ⟨out,new,(LoopRounds.more ?_).trans run,ov,all⟩
      simp only [serial_ranges_loop2.body,next,bind_ok,uncurry,alloc.vec.Vec.index_slice_index,look2,p1,p2,lift,look1,take_,asked,
        Bool.false_eq_true,ite_false,sorts]

/-! ### The range of the positions -/

theorem folded (key : T → Std.U64) : ∀ (xs : List T) (p : Std.U64 × Std.U64),
    let q := xs.foldl (fun p x => (core.cmp.impls.OrdU64.min p.1 (key x),core.cmp.impls.OrdU64.max p.2 (key x))) p
    q.1.val ≤ p.1.val ∧ p.2.val ≤ q.2.val ∧ ∀ x ∈ xs, q.1.val ≤ (key x).val ∧ (key x).val ≤ q.2.val := by
  have small (a b : Std.U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by
    unfold core.cmp.impls.OrdU64.min; split <;> scalar_tac
  have large (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by
    unfold core.cmp.impls.OrdU64.max; split <;> scalar_tac
  intro xs
  induction xs with
  | nil => intro p; simp
  | cons x xs ih =>
    intro p
    obtain ⟨a,b,c⟩ := ih (core.cmp.impls.OrdU64.min p.1 (key x),core.cmp.impls.OrdU64.max p.2 (key x))
    simp only [small,large] at a b
    refine ⟨by simp only [List.foldl_cons]; omega,by simp only [List.foldl_cons]; omega,fun y m => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · exact c y m

/-- The shift is below 64, and it is zero only if the positions are close. -/
theorem shift_ok (lo hi : Std.U64) (ne : lo ≠ hi) : ∃ (i3 : Std.U32), 64#u32 - core.num.U64.leading_zeros (lo ^^^ hi) = ok i3 ∧
    Std.U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros (lo ^^^ hi)) = i3 ∧
    (core.num.U32.saturating_sub i3 10#u32).val < 64 ∧
    ((core.num.U32.saturating_sub i3 10#u32).val = 0 → hi.val - lo.val < 1024) := by
  have nz : (lo ^^^ hi).bv ≠ 0 := by
    intro h
    exact ne ((UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.xor_eq_zero_iff.mp h))
  have pos : (lo ^^^ hi).bv.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  have top : Nat.log 2 (lo ^^^ hi).bv.toNat < 64 := Nat.log_lt_of_lt_pow pos (lo ^^^ hi).bv.isLt
  have zeros : (core.num.U64.leading_zeros (lo ^^^ hi)).val = 63 - Nat.log 2 (lo ^^^ hi).bv.toNat := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros (lo ^^^ hi).bv)).toNat = _
    rw [BitVec.toNat_ofNat,BitVec.leadingZeros,ite_eq_right nz]
    change (64 - Nat.log 2 _ - 1) % 2^32 = _
    omega
  obtain ⟨w,run,wraps,val⟩ := Straight.minus32 64#u32 (core.num.U64.leading_zeros (lo ^^^ hi)) (show _ ≤ 64 by omega)
  replace val : w.val = 64 - (core.num.U64.leading_zeros (lo ^^^ hi)).val := val
  have value : w.val = Nat.log 2 (lo ^^^ hi).bv.toNat + 1 := by omega
  refine ⟨w,run,wraps,?_⟩
  have sat : (core.num.U32.saturating_sub w 10#u32).val = w.val - 10 := by
    change (BitVec.ofNat 32 (Max.max 0 (w.val - 10))).toNat = _
    rw [BitVec.toNat_ofNat]
    have : w.val < 2^32 := w.bv.isLt
    rw [Nat.zero_max]; omega
  rw [sat]
  refine ⟨by omega,fun z => ?_⟩
  have low : (lo ^^^ hi).bv.toNat < 2^10 := (Nat.log_lt_iff_lt_pow (by omega) pos).mp (by omega)
  change (lo.bv ^^^ hi.bv).toNat < 2^10 at low
  rw [BitVec.toNat_xor] at low
  change lo.val ^^^ hi.val < 2^10 at low
  have same : lo.val >>> 10 = hi.val >>> 10 := by
    have : (lo.val ^^^ hi.val) >>> 10 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt low
    rw [Nat.shiftRight_xor_distrib] at this
    exact Nat.xor_eq_zero_iff.mp this
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at same
  omega

#print axioms starts_run
#print axioms sorts_run
end SortSerial
