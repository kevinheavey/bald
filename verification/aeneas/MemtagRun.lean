import MemtagDescriptor
import PairSort

/-! Any number of descriptors, in any order and with aliases, encode as their sorted, distinct run. -/
open Aeneas Aeneas.Std Result ControlFlow bald_aarch64_memtag
open core.iter.traits.iterator
namespace MemtagRun
open MemtagDescriptor

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Entry := Std.U64 × Std.U64

/-- Every entry follows the end of the one before it. -/
def Fits : Nat → List Entry → Prop
  | _, [] => True
  | last, (a,s) :: es => One last a.val s.val ∧ Fits (a.val + s.val) es

/-- The bytes of a run. -/
def stream : Nat → List Entry → List Nat
  | _, [] => []
  | last, (a,s) :: es => piece (a.val - last) s.val ++ stream (a.val + s.val) es

/-- Read descriptors until the bytes end. -/
def entries : Nat → Nat → List Nat → Option (List (Nat × Nat))
  | _, _, [] => some []
  | 0, _, _ => none
  | n + 1, last, b :: l =>
    match describe last (b :: l) with
    | none => none
    | some ((a,s),l) => (entries n (a + s) l).map ((a,s) :: ·)

theorem digits_ne (n : Nat) : digits n ≠ [] := by
  rw [digits]; split_ifs <;> simp

theorem piece_ne (gap size : Nat) : piece gap size ≠ [] := by
  unfold piece; split_ifs <;> simp [digits_ne]

/-- The bytes read back as the entries. -/
theorem decoded (last : Nat) (es : List Entry) (aligned : last % 16 = 0) (h : Fits last es) :
    entries es.length last (stream last es) = some (es.map fun e => (e.1.val,e.2.val)) := by
  induction es generalizing last with
  | nil => simp [stream,entries]
  | cons e es ih =>
    obtain ⟨a,s⟩ := e
    obtain ⟨one,rest⟩ := h
    have next : (a.val + s.val) % 16 = 0 := by have := one.2.1; have := one.2.2.2.1; omega
    have first := describe_piece last a.val s.val (stream (a.val + s.val) es) aligned one
    rw [stream]
    generalize e : piece (a.val - last) s.val ++ stream (a.val + s.val) es = l at first ⊢
    cases l with
    | nil => exact absurd (List.append_eq_nil_iff.mp e).1 (piece_ne _ _)
    | cons b l => simp only [List.length_cons,entries,first,ih _ next rest,Option.map,List.map_cons]

/-- Where a run ends. -/
def stop : Nat → List Entry → Nat
  | last, [] => last
  | _, (a,s) :: es => stop (a.val + s.val) es

theorem fits_append (last : Nat) (xs ys : List Entry) : Fits last (xs ++ ys) ↔ Fits last xs ∧ Fits (stop last xs) ys := by
  induction xs generalizing last with
  | nil => simp [Fits,stop]
  | cons x xs ih => simp only [List.cons_append,Fits,stop,ih,and_assoc]

theorem stream_append (last : Nat) (xs ys : List Entry) : stream last (xs ++ ys) = stream last xs ++ stream (stop last xs) ys := by
  induction xs generalizing last with
  | nil => simp [stream,stop]
  | cons x xs ih => simp only [List.cons_append,stream,stop,ih,List.append_assoc]

/-- The order of the pairs, which only distinct entries have. -/
def Before (a b : Entry) : Prop := a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val

theorem fits_sorted (last : Nat) (es : List Entry) (h : Fits last es) :
    es.Pairwise Before ∧ ∀ e ∈ es, last ≤ e.1.val ∧ One 0 e.1.val e.2.val := by
  induction es generalizing last with
  | nil => simp
  | cons e es ih =>
    obtain ⟨⟨a,b,c,d,le,f⟩,rest⟩ := h
    obtain ⟨sorted,all⟩ := ih _ rest
    refine ⟨List.pairwise_cons.mpr ⟨fun x m => .inl (by have := (all x m).1; omega),sorted⟩,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨le,a,b,c,d,Nat.zero_le _,f⟩
    · exact ⟨by have := (all x m).1; omega,(all x m).2⟩

theorem irrefl (a : Entry) : ¬ Before a a := by rintro (h | ⟨_,h⟩) <;> omega

theorem nodup (l : List Entry) (h : l.Pairwise Before) : l.Nodup :=
  h.imp (fun {a b} (k : Before a b) (e : a = b) => by subst e; exact irrefl _ k)

/-- The sorted, distinct run is unique. -/
theorem unique (a b : List Entry) (ha : a.Pairwise Before) (hb : b.Pairwise Before) (same : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  List.Perm.eq_of_pairwise (fun x y _ _ h k => by
    exfalso; rcases h with h | ⟨h,h'⟩ <;> rcases k with k | ⟨k,k'⟩ <;> omega) ha hb
    ((List.perm_ext_iff_of_nodup (nodup a ha) (nodup b hb)).mpr same)

abbrev Answer := core.result.Result (alloc.vec.Vec Std.U8) Str

/-- The bytes of a run, or a refusal of one which does not fit. -/
def Right (run : List Entry) (r : Answer) : Prop :=
  (Fits 0 run ∧ ∃ b, r = .Ok b ∧ raw b.val = stream 0 run) ∨ (¬ Fits 0 run ∧ ∃ e, r = .Err e)

/-- The walk over a sorted run. -/
theorem sorted (es : List Entry) (iter : alloc.vec.into_iter.IntoIter Entry) (isi : iter.val = es) (bytes : alloc.vec.Vec Std.U8)
    (last : Std.U64) (room : bytes.val.length + 20 * es.length ≤ Std.Usize.max) :
    (Fits last.val es ∧ ∃ b, encode_descriptors_loop0_loop0 iter bytes last = ok (.Ok b) ∧ raw b.val = raw bytes.val ++ stream last.val es) ∨
    (¬ Fits last.val es ∧ ∃ e, encode_descriptors_loop0_loop0 iter bytes last = ok (.Err e)) := by
  induction es generalizing iter bytes last with
  | nil =>
    have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [isi] at h; cases h
    refine .inl ⟨trivial,bytes,?_,by simp [stream]⟩
    have body : encode_descriptors_loop0_loop0.body iter bytes last = ok (done (.Ok bytes)) := by
      rw [encode_descriptors_loop0_loop0.body]; exact (Straight.pass next _).trans rfl
    rw [encode_descriptors_loop0_loop0,loop.eq_def]
    simp only [body,bind_ok]
  | cons e es ih =>
    obtain ⟨a,s⟩ := e
    simp only [List.length_cons] at room
    let iter' : alloc.vec.into_iter.IntoIter Entry := .from es (by have := iter.property; rw [isi] at this; simp at this; omega)
    have isi' : iter'.val = es := by simp [iter']
    have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (a,s),iter') := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; rw [isi] at h; cases h
      · rename_i h; rw [isi] at h; cases h; rfl
    rcases descriptor a s last bytes (by omega) with ⟨one,last',bytes',run,isl,isb⟩ | ⟨bad,e,bytes',run⟩
    · have body : encode_descriptors_loop0_loop0.body iter bytes last = ok (cont (iter',bytes',last')) := by
        rw [encode_descriptors_loop0_loop0.body]
        refine (Straight.pass next _).trans ?_
        simp only [uncurry,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      have len : bytes'.val.length ≤ bytes.val.length + 20 := by
        have := congrArg List.length isb
        have small := piece_length (a.val - last.val) s.val (by have := a.hBounds; change a.val < 2 ^ 64 at this; omega) s.hBounds
        simp at this; omega
      have open_ : encode_descriptors_loop0_loop0 iter bytes last = encode_descriptors_loop0_loop0 iter' bytes' last' := by
        rw [encode_descriptors_loop0_loop0,loop.eq_def]; simp only [body,bind_ok]; rfl
      rw [open_,Fits,stream,← isl]
      rcases ih iter' isi' bytes' last' (by omega) with ⟨fits,b,run,isb'⟩ | ⟨bad,e,run⟩
      · exact .inl ⟨⟨one,fits⟩,b,run,by rw [isb',isb,List.append_assoc]⟩
      · exact .inr ⟨fun h => bad h.2,e,run⟩
    · refine .inr ⟨fun h => bad h.1,e,?_⟩
      have body : encode_descriptors_loop0_loop0.body iter bytes last = ok (done (.Err e)) := by
        rw [encode_descriptors_loop0_loop0.body]
        refine (Straight.pass next _).trans ?_
        simp only [uncurry,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,refused]
      rw [encode_descriptors_loop0_loop0,loop.eq_def]
      simp only [body,bind_ok]

abbrev pairs := Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU64

theorem le_pair (a b : Entry) : pairs.partialOrdInst.le a b = ok true ↔ Before a b ∨ a = b := by
  have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
  change core.cmp.PartialOrd.le_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU64.partialOrdInst
    core.cmp.OrdU64.partialOrdInst) a b = ok true ↔ _
  simp only [core.cmp.PartialOrd.le_body,core.tuple.PartialOrdPair.partial_cmp,liftFun2,lift,part,bind_ok]
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  simp only [Before,Prod.mk.injEq,UScalar.eq_equiv]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,UScalar.lt_equiv,UScalar.eq_equiv]; try omega
  · rcases Nat.lt_trichotomy s.val t.val with k | k | k
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_lt.mpr k,UScalar.lt_equiv,UScalar.eq_equiv]; try omega
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_eq.mpr k,UScalar.lt_equiv,UScalar.eq_equiv]; try omega
    · simp [Nat.compare_eq_eq.mpr h,Nat.compare_eq_gt.mpr k,UScalar.lt_equiv,UScalar.eq_equiv]; try omega
  · simp [Nat.compare_eq_gt.mpr h,UScalar.lt_equiv,UScalar.eq_equiv]; try omega

/-- Rust's order of pairs is a strict weak order, so `sort_unstable` sorts them. -/
theorem sorts : core.slice.Slice.SortUnstableSpec pairs :=
  core.slice.Slice.SortOrder.spec (below := PairSort.below) ⟨PairSort.pair_lt_default,PairSort.below_order⟩ fun a b h => by
    rw [le_pair]
    simp only [PairSort.below,decide_eq_false_iff_not] at h
    simp only [Before,Prod.ext_iff,UScalar.eq_equiv]
    omega

instance : Std.Antisymm (fun a b : Entry => Before a b ∨ a = b) where
  antisymm a b h k := by
    rcases h with h | h
    · rcases k with k | k
      · exfalso; rcases h with h | ⟨h,h'⟩ <;> rcases k with k | ⟨k,k'⟩ <;> omega
      · exact k.symm
    · exact h

theorem lawful (a b : Entry) : (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU64 core.cmp.PartialEqU64).eq a b =
    ok (decide (a = b)) := by
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  by_cases h : a = b <;> by_cases k : s = t <;> simp [core.tuple.PartialEqPair.eq,h,k]

/-- Start again from the sorted, distinct entries. -/
theorem restarted {T : Type} (it : Iterator T Entry) (all : T) (xs run : List Entry) (yields : it.Yields all xs)
    (ordered : run.Pairwise Before) (same : ∀ x, x ∈ run ↔ x ∈ xs)
    (room : 20 * xs.length ≤ Std.Usize.max) :
    ∃ (v : alloc.vec.Vec Entry) (s : Slice Entry) (d : alloc.vec.Vec Entry) (r : Answer),
      Iterator.collect.default it (core.iter.traits.collect.FromIteratorVec Entry) all = ok v ∧
      core.slice.Slice.sort_unstable pairs (alloc.vec.Vec.deref_mut v).1 = ok s ∧
      alloc.vec.Vec.dedup (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU64 core.cmp.PartialEqU64)
        ((alloc.vec.Vec.deref_mut v).2 s) = ok d ∧
      (∀ empty : alloc.vec.Vec Std.U8, empty.val = [] → encode_descriptors_loop0_loop0 d empty 0#u64 = ok r) ∧ Right run r := by
  obtain ⟨v,collected,isv⟩ := yields.collect (by omega)
  obtain ⟨s,sort,perm,order⟩ := Straight.result (sorts (alloc.vec.Vec.deref_mut v).1)
  have perm : s.val.Perm xs := isv ▸ perm
  have order : s.val.Pairwise fun a b => Before a b ∨ a = b := order.imp fun h => (le_pair _ _).mp h
  obtain ⟨d,clean,isd⟩ := Straight.result (alloc.vec.Vec.dedup_sorted
    (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqU64 core.cmp.PartialEqU64) lawful (fun a b : Entry => Before a b ∨ a = b)
    ((alloc.vec.Vec.deref_mut v).2 s) order)
  have isd : d.val = s.val.dedup := isd
  have strict : d.val.Pairwise Before := by
    rw [isd]
    exact ((order.sublist (List.dedup_sublist _)).and (List.nodup_dedup s.val)).imp fun h => h.1.resolve_right h.2
  have it_is : d.val = run := unique _ _ strict ordered fun x => by rw [isd,List.mem_dedup,perm.mem_iff,same]
  have short : d.val.length ≤ xs.length := by rw [isd,← perm.length_eq]; exact (List.dedup_sublist _).length_le
  have walk (empty : alloc.vec.Vec Std.U8) (h : empty.val = []) := sorted d.val d rfl empty 0#u64 (by rw [h]; simp; omega)
  rw [it_is] at walk
  let none_ : alloc.vec.Vec Std.U8 := alloc.vec.Vec.new Std.U8
  have blank (e : alloc.vec.Vec Std.U8) (h : e.val = []) : e = none_ := (alloc.vec.Vec.eq_iff _ _).mpr (h.trans rfl)
  rcases walk none_ rfl with ⟨fits,b,go,isb⟩ | ⟨bad,e,go⟩
  · exact ⟨v,s,d,.Ok b,collected,sort,clean,fun e h => by rw [blank e h]; exact go,.inl ⟨fits,b,rfl,by simpa [none_] using isb⟩⟩
  · exact ⟨v,s,d,.Err e,collected,sort,clean,fun f h => by rw [blank f h]; exact go,.inr ⟨bad,e,rfl⟩⟩

/-- Entries in any order, from any iterator. -/
theorem walk {T : Type} (it : Iterator T Entry) (all : T) (xs run : List Entry) (yields : it.Yields all xs)
    (ordered : run.Pairwise Before) (same : ∀ x, x ∈ run ↔ x ∈ xs)
    (room : 20 * xs.length ≤ Std.Usize.max) (rest pre : List Entry) (split : xs = pre ++ rest) (iter : T) (left : it.Yields iter rest)
    (bytes : alloc.vec.Vec Std.U8) (last prev : Std.U64) (fits : Fits 0 pre) (isb : raw bytes.val = stream 0 pre)
    (isl : last.val = stop 0 pre) (len : bytes.val.length ≤ 20 * pre.length)
    (known : prev.val < 128 → prev.val % 16 = 0 ∧ 0 < prev.val ∧ last.val % 16 = 0 ∧ 16 < last.val) :
    ∃ r, encode_descriptors_loop0 it iter all bytes last prev = ok r ∧ Right run r := by
  induction rest generalizing pre iter bytes last prev with
  | nil =>
    cases left with
    | nil next =>
      refine ⟨.Ok bytes,?_,.inl ?_⟩
      · have body : encode_descriptors_loop0.body it all iter bytes last prev = ok (done (.Ok bytes)) := by
          rw [encode_descriptors_loop0.body]; exact (Straight.pass next _).trans rfl
        rw [encode_descriptors_loop0,loop.eq_def]
        simp only [body,bind_ok]
      · rw [List.append_nil] at split
        have : pre = run := unique _ _ (fits_sorted 0 pre fits).1 ordered fun x => by rw [← split,same]
        subst this
        exact ⟨fits,bytes,rfl,isb⟩
  | cons e rest ih =>
    obtain ⟨a,s⟩ := e
    cases left with
    | @cons _ iter' _ _ next left =>
      have room' : bytes.val.length + 20 ≤ Std.Usize.max := by rw [split] at room; simp at room; omega
      have finish (r : Answer) (body : encode_descriptors_loop0.body it all iter bytes last prev = ok (done r)) :
          encode_descriptors_loop0 it iter all bytes last prev = ok r := by
        rw [encode_descriptors_loop0,loop.eq_def]; simp only [body,bind_ok]
      by_cases back : a.val < last.val
      · obtain ⟨v,o,d,r,collected,sort,clean,go,right⟩ := restarted it all xs run yields ordered same room
        refine ⟨r,finish r ?_,right⟩
        obtain ⟨blank,clear,isblank⟩ := Straight.result (alloc.vec.Vec.clear_spec bytes)
        have back' : a < last := back
        have go := go blank isblank
        rw [encode_descriptors_loop0.body]
        refine (Straight.pass next _).trans ?_
        simp only [uncurry,back',ite_true]
        refine (Straight.pass collected _).trans ?_
        simp only [lift,bind_ok]
        refine (Straight.pass sort _).trans ?_
        refine (Straight.pass clean _).trans ?_
        refine (Straight.pass clear _).trans ?_
        refine (Straight.pass (show alloc.vec.IntoIteratorVec.into_iter d = ok d from rfl) _).trans ?_
        exact (Straight.pass go _).trans rfl
      · have back' : ¬ a < last := back
        have onward (bytes' : alloc.vec.Vec Std.U8) (last' prev' : Std.U64)
            (body : encode_descriptors_loop0.body it all iter bytes last prev = ok (cont (iter',bytes',last',prev')))
            (one : One last.val a.val s.val) (isl' : last'.val = a.val + s.val)
            (isb' : raw bytes'.val = raw bytes.val ++ piece (a.val - last.val) s.val) (small : prev'.val = s.val) :
            ∃ r, encode_descriptors_loop0 it iter all bytes last prev = ok r ∧ Right run r := by
          have open_ : encode_descriptors_loop0 it iter all bytes last prev = encode_descriptors_loop0 it iter' all bytes' last' prev' := by
            rw [encode_descriptors_loop0,loop.eq_def]; simp only [body,bind_ok]; rfl
          rw [open_]
          have short := piece_length (a.val - last.val) s.val (by have := a.hBounds; change a.val < 2 ^ 64 at this; omega) s.hBounds
          have grew : bytes'.val.length = bytes.val.length + (piece (a.val - last.val) s.val).length := by
            simpa using congrArg List.length isb'
          refine ih (pre ++ [(a,s)]) (by simp [split]) iter' left bytes' last' prev' ?_ ?_ ?_ (by simp; omega) ?_
          · rw [fits_append]; exact ⟨fits,by rw [← isl]; exact ⟨one,trivial⟩⟩
          · rw [stream_append,isb',isb,← isl]; simp [stream]
          · rw [isl']
            have (l : Nat) (p : List Entry) : stop l (p ++ [(a,s)]) = a.val + s.val := by
              induction p generalizing l with
              | nil => rfl
              | cons x p ih => exact ih _
            rw [this]
          · intro _; rw [small,isl']; obtain ⟨p,q,t,u,_,_⟩ := one; omega
        have stuck (bad : ¬ One last.val a.val s.val) (e : Str)
            (body : encode_descriptors_loop0.body it all iter bytes last prev = ok (done (.Err e))) :
            ∃ r, encode_descriptors_loop0 it iter all bytes last prev = ok r ∧ Right run r := by
          refine ⟨_,finish _ body,.inr ⟨fun h => bad ?_,e,rfl⟩⟩
          obtain ⟨p,q,t,u,_,w⟩ := ((fits_sorted 0 run h).2 (a,s) ((same _).mpr (by rw [split]; simp))).2
          exact ⟨p,q,t,u,Nat.le_of_not_lt back,w⟩
        by_cases quick : a.val = last.val ∧ s.val = prev.val ∧ s.val < 128
        · obtain ⟨al,sp,small⟩ := quick
          obtain ⟨k1,k2,k3,k4⟩ := known (by omega)
          have al' : a = last := UScalar.eq_of_val_eq al
          have sp' : s = prev := UScalar.eq_of_val_eq sp
          have small' : s < 128#u64 := by change s.val < 128; exact small
          have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
          subst al' sp'
          rcases Stub.add a s with ⟨sum,over⟩ | ⟨z,sum,isz,under⟩
          · refine stuck (fun h => by have := h.2.2.2.2.2; omega) (toStr "tagged global range overflows") ?_
            rw [encode_descriptors_loop0.body]
            refine (Straight.pass next _).trans ?_
            simp only [uncurry,back',ite_false,ite_true,small',lift,bind_ok,sum,core.option.Option.ok_or,
              core.result.Result.Insts.CoreOpsTry.branch,refused]
          · obtain ⟨g,grain,isg,_⟩ := UScalar.div_bv_spec s (y := 16#u64) (by simp)
            have isg : g.val = s.val / 16 := isg
            obtain ⟨q,add,isq⟩ := push bytes (UScalar.cast .U8 g) (by omega)
            refine onward q z s ?_ ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩ isz ?_ rfl
            · rw [encode_descriptors_loop0.body]
              refine (Straight.pass next _).trans ?_
              simp only [uncurry,back',ite_false,ite_true,small',lift,bind_ok,sum,core.option.Option.ok_or,
                core.result.Result.Insts.CoreOpsTry.branch,grain,add]
            · rw [isq,raw,List.map_append,al,Nat.sub_self,piece,ite_eq_left (by omega),digits,ite_eq_left (by omega)]
              congr 1
              simp only [List.map_cons,List.map_nil,UScalar.cast_val_eq]
              rw [show g.val % 2 ^ UScalarTy.U8.numBits = g.val from Nat.mod_eq_of_lt (Nat.lt_trans (by omega : g.val < 128) (by decide)),isg]
              congr 1; omega
        · have slow (f : _) (x : ControlFlow (T × alloc.vec.Vec Std.U8 × Std.U64 × Std.U64) Answer)
              (h : (encode_descriptor a s last bytes >>= f) = ok x) :
              (if a = last then if s = prev then if s < 128#u64 then
                  (do
                    let o1 ← lift (Std.U64.checked_add a s)
                    let r ← core.option.Option.ok_or o1 (toStr "tagged global range overflows")
                    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let i ← s / 16#u64
                      let i1 ← lift (UScalar.cast .U8 i)
                      let bytes1 ← alloc.vec.Vec.push bytes i1
                      ok (cont (iter',bytes1,val,prev))
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Str) residual
                      ok (done r1))
                else encode_descriptor a s last bytes >>= f else encode_descriptor a s last bytes >>= f
                else encode_descriptor a s last bytes >>= f) = ok x := by
            by_cases c1 : a = last
            · by_cases c2 : s = prev
              · have c3 : ¬ s < 128#u64 := fun h => quick ⟨by rw [c1],by rw [c2],h⟩
                rw [ite_eq_left c1,ite_eq_left c2,ite_eq_right c3]; exact h
              · rw [ite_eq_left c1,ite_eq_right c2]; exact h
            · rw [ite_eq_right c1]; exact h
          rcases descriptor a s last bytes room' with ⟨one,last',bytes',go,isl',isb'⟩ | ⟨bad,e,bytes',go⟩
          · refine onward bytes' last' s ?_ one isl' isb' rfl
            rw [encode_descriptors_loop0.body]
            refine (Straight.pass next _).trans ?_
            refine (ite_eq_right back').trans ?_
            refine slow _ _ ?_
            refine (Straight.pass go _).trans ?_
            simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          · refine stuck bad e ?_
            rw [encode_descriptors_loop0.body]
            refine (Straight.pass next _).trans ?_
            refine (ite_eq_right back').trans ?_
            refine slow _ _ ?_
            refine (Straight.pass go _).trans ?_
            simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,refused]

/-- The encoder's bytes for any number of entries in any order. `run` is their sorted, distinct run. The encoder
writes the run, which reads back, or refuses exactly when an entry cannot be described after the last. -/
theorem encoded {T : Type} (it : Iterator T Entry) (copy : core.clone.Clone T) (all : T) (count : Std.Usize) (xs run : List Entry)
    (cloned : copy.clone all = ok all) (yields : it.Yields all xs)
    (ordered : run.Pairwise Before) (same : ∀ x, x ∈ run ↔ x ∈ xs) (room : 20 * xs.length ≤ Std.Usize.max) :
    ∃ r, encode_descriptors it copy all count = ok r ∧ Right run r := by
  obtain ⟨r,go,right⟩ := walk it all xs run yields ordered same room xs [] rfl all yields
    (alloc.vec.Vec.with_capacity Std.U8 (Std.Usize.saturating_mul count 2#usize)) 0#u64 core.num.U64.MAX trivial rfl rfl (Nat.le_of_eq rfl)
    (fun h => by
      have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX,U64.rMax]
      omega)
  refine ⟨r,?_,right⟩
  rw [encode_descriptors]
  simp only [lift,bind_ok]
  exact (Straight.pass cloned _).trans go

#print axioms encoded

#print axioms decoded

end MemtagRun
