import LayoutDynGnuOrder
import ExportOrder
import ParLaws
import PartialLoop

/-! The whole sort of the exported symbols by bucket. `ExportOrder` proves its passes over one run or one group. Here they are
put together as `bucket_order` does it. The models of `scatter` and `order_groups` go through the runs and the groups in turn. -/
open Aeneas Aeneas.Std Result
open PartialLoop (Gives)
open ExportOrder (nats ids below slot items store members)
open bald_layout_dyn_gnu_order
namespace SortedExports
-- Each build leaves the other's rewrites unused.
set_option linter.unusedSimpArgs false

/-- Entry `slot k` is `k`: the positions are in the stable order by bucket. -/
def Sorted (keys : List Nat) (out : List Std.U32) : Prop :=
  out.length = keys.length ∧ ∀ k < keys.length, (nats out).getD (slot keys k) 0 = k

/-- So each position is there once. -/
theorem Sorted.perm {keys : List Nat} {out : List Std.U32} (h : Sorted keys out) : (nats out).Perm (List.range keys.length) := by
  have len : (nats out).length = keys.length := by simp [nats,h.1]
  have back : (List.range keys.length).map (fun k => (nats out).getD (slot keys k) 0) = List.range keys.length := by
    conv_rhs => rw [← List.map_id (List.range keys.length)]
    exact List.map_congr_left fun k m => h.2 k (List.mem_range.mp m)
  have self : (List.range keys.length).map (fun i => (nats out).getD i 0) = nats out := by
    apply List.ext_getElem (by simp [len])
    intro i a b
    simp [List.getD_eq_getElem?_getD,b]
  have := (ExportOrder.slots_perm keys).map fun i => (nats out).getD i 0
  rw [List.map_map,self] at this
  exact this.symm.trans (by rw [show ((fun i => (nats out).getD i 0) ∘ slot keys) = fun k => (nats out).getD (slot keys k) 0 from rfl,back])

/-! ## The runs -/

/-- What the closure of the model notes. -/
def note (w : List (Nat × Std.U32)) (p : Nat × Nat) : List (Nat × Std.U32) := w ++ [(p.1,⟨BitVec.ofNat 32 p.2⟩)]

theorem notes (ps : List (Nat × Nat)) (w : List (Nat × Std.U32)) :
    ps.foldl note w = w ++ ps.map fun p => (p.1,(⟨BitVec.ofNat 32 p.2⟩ : Std.U32)) := by
  induction ps generalizing w with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons,ih]; simp [note]

theorem stored (ps : List (Nat × Nat)) (small : ∀ p ∈ ps, p.2 < 2^32) (out : List Std.U32) :
    nats ((ps.map fun p => (p.1,(⟨BitVec.ofNat 32 p.2⟩ : Std.U32))).foldl (fun out w => out.set w.1 w.2) out) = store (nats out) ps := by
  induction ps generalizing out with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.foldl_cons,ih fun q m => small q (List.mem_cons_of_mem _ m)]
    change _ = store ((nats out).set p.1 p.2) ps
    congr 1
    have : (⟨BitVec.ofNat 32 p.2⟩ : Std.U32).val = p.2 := by
      show (BitVec.ofNat 32 p.2).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (small p List.mem_cons_self)
    simp [nats,List.map_set,this]

def log : core.ops.function.FnMut (List (Nat × Std.U32)) (Std.Usize × Std.U32) Unit :=
  ⟨⟨fun _ _ => ok ()⟩,fun writes p => ok ((),writes ++ [(p.1.val,p.2)])⟩

theorem log_law (w : List (Nat × Std.U32)) (s : Std.Usize) (p : Std.U32) : log.call_mut w (s,p) = ok ((),note w (s.val,p.val)) := by
  have : (⟨BitVec.ofNat 32 p.val⟩ : Std.U32) = p := by
    apply UScalar.eq_of_val_eq
    show (BitVec.ofNat 32 p.val).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := p.hBounds; simpa using this)
  simp [log,note,this]

theorem go_gives (shift : Std.U32) : ∀ (runs : List (Slice Std.U32)) (cursors : List (alloc.vec.Vec Std.U32)) (k : Nat) (out : List Std.U32)
    (ws : List (List (Nat × Nat))), cursors.length = runs.length → ws.length = runs.length → (∀ w ∈ ws, ∀ p ∈ w, p.2 < 2^32) →
    (∀ p (h : p < runs.length) (h' : p < cursors.length) (h'' : p < ws.length) (start : Std.Usize), start.val = (k+p) * 2^14 →
      ∃ last, scatter_run log runs[p] cursors[p].slice shift start [] = ok (last,ws[p].foldl note [])) →
    Gives (scatter.go shift k runs cursors out) fun r => nats r = store (nats out) ws.flatten
  | [], cursors, k, out, ws, c, w, _, _ => by
    obtain rfl : ws = [] := by simpa using w
    unfold scatter.go
    exact Gives.ret rfl
  | run :: runs, [], _, _, _, c, _, _, _ => by simp at c
  | run :: runs, cursor :: cursors, k, out, [], _, w, _, _ => by simp at w
  | run :: runs, cursor :: cursors, k, out, w :: ws, c, l, small, ran => by
    unfold scatter.go
    refine Gives.step fun start start_ => ?_
    have start_ : start.val = k * 2^14 := by
      unfold bald_par.index at start_
      split at start_
      · have := show _ = start by simpa using start_
        rw [← this]; simp
      · simp at start_
    obtain ⟨last,one⟩ := ran 0 (by simp) (by simp) (by simp) start (by rw [start_]; simp)
    simp only [List.getElem_cons_zero] at one
    change Gives (scatter_run log run cursor.slice shift start [] >>= _) _
    rw [one]
    simp only [bind_tc_ok,uncurry]
    split
    · refine Gives.imp (go_gives shift runs cursors (k+1) _ ws (by simpa using c) (by simpa using l)
        (fun w m => small w (List.mem_cons_of_mem _ m)) fun p h h' h'' start s_ => ?_) fun r is => ?_
      · have := ran (p+1) (by simpa using h) (by simpa using h') (by simpa using h'') start (by rw [s_]; congr 1; omega)
        simpa using this
      · rw [is,notes,List.nil_append,stored w (small w List.mem_cons_self),List.flatten_cons]
        simp [store]
    · intro x bad; simp at bad

/-! ## The groups -/

theorem below_le (gs : List Nat) (g : Nat) : below gs g ≤ gs.length := List.countP_le_length

/-- Each group in turn is put in the final order. -/
theorem groups_give (buckets : Slice Std.U32) (shift : Std.U32) (small : shift.val < 32) (grouped : List Std.U32)
    (few : buckets.val.length ≤ Std.U32.max) (len : grouped.length = buckets.val.length)
    (coarse : ∀ k < buckets.val.length, (nats grouped).getD (slot (ids buckets.val shift.val) k) 0 = k) (groups : Nat)
    (high : ∀ g < groups, g * 2^shift.val ≤ Std.U32.max) (all : ∀ g ∈ ids buckets.val shift.val, g < groups) :
    ∀ (ends : List Std.Usize) (g start : Nat), g + ends.length = groups →
      (∀ i (h : i < ends.length), ends[i].val = below (ids buckets.val shift.val) (g+i+1)) → start = below (ids buckets.val shift.val) g →
      Gives (order_groups.go buckets shift g start ends (grouped.drop start)) fun r =>
        r.length = grouped.length - start ∧ ∀ k < buckets.val.length, g ≤ (ids buckets.val shift.val).getD k 0 →
          start ≤ slot (nats buckets.val) k ∧ (nats r).getD (slot (nats buckets.val) k - start) 0 = k
  | [], g, start, count, _, _ => by
    unfold order_groups.go
    refine Gives.ret ⟨by simp,fun k hk le => ?_⟩
    have lenG : (ids buckets.val shift.val).length = buckets.val.length := by simp [ids]
    have mem : (ids buckets.val shift.val).getD k 0 ∈ ids buckets.val shift.val := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    have := all _ mem
    simp at count; omega
  | stop :: ends, g, start, count, at_, begin_ => by
    have lenG : (ids buckets.val shift.val).length = buckets.val.length := by simp [ids]
    have stop_ : stop.val = below (ids buckets.val shift.val) (g+1) := at_ 0 (by simp)
    have more := ExportOrder.below_succ (ids buckets.val shift.val) g
    have most := below_le (ids buckets.val shift.val) (g+1)
    unfold order_groups.go
    split
    case isFalse => intro x bad; simp at bad
    rename_i fits
    refine Gives.step fun number number_ => ?_
    have number_ : number.val = g := by
      unfold bald_par.index at number_
      split at number_
      · have := show _ = number by simpa using number_
        rw [← this]; simp
      · simp at number_
    obtain ⟨piece,ran,size,sorted_⟩ := ExportOrder.stable buckets shift small grouped few len coarse number
      (by rw [number_]; exact high g (by simp at count; omega))
      (Slice.from ((grouped.drop start).take (stop.val - start)) (by simp only [List.length_take]; omega))
      (by rw [Slice.from_val,number_,begin_,stop_,more]; congr 1; omega)
    rw [ran]
    simp only [bind_ok]
    rw [Slice.from_val,List.length_take,List.length_drop,Nat.min_eq_left (by rw [List.length_drop] at fits; exact fits.2.1)] at size
    rw [List.drop_drop,show start + (stop.val - start) = stop.val by omega]
    refine Gives.step fun rest ran' => ?_
    obtain ⟨len',rest_⟩ := groups_give buckets shift small grouped few len coarse groups high all ends (g+1) stop.val (by simp at count; omega)
      (fun i h => by have := at_ (i+1) (by simpa using h); rw [List.getElem_cons_succ] at this; rw [this]; congr 1; omega) stop_ rest ran'
    refine Gives.ret ⟨by rw [List.length_append,len',size]; omega,fun k hk le => ?_⟩
    have cut : nats (piece.val ++ rest) = nats piece.val ++ nats rest := by simp [nats]
    have lenP : (nats piece.val).length = stop.val - start := by simp [nats,size]
    by_cases own : (ids buckets.val shift.val).getD k 0 = g
    · obtain ⟨low_,high_,is⟩ := sorted_ k hk (by rw [number_]; exact own)
      rw [number_,← begin_] at low_ high_ is
      rw [Slice.from_val,List.length_take] at high_
      refine ⟨low_,?_⟩
      rw [cut,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),← List.getD_eq_getElem?_getD]
      exact is
    · obtain ⟨low_,is⟩ := rest_ k hk (by omega)
      refine ⟨by omega,?_⟩
      rw [cut,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),lenP,
        show slot (nats buckets.val) k - start - (stop.val - start) = slot (nats buckets.val) k - stop.val by omega,← List.getD_eq_getElem?_getD]
      exact is

/-! ## Both together -/

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → ys.length = xs.length ∧
    ∀ (i : Nat) (h : i < xs.length) (h' : i < ys.length), f xs[i] = ok ys[i]
  | [], ys, ran => by
    obtain rfl : [] = ys := by simpa [bald_par.each] using ran
    exact ⟨rfl,fun i h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, ys, ran => by
    obtain ⟨y,one,ran⟩ := PartialLoop.bound (m := f x) ran
    obtain ⟨zs,rest,ran⟩ := PartialLoop.bound (m := bald_par.each f xs) ran
    obtain rfl : y :: zs = ys := by simpa using ran
    obtain ⟨len,at_⟩ := each_at rest
    refine ⟨by simp [len],fun i h h' => ?_⟩
    cases i with
    | zero => exact one
    | succ i => exact at_ i (by simpa using h) (by simpa using h')

/-- The runs before one of them are the start of the slice. -/
theorem before (n : Nat) (s : Slice Std.U32) : ∀ p ≤ (bald_par.pieces n s).length,
    items ((bald_par.pieces n s).take p) = s.val.take (p * n) := by
  intro p
  induction p with
  | zero => intro _; simp [items]
  | succ p ih =>
    intro le
    have at_ := ParLaws.pieces_get n s p le
    rw [List.take_succ_eq_append_getElem le,items,List.map_append,List.flatten_append,← items,ih (by omega)]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,at_]
    rw [Nat.succ_mul,List.take_add]

theorem starts (n : Nat) (pos : 0 < n) (s : Slice Std.U32) (p : Nat) (h : p < (bald_par.pieces n s).length) : p * n ≤ s.val.length := by
  rw [ParLaws.pieces_length] at h
  have := (Nat.lt_div_iff_mul_lt pos).mp h
  omega

/-- What the runs write, one after the other. -/
theorem all_writes (f : Nat → Nat × Nat) (n : Nat) (pos : 0 < n) (s : Slice Std.U32) :
    (((bald_par.pieces n s).mapIdx fun p run => (List.range run.val.length).map fun i => f (p * n + i))).flatten =
      (List.range s.val.length).map f := by
  have key : ∀ p ≤ (bald_par.pieces n s).length,
      (((bald_par.pieces n s).take p).mapIdx fun p run => (List.range run.val.length).map fun i => f (p * n + i)).flatten =
        (List.range (s.val.take (p * n)).length).map f := by
    intro p
    induction p with
    | zero => intro _; simp
    | succ p ih =>
      intro le
      have at_ := ParLaws.pieces_get n s p le
      have full := starts n pos s p le
      rw [List.take_succ_eq_append_getElem le,List.mapIdx_append,List.flatten_append,ih (by omega)]
      have lenT : ((bald_par.pieces n s).take p).length = p := by rw [List.length_take]; omega
      simp only [List.mapIdx_cons,List.mapIdx_nil,List.flatten_cons,List.flatten_nil,List.append_nil,lenT,Nat.zero_add,at_]
      rw [Nat.succ_mul,List.take_add,List.length_append,List.range_add,List.map_append,List.map_map]
      congr 2
      funext i
      simp only [Function.comp,List.length_take,Nat.min_eq_left full]
  have := key _ (Nat.le_refl _)
  rw [List.take_length] at this
  rw [this]
  congr 2
  have := before n s _ (Nat.le_refl _)
  rw [List.take_length] at this
  rw [← this]
  exact ParLaws.pieces_flatten n pos s ▸ rfl

theorem zeros_le (v : Std.U32) : (core.num.U32.leading_zeros v).val ≤ 32 := by
  have : v.bv.leadingZeros ≤ 32 := by unfold BitVec.leadingZeros; split <;> omega
  show (BitVec.ofNat 32 v.bv.leadingZeros).toNat ≤ 32
  rw [BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) this

theorem less (x y : Std.U32) : (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  show (BitVec.ofNat 32 (Max.max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _)]
  have : x.val < 2^32 := by have := x.hBounds; simpa using this
  exact Nat.mod_eq_of_lt (by omega)

/-- `bucket_order` gives the stable sort by bucket. -/
theorem sorted (par : bald_par.Par) (buckets : Slice Std.U32) (nbucket : Std.U32) (inside : ∀ b ∈ buckets.val, b.val < nbucket.val)
    (few : buckets.val.length ≤ Std.U32.max) :
    Gives (bucket_order par buckets nbucket) fun out => Sorted (nats buckets.val) out.val := by
  unfold bucket_order
  obtain ⟨n,run_,n_⟩ : ∃ n : Std.Usize, RUN = ok n ∧ n.val = 2^14 := by
    simp only [global_simps]
    exact Straight.sizeOne 14#i32 (by decide)
  have bits : core.num.U32.BITS.val = 32 := by decide
  simp only [lift,bind_ok,bind_tc_ok]
  generalize zeros_ : core.num.U32.leading_zeros (core.num.U32.saturating_sub nbucket 1#u32) = zeros
  have zeros_ : zeros.val ≤ 32 := by rw [← zeros_]; exact zeros_le _
  obtain ⟨count,a1,b1,v1⟩ := Straight.minus32 core.num.U32.BITS zeros (by omega)
  generalize shift_ : core.num.U32.saturating_sub count bucket_order.GROUP_BITS = shift
  have small : shift.val < 32 := by
    rw [← shift_,less]
    have : bucket_order.GROUP_BITS.val = 8 := by simp only [global_simps]; rfl
    omega
  have top_ := less nbucket 1#u32
  generalize core.num.U32.saturating_sub nbucket 1#u32 = top at top_
  have top_ : top.val = nbucket.val - 1 := by simpa using top_
  have shifted : (⟨top.bv >>> shift.val⟩ : Std.U32).val = top.val / 2^shift.val := by
    show (top.bv >>> shift.val).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  have down := Nat.div_le_self top.val (2^shift.val)
  have cast_ : (UScalar.cast .Usize (⟨top.bv >>> shift.val⟩ : Std.U32) : Std.Usize).val = top.val / 2^shift.val := by rw [← shifted]; simp
  obtain ⟨groups,a2,b2,v2⟩ := Straight.plusSize (UScalar.cast .Usize (⟨top.bv >>> shift.val⟩ : Std.U32)) 1#usize (by rw [cast_]; scalar_tac)
  rw [cast_] at v2
  have v2 : groups.val = top.val / 2^shift.val + 1 := by simpa using v2
  simp only [lift,bind_ok,bind_tc_ok,a1,b1,shift_,Straight.shrBy _ _ (show shift.val < UScalarTy.U32.numBits from small),
    Straight.shrU32By _ _ small,a2,b2,run_,ParLaws.chunks_ok par buckets (show 0 < n.val by rw [n_]; decide),
    rayon.iter.ParallelIterator.map.default]
  -- The counts of each run.
  let runs := bald_par.pieces (2^14) buckets
  have whole : items runs = buckets.val := ParLaws.pieces_flatten (2^14) (by decide) buckets
  have within : ∀ g ∈ ids buckets.val shift.val, g < groups.val := by
    intro g m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    have := inside b mb
    have := Nat.div_le_div_right (c := 2^shift.val) (show b.val ≤ top.val by omega)
    omega
  refine Gives.step fun cursors collected => ?_
  obtain ⟨counted,each_⟩ := each_at (ParLaws.collect_map (ParLaws.gives_chunks par buckets n) _ _ collected)
  simp only [n_] at counted each_
  obtain ⟨cursors',ends,prefix_,ends_,same,scattered⟩ := ExportOrder.coarse_exact log note log_law runs shift groups small
    (fun run m g mg => within g (by
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mg
      exact List.mem_map.mpr ⟨b,by rw [← whole]; exact List.mem_flatten.mpr ⟨run.val,List.mem_map_of_mem m,mb⟩,rfl⟩))
    (by rw [whole]; exact few) cursors.slice counted (fun p h => each_ p h (by rw [counted]; exact h))
    (alloc.vec.Vec.with_capacity Std.Usize groups) rfl
  rw [whole] at ends_ scattered
  change Gives (prefix_groups cursors.slice groups (alloc.vec.Vec.with_capacity Std.Usize groups) >>= _) _
  rw [prefix_]
  simp only [bind_tc_ok,uncurry]
  refine Gives.step fun grouped made => ?_
  let gs := ids buckets.val shift.val
  have lenG : gs.length = buckets.val.length := by simp [gs,ids]
  have cap : buckets.val.length < 2^32 := by have : Std.U32.max = 2^32 - 1 := by scalar_tac
                                             omega
  have coarse : nats grouped.val = store (nats (List.replicate buckets.val.length 0#u32)) ((List.range buckets.val.length).map fun k => (slot gs k,k)) := by
    unfold scatter at made
    obtain ⟨out,ran,made⟩ := PartialLoop.bound made
    rw [ParLaws.vec_val made,← all_writes (fun k => (slot gs k,k)) (2^14) (by decide) buckets]
    refine go_gives shift runs cursors'.val 0 _ _ same (by simp [runs]) (fun w m p mp => ?_) (fun p h h' h'' start s_ => ?_) out ran
    · obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp m
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mp
      have at_ := ParLaws.pieces_get (2^14) buckets i hi
      have := starts (2^14) (by decide) buckets i hi
      have hk := List.mem_range.mp hk
      rw [at_,List.length_take,List.length_drop] at hk
      dsimp only; omega
    · have from_ : start.val = (items (runs.take p)).length := by
        rw [before _ _ _ (Nat.le_of_lt h),List.length_take,Nat.min_eq_left (starts (2^14) (by decide) buckets p h),s_,Nat.zero_add]
      obtain ⟨last,ran⟩ := scattered p h start [] from_
      refine ⟨last,ran.trans ?_⟩
      rw [List.getElem_mapIdx,s_,Nat.zero_add]
  have long : grouped.val.length = buckets.val.length := by
    have := congrArg List.length coarse
    rw [ExportOrder.store_length] at this
    simpa [nats] using this
  have placed_ : ∀ k < buckets.val.length, (nats grouped.val).getD (slot gs k) 0 = k := by
    intro k hk
    have perm := ExportOrder.slots_perm gs
    rw [lenG] at perm
    rw [coarse]
    exact ExportOrder.store_get _ _ (by rw [List.map_map]; exact perm.nodup_iff.mpr List.nodup_range) (fun w m => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      have := List.mem_range.mp (perm.mem_iff.mp (List.mem_map_of_mem hi))
      simpa [nats] using this) (slot gs k,k) (List.mem_map_of_mem (List.mem_range.mpr hk))
  by_cases zero : shift = 0#u32
  · subst zero
    have same_ : gs = nats buckets.val := by simp [gs,ids,nats]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
    refine Gives.ret ⟨by simp [nats,long],fun k hk => ?_⟩
    rw [← same_]
    exact placed_ k (by simpa [nats] using hk)
  · have yes : (shift != 0#u32) = true := by simpa using zero
    simp only [yes,ite_true]
    refine Gives.step fun out made' => Gives.ret ?_
    unfold order_groups at made'
    obtain ⟨r,ran,made'⟩ := PartialLoop.bound made'
    have endsLen : ends.val.length = groups.val := by simpa using congrArg List.length ends_
    obtain ⟨len,at_⟩ := groups_give buckets shift small grouped.val few long placed_ groups.val (fun g lt => by
        have a : g * 2^shift.val ≤ top.val / 2^shift.val * 2^shift.val := Nat.mul_le_mul_right _ (by omega)
        have b := Nat.div_mul_le_self top.val (2^shift.val)
        have c := top.hBounds
        have : Std.U32.max = 2^32 - 1 := by scalar_tac
        have c : top.val < 2^32 := by simpa using c
        omega) within ends.val 0 0 (by omega) (fun i h => by
        have := congrArg (·[i]?) ends_
        simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_range (show i < groups.val by omega),Option.map_some,Option.some.injEq] at this
        rw [this,Nat.zero_add]) (by simp [below]) r (by
        have same_ : ends.deref.val = ends.val := Slice.from_val _ _
        rw [List.drop_zero,← same_]; exact ran)
    have is : out.val = r := by
      split at made'
      · have := show _ = out by simpa using made'
        rw [← this]; simp
      · simp at made'
    refine ⟨by show out.val.length = _; rw [is,len]; simp [nats,long],fun k hk => ?_⟩
    have := (at_ k (by simpa [nats] using hk) (Nat.zero_le _)).2
    show (nats out.val).getD _ 0 = k
    rw [is]; simpa using this

#print axioms sorted
end SortedExports
