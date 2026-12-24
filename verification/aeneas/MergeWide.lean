import MergeSplit
import MarkPeel

/-! Strings of wide code units. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_scan
variable {σ : Type} [Foreign σ]

/-- The whole units of some bytes. -/
theorem units_head {α : Type} (n : Nat) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1 = if l.length < n then [] else l.take n :: (List.toChunksExact n hn (l.drop n)).1 := by
  rw [List.toChunksExact]
  split <;> rfl

/-- One string is closed by the unit at `upto`. -/
theorem close_step {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) {u upto : Nat} (some_ : 0 < u)
    {base st : List FragStage} {start stop : Std.Usize} {t : T} (logged : log t (base ++ st)) (looked : Looked data.val u hash2 st start.val upto)
    (zero : zeroAt data.val u upto) (ends : stop.val = upto + u)
    (s : Slice Std.U8) (ranged : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data { start, «end» := stop } = ok s)
    (room : base.length + upto < cap) :
    Ends (emit_hashed inst s hash2 t) fun t' =>
      ∃ st', log t' (base ++ st') ∧ Looked data.val u hash2 st' stop.val (upto + u) := by
  obtain ⟨le,_,bytes⟩ := range_cut s ranged
  have back := looked.le
  have len : s.val.length = upto + u - start.val := by rw [bytes]; simp; omega
  have few := looked.cut.short
  refine (emit_sound logs hashable s (by omega) hash2 t logged (by rw [List.length_append]; omega)).imp fun t' ⟨f,sent,size,hashed⟩ => ?_
  refine ⟨st ++ [f],by rw [← List.append_assoc]; exact sent,?_⟩
  rw [ends]
  refine looked.close some_ zero f (by rw [size,len]) ?_
  rw [size,len]
  rw [bytes,ends] at hashed
  exact hashed

/-- The next whole unit with its number. -/
theorem next_unit {it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8)}
    (room : it.iter.chunks ≠ [] → it.count.val < Std.Usize.max) :
    Ends (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorChunksExact Std.U8) it) fun r =>
      (r.1 = none → it.iter.chunks = []) ∧ ∀ p, r.1 = some p → p.1 = it.count ∧ it.iter.chunks = p.2 :: r.2.iter.chunks ∧
        r.2.count.val = it.count.val + 1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  dsimp only
  unfold core.slice.iter.IteratorChunksExact.next
  cases eq : it.iter.chunks with
  | nil =>
    simp only [bind_ok]
    exact Ends.ret ⟨fun _ => by first | rfl | trivial,fun p eq => (by cases eq)⟩
  | cons c rest =>
    simp only [bind_ok]
    obtain ⟨n0,added0,_⟩ := Straight.plusSize it.count 1#usize (by
      have : (1#usize : Std.Usize).val = 1 := rfl
      have := room (by rw [eq]; simp)
      omega)
    refine Returns.step ⟨n0,added0⟩ fun n added => Ends.ret ⟨fun eq => (by cases eq),fun p eq => ?_⟩
    cases eq
    have sum := UScalar.add_equiv it.count 1#usize
    rw [added] at sum
    exact ⟨rfl,rfl,by simpa using sum.2.1⟩

theorem all_zero {T : Type} (inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit) (s : Slice Std.U8)
    (i : core.slice.iter.Iter Std.U8) (first : core.slice.Slice.iter s = ok i) :
    Ends (core.slice.iter.IteratorSliceIter.all (wide_scalar.closure.Insts.CoreOpsFunctionFnMutTupleShared2U8Bool inst) i ())
      fun r => r.1 = true ↔ ∀ b ∈ s.val, b = 0#u8 := by
  rw [start_slice s i first,core.slice.iter.IteratorSliceIter.all_eq _ () (fun b => decide (b = 0#u8)) (fun x => rfl)]
  refine Ends.ret ?_
  simp

theorem unit_zero {data : List Std.U8} {u i : Nat} (room : i + u ≤ data.length) :
    (∀ b ∈ (data.drop i).take u, b = 0#u8) ↔ zeroAt data u i := by
  constructor
  · intro h j lt
    have lt' : i + j < data.length := by omega
    rw [List.getElem?_eq_getElem lt']
    refine congrArg some (h _ (List.mem_iff_getElem?.mpr ⟨j,?_⟩))
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_eq_getElem lt']
  · intro h b mb
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mb
    have lt : j < u := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at this
      omega
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop,h j lt] at at_
    exact (Option.some.inj at_).symm

theorem scalar_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) (unit : Std.Usize) (some_ : 0 < unit.val)
    (whole : data.val.length % unit.val = 0) (base st : List FragStage) (start at_ : Std.Usize) (t : T) (logged : log t (base ++ st))
    (looked : Looked data.val unit.val hash2 st start.val at_.val) (room : at_.val ≤ data.val.length)
    (few : base.length + data.val.length ≤ cap) :
    Ends (wide_scalar inst data unit at_ start hash2 t) fun t' =>
      ∃ st', log t' (base ++ st') ∧ ∃ start', Looked data.val unit.val hash2 st' start' data.val.length := by
  unfold wide_scalar
  refine Returns.step ?_ fun s from_ => Returns.step ?_ fun ce cut => Returns.step ?_ fun iter first => ?_
  · unfold Returns
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · exact ⟨_,rfl⟩
    · rename_i no
      exact absurd (by simpa [UScalar.le_equiv] using room) no
  · unfold Returns core.slice.Slice.chunks_exact
    rw [dite_eq_left (by exact some_)]
    exact ⟨_,rfl⟩
  · obtain ⟨e,run,_⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
      (core.iter.traits.iterator.IteratorChunksExact Std.U8) ce)
    exact ⟨e,run⟩
  have rest : s.val = data.val.drop at_.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at from_
    split at from_ <;> simp at from_ <;> (subst from_; simp)
  have place := start_count _ ce iter first
  have zero : iter.count.val = 0 := by
    obtain ⟨e,run,_,eq⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
      (core.iter.traits.iterator.IteratorChunksExact Std.U8) ce)
    rw [first] at run
    have : iter = e := by simpa using run
    rw [this,eq]
    rfl
  have units : ce.chunks.map (·.val) = (List.toChunksExact unit.val some_ (data.val.drop at_.val)).1 := by
    unfold core.slice.Slice.chunks_exact at cut
    rw [dite_eq_left (by exact some_)] at cut
    have := (show _ = ce by simpa using cut)
    rw [← this,← rest]
    dsimp only
    rw [List.map_map]
    exact (List.map_congr_left (g := Subtype.val) (fun c _ => by simp)).trans (List.attach_map_subtype_val _)
  unfold wide_scalar_loop
  refine Ends.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8) × Std.Usize × T => ∃ st',
    log x.2.2 (base ++ st') ∧ at_.val + unit.val * x.1.count.val ≤ data.val.length ∧
    Looked data.val unit.val hash2 st' x.2.1.val (at_.val + unit.val * x.1.count.val) ∧
    x.1.iter.chunks.map (·.val) = (List.toChunksExact unit.val some_ (data.val.drop (at_.val + unit.val * x.1.count.val))).1)
    (fun x => x.1.iter.chunks.length) ?_
    ⟨st,logged,by simpa [zero] using room,by simpa [zero] using looked,by rw [place]; simpa [zero] using units⟩
  rintro ⟨iter,start,t1⟩ ⟨st1,logged,within,looked,units⟩
  dsimp only at logged within looked units
  dsimp only [uncurry]
  unfold wide_scalar_loop.body
  rw [units_head] at units
  have most := data.property
  refine Ends.step (next_unit fun some__ => ?_) fun x ⟨stop,go⟩ => ?_
  · split at units
    · simp at units; exact absurd units some__
    · rename_i fits
      rw [List.length_drop] at fits
      have : iter.count.val ≤ unit.val * iter.count.val := Nat.le_mul_of_pos_left _ some_
      omega
  obtain ⟨o,iter1⟩ := x
  generalize pos : at_.val + unit.val * iter.count.val = upto at *
  have even := looked.even.2
  cases o with
  | none =>
    rw [stop rfl] at units
    have less : (data.val.drop upto).length < unit.val := by
      by_contra no
      rw [ite_eq_right no] at units
      simp at units
    rw [List.length_drop] at less
    have : upto = data.val.length := by
      have : (data.val.length - upto) % unit.val = 0 := by
        rw [Nat.sub_mod_eq_zero_of_mod_eq]; rw [whole,even]
      rw [Nat.mod_eq_of_lt less] at this
      omega
    rw [this] at looked
    exact Ends.ret ⟨st1,logged,_,looked⟩
  | some p =>
    obtain ⟨index,bytes⟩ := p
    obtain ⟨index_,chunks,fwd⟩ := go _ rfl
    dsimp only at index_ chunks fwd
    subst index_
    rw [chunks] at units
    have fits : ¬(data.val.drop upto).length < unit.val := by
      intro no
      rw [ite_eq_left no] at units
      simp at units
    rw [ite_eq_right fits,List.map_cons] at units
    obtain ⟨this_,units⟩ := List.cons.inj units
    rw [List.length_drop] at fits
    rw [List.drop_drop] at units
    have later : at_.val + unit.val * iter1.count.val = upto + unit.val := by rw [fwd,Nat.mul_add,← pos]; omega
    dsimp only [uncurry]
    have shorter : iter1.iter.chunks.length < iter.iter.chunks.length := by rw [chunks]; exact Nat.lt_succ_self _
    refine Returns.step ⟨_,rfl⟩ fun i first => Ends.step (all_zero inst bytes i first) fun r test => ?_
    rw [this_,unit_zero (by omega)] at test
    obtain ⟨b,_⟩ := r
    dsimp only at test
    dsimp only [uncurry]
    split
    · rename_i yes
      have zero := test.mp yes
      have most := data.property
      have quot : unit.val * (iter.count.val + 1) = unit.val * iter.count.val + unit.val := by rw [Nat.mul_add,Nat.mul_one]
      obtain ⟨i1,run1,wraps1,sum1⟩ := Straight.plusSize iter.count 1#usize (by
        have : iter.count.val + 1 ≤ unit.val * (iter.count.val + 1) := Nat.le_mul_of_pos_left _ some_
        have : (1#usize : Std.Usize).val = 1 := rfl
        omega)
      have sum1 : i1.val = iter.count.val + 1 := sum1
      obtain ⟨i2,run2,wraps2,sum2⟩ := Straight.timesSize i1 unit (by rw [sum1,Nat.mul_comm]; omega)
      rw [sum1,Nat.mul_comm,quot] at sum2
      obtain ⟨e,run3,wraps3,sum3⟩ := Straight.plusSize at_ i2 (by omega)
      simp only [run1,wraps1,run2,wraps2,run3,wraps3,lift,bind_ok]
      have ends : e.val = upto + unit.val := by omega
      have back := looked.le
      refine (cut_returns (by omega) (by omega)).step fun s' ranged => ?_
      refine Ends.step (close_step logs hashable data hash2 small some_ logged looked zero ends s' ranged (by omega)) fun t2 ⟨st2,logged,looked⟩ => ?_
      exact Ends.ret ⟨⟨st2,logged,by dsimp only; rw [later]; omega,by dsimp only; rw [later]; exact looked,by dsimp only; rw [later]; exact units⟩,shorter⟩
    · rename_i no
      exact Ends.ret ⟨⟨st1,logged,by dsimp only; rw [later]; omega,by dsimp only; rw [later]; exact looked.skip some_ (fun h => no (test.mpr h)),
        by dsimp only; rw [later]; exact units⟩,shorter⟩

/-! ## Blocks -/

theorem mask_bits (p : Nat → Bool) : ∀ n, (((List.range n).filter p).map (2 ^ ·)).sum < 2^n ∧
    ∀ j, (((List.range n).filter p).map (2 ^ ·)).sum.testBit j = (decide (j < n) && p j)
  | 0 => ⟨by simp,fun j => by simp⟩
  | n+1 => by
    obtain ⟨small,bits⟩ := mask_bits p n
    rw [List.range_succ,List.filter_append,List.map_append,List.sum_append]
    generalize (((List.range n).filter p).map (2 ^ ·)).sum = x at small bits
    have twice : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    by_cases on : p n = true
    · have : ((List.filter p [n]).map (2 ^ ·)).sum = 2^n := by simp [on]
      rw [this,Nat.add_comm]
      refine ⟨by omega,fun j => ?_⟩
      rcases Nat.lt_trichotomy j n with lt | rfl | gt
      · rw [Nat.testBit_two_pow_add_gt lt,bits]
        simp [lt,Nat.lt_succ_of_lt lt]
      · rw [Nat.testBit_two_pow_add_eq,bits]
        simp [on]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2^n + x < 2^(n+1)) (Nat.pow_le_pow_right (by decide) gt))]
        simp [show ¬j < n+1 by omega]
    · have : ((List.filter p [n]).map (2 ^ ·)).sum = 0 := by simp [on]
      rw [this,Nat.add_zero]
      refine ⟨by omega,fun j => ?_⟩
      rw [bits]
      by_cases eq : j = n
      · subst eq; simp [on]
      · simp [show j < n ↔ j < n+1 by omega]

/-- The mask of a block has a bit for each zero unit. -/
theorem zeros_sound (a : Array Std.U8 16#usize) (unit : Std.Usize) :
    Ends (wide_zeros_16 a unit) fun m => ∀ i, m.bv.getLsbD i = true ↔ i < 16 ∧ i % unit.val = 0 ∧ ∀ j < unit.val, a.val[i+j]? = some 0#u8 := by
  unfold wide_zeros_16
  refine Ends.ret fun i => ?_
  let p : Nat → Bool := fun i => decide (i % unit.val = 0 ∧ ∀ j < unit.val, (a.val[i + j]?).map (·.val) = some 0)
  have bits := (mask_bits p 16).2 i
  have small := (mask_bits p 16).1
  have : (BitVec.ofNat 64 (((List.range 16).filter p).map (2 ^ ·)).sum).getLsbD i = (decide (i < 16) && p i) := by
    rw [BitVec.getLsbD_ofNat,bits]
    by_cases lt : i < 16
    · simp [show i < 64 by omega]
    · simp [lt]
  refine (Bool.eq_iff_iff.mp this).trans ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq,p]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun j _ => ?_))
  cases a.val[i+j]? with
  | none => simp
  | some b => simp [UScalar.eq_equiv]

theorem marks_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) (unit : Std.Usize) (some_ : 0 < unit.val)
    (fits : 16 % unit.val = 0) (at_ : Std.Usize) (room : at_.val + 16 ≤ data.val.length) (mask : Std.U64)
    (marks : ∀ i, mask.bv.getLsbD i = true ↔ i < 16 ∧ i % unit.val = 0 ∧ zeroAt data.val unit.val (at_.val + i))
    (base st : List FragStage) (start : Std.Usize) (t : T) (logged : log t (base ++ st))
    (looked : Looked data.val unit.val hash2 st start.val at_.val)
    (few : base.length + data.val.length ≤ cap) :
    Ends (wide_blocks_loop0_loop0 unit inst data hash2 t start at_ mask) fun r =>
      ∃ st', log r.1 (base ++ st') ∧ Looked data.val unit.val hash2 st' r.2.val (at_.val + 16) := by
  unfold wide_blocks_loop0_loop0
  -- Every unit below d is behind us, and the mask has the zero units from there on.
  refine Ends.loops (fun x : T × Std.Usize × Std.U64 => ∃ d st', d ≤ 16 ∧ d % unit.val = 0 ∧ log x.1 (base ++ st') ∧
    Looked data.val unit.val hash2 st' x.2.1.val (at_.val + d) ∧
    ∀ i, x.2.2.bv.getLsbD i = true ↔ d ≤ i ∧ i < 16 ∧ i % unit.val = 0 ∧ zeroAt data.val unit.val (at_.val + i))
    (fun x => x.2.2.val) ?_
    ⟨0,st,by decide,Nat.zero_mod _,logged,looked,fun i => by rw [marks]; simp⟩
  rintro ⟨t1,start,mask⟩ ⟨d,st1,le,even,logged,looked,marks⟩
  dsimp only at logged looked marks
  dsimp only [uncurry]
  unfold wide_blocks_loop0_loop0.body
  -- Units without a mark stay open.
  have ahead (e : Nat) (up : e ≤ 16) (evene : e % unit.val = 0) (none_ : ∀ i, i < e → mask.bv.getLsbD i ≠ true) (de : d ≤ e) :
      Looked data.val unit.val hash2 st1 start.val (at_.val + e) := by
    have atu := looked.even.2
    have at0 : at_.val % unit.val = 0 := by
      rw [Nat.add_mod,even,Nat.add_zero,Nat.mod_mod] at atu
      exact atu
    refine ⟨looked.cut,by have := looked.le; omega,⟨looked.even.1,by rw [Nat.add_mod,at0,evene]; simp⟩,fun i lo hi eveni zero => ?_⟩
    by_cases old : i < at_.val + d
    · exact looked.open_ i lo old eveni zero
    · have here := none_ (i - at_.val) (by omega)
      rw [Ne,marks] at here
      apply here
      refine ⟨by omega,by omega,?_,by rw [show at_.val + (i - at_.val) = i by omega]; exact zero⟩
      rw [Nat.sub_mod_eq_zero_of_mod_eq]
      rw [eveni,at0]
  split
  swap
  · rename_i no
    have none_ : mask = 0#u64 := (UScalar.eq_equiv _ _).mpr (by simpa using no)
    refine Ends.ret ⟨st1,logged,ahead 16 (le_refl _) fits (fun i _ => ?_) le⟩
    rw [none_]
    simp
  · rename_i yes
    have nz : mask.bv ≠ 0 := by
      intro h
      have : mask.val = 0 := by show mask.bv.toNat = 0; rw [h]; rfl
      simp [this] at yes
    have on := ((Wasm.Marks.mem _ _).mp (Wasm.Marks.picked nz)).2
    have spot := Wasm.Marks.scalarFirst mask nz
    obtain ⟨lo,hi,evenf,zero⟩ := (marks _).mp on
    have left_ : ∀ i, (Wasm.Marks.clear mask.bv).getLsbD i = true ↔ mask.bv.getLsbD i = true ∧ Wasm.Marks.first mask.bv < i := by
      intro i
      have := Wasm.Marks.remaining nz i
      rw [Wasm.Marks.mem,Wasm.Marks.mem] at this
      constructor
      · intro h
        have lt : i < 64 := by
          by_contra no
          rw [BitVec.getLsbD_of_ge _ _ (by omega)] at h
          cases h
        exact ⟨(this.mp ⟨lt,h⟩).1.2,(this.mp ⟨lt,h⟩).2⟩
      · rintro ⟨h,gt⟩
        have lt : i < 64 := by
          by_contra no
          rw [BitVec.getLsbD_of_ge _ _ (by omega)] at h
          cases h
        exact (this.mpr ⟨⟨lt,h⟩,gt⟩).2
    have lowest : ∀ i, mask.bv.getLsbD i = true → Wasm.Marks.first mask.bv ≤ i := fun i => Wasm.Marks.before
    have cleared : ∀ m : Std.U64, m.val = mask.val - 1 → (mask &&& m).bv = Wasm.Marks.clear mask.bv := by
      intro m eq
      have pos : 1 ≤ mask.bv.toNat := by
        have : mask.bv.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
        omega
      have : m.bv = mask.bv - 1 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact pos)]
        exact eq
      show mask.bv &&& m.bv = _
      rw [this]
      rfl
    generalize Wasm.Marks.first mask.bv = f at on spot lo hi evenf zero left_ lowest
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero evenf
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero fits
    have next_ : f + unit.val ≤ 16 := by
      have : a < b := Nat.lt_of_mul_lt_mul_left (a := unit.val) (by omega)
      have := Nat.mul_le_mul_left unit.val this
      rw [Nat.succ_eq_add_one,Nat.mul_add] at this
      omega
    have most := data.property
    simp only [lift,bind_ok]
    obtain ⟨i2,run2,wraps2,sum2⟩ := Straight.plusSize at_ (UScalar.cast .Usize (core.num.U64.trailing_zeros mask)) (by rw [spot]; omega)
    rw [spot] at sum2
    obtain ⟨e,run3,wraps3,sum3⟩ := Straight.plusSize i2 unit (by omega)
    obtain ⟨m,run4,wraps4,less⟩ := Straight.minus64 mask 1#u64 (by
      have : mask.bv.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
      have : mask.val ≠ 0 := this
      have : (1#u64 : Std.U64).val = 1 := rfl
      omega)
    simp only [run2,wraps2,run3,wraps3,run4,wraps4,bind_ok]
    have open_ := ahead f (by omega) evenf (fun i lt on => absurd (lowest i on) (by omega)) lo
    have back := open_.le
    refine (cut_returns (by omega) (by omega)).step fun s ranged => ?_
    refine Ends.step (close_step logs hashable data hash2 small some_ logged open_ zero (by omega) s ranged (by omega)) fun t2 ⟨st2,logged,looked⟩ => ?_
    have less_ : (mask &&& m).val < mask.val := by
      have : (mask &&& m).val ≤ m.val := by rw [UScalar.val_and]; exact Nat.and_le_right
      have : mask.bv.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
      have : mask.val ≠ 0 := this
      have : (1#u64 : Std.U64).val = 1 := rfl
      omega
    refine Ends.ret ⟨⟨f + unit.val,st2,next_,by simp [evenf],logged,by dsimp only; rw [← Nat.add_assoc]; exact looked,fun i => ?_⟩,less_⟩
    dsimp only
    rw [show Std.U64.bv (mask &&& m) = _ from cleared m less,left_,marks]
    constructor
    · rintro ⟨⟨_,hi',eveni,zero'⟩,gt⟩
      refine ⟨?_,hi',eveni,zero'⟩
      obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero eveni
      have : a < c := Nat.lt_of_mul_lt_mul_left (a := unit.val) (by omega)
      have := Nat.mul_le_mul_left unit.val this
      rw [Nat.succ_eq_add_one,Nat.mul_add] at this
      omega
    · rintro ⟨lo',hi',eveni,zero'⟩
      exact ⟨⟨by omega,hi',eveni,zero'⟩,by omega⟩

theorem blocks_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) (unit : Std.Usize) (some_ : 0 < unit.val)
    (fits : 16 % unit.val = 0) (whole : data.val.length % unit.val = 0) (t : T) {base : List FragStage} (begins : log t base)
    (few : base.length + data.val.length ≤ cap) (wide : data.val.length + 16 ≤ Std.Usize.max) :
    Ends (wide_blocks unit inst data hash2 t) fun t' =>
      ∃ st', log t' (base ++ st') ∧ ∃ start', Looked data.val unit.val hash2 st' start' data.val.length := by
  unfold wide_blocks
  refine Ends.step (mid := fun r : T × Std.Usize × Std.Usize => ∃ st', log r.1 (base ++ st') ∧
      Looked data.val unit.val hash2 st' r.2.1.val r.2.2.val ∧ r.2.2.val ≤ data.val.length) ?_ ?_
  · unfold wide_blocks_loop0
    refine Ends.loops (fun x : T × Std.Usize × Std.Usize => ∃ st', log x.1 (base ++ st') ∧
        Looked data.val unit.val hash2 st' x.2.1.val x.2.2.val ∧ x.2.2.val ≤ data.val.length) (fun x => data.val.length - x.2.2.val) ?_
      ⟨[],by rw [List.append_nil]; exact begins,⟨⟨rfl,fun k f at_ => by simp at at_⟩,le_refl _,⟨Nat.zero_mod _,Nat.zero_mod _⟩,fun i _ lt => absurd lt (Nat.not_lt_zero _)⟩,Nat.zero_le _⟩
    rintro ⟨t1,start,at_⟩ ⟨st1,logged,looked,within⟩
    dsimp only at logged looked within
    dsimp only [uncurry]
    unfold wide_blocks_loop0.body
    obtain ⟨i,run,wraps,sum⟩ := Straight.plusSize at_ 16#usize (by have : (16#usize : Std.Usize).val = 16 := rfl; omega)
    have ends : i.val = at_.val + 16 := sum
    simp only [run,wraps,lift,bind_ok]
    split
    swap
    · exact Ends.ret ⟨st1,logged,looked,within⟩
    rename_i top
    have top : i.val ≤ data.val.length := by simpa [UScalar.le_equiv] using top
    have go : Ends (do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data { start := at_, «end» := i }
        let r ← core.array.TryFromSharedArraySlice.try_from 16#usize s
        let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
        let mask ← wide_zeros_16 a unit
        wide_blocks_loop0_loop0 unit inst data hash2 t1 start at_ mask) fun r =>
          ∃ st', log r.1 (base ++ st') ∧ Looked data.val unit.val hash2 st' r.2.val i.val := by
      refine (cut_returns (by omega) top).step fun s ranged => ?_
      obtain ⟨le,_,bytes⟩ := range_cut s ranged
      have long : s.val.length = 16 := by rw [bytes]; simp; omega
      refine Ends.step (mid := fun a : core.result.Result (Array Std.U8 16#usize) core.array.TryFromSliceError => ∃ b, a = .Ok b ∧ b.val = s.val) ?_
        fun r ⟨a,is,same⟩ => ?_
      · unfold core.array.TryFromSharedArraySlice.try_from
        rw [dite_eq_left (UScalar.eq_of_val_eq (by simpa using long))]
        exact Ends.ret ⟨_,rfl,by simp⟩
      subst is
      refine Returns.step (m := core.result.Result.unwrap core.fmt.DebugTryFromSliceError (.Ok a)) ⟨a,rfl⟩ fun a' got_ => ?_
      obtain rfl : a = a' := by simpa [core.result.Result.unwrap] using got_
      refine Ends.step (zeros_sound a unit) fun mask masked => ?_
      have marks : ∀ i, mask.bv.getLsbD i = true ↔ i < 16 ∧ i % unit.val = 0 ∧ zeroAt data.val unit.val (at_.val + i) := by
        intro j
        rw [masked j]
        refine and_congr_right fun lt => and_congr_right fun even => forall₂_congr fun k lk => ?_
        obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero even
        obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero fits
        have : x < b := Nat.lt_of_mul_lt_mul_left (a := unit.val) (by omega)
        have := Nat.mul_le_mul_left unit.val this
        rw [Nat.succ_eq_add_one,Nat.mul_add] at this
        rw [same,bytes,List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_assoc]
      rw [ends]
      exact marks_sound logs hashable data hash2 small unit some_ fits at_ (by omega) mask marks _ st1 start t1 logged looked few
    obtain ⟨r',five,st2,logged,looked⟩ := go
    refine ⟨.cont (r'.1,r'.2,i),?_,⟨st2,logged,looked,top⟩,by dsimp only; omega⟩
    obtain ⟨s,one,five⟩ := bound five
    obtain ⟨r,two,five⟩ := bound five
    obtain ⟨a,three,five⟩ := bound five
    obtain ⟨mask,four,five⟩ := bound five
    simp only [one,two,three,four,five,bind_ok,uncurry]
  · rintro ⟨t1,start,at_⟩ ⟨st1,logged,looked,within⟩
    exact scalar_sound logs hashable data hash2 small unit some_ whole _ st1 start at_ t1 logged looked within few

theorem wide_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32) (unit : Std.Usize) (some_ : 0 < unit.val)
    (whole : data.val.length % unit.val = 0) (t : T) {base : List FragStage} (begins : log t base)
    (few : base.length + data.val.length ≤ cap) (wide : data.val.length + 16 ≤ Std.Usize.max) :
    Ends (wide_strings inst data unit hash2 t) fun t' =>
      ∃ st', log t' (base ++ st') ∧ ∃ start', Looked data.val unit.val hash2 st' start' data.val.length := by
  have plain : Ends (wide_scalar inst data unit 0#usize 0#usize hash2 t) fun t' =>
      ∃ st', log t' (base ++ st') ∧ ∃ start', Looked data.val unit.val hash2 st' start' data.val.length :=
    scalar_sound logs hashable data hash2 small unit some_ whole base [] 0#usize 0#usize t (by rw [List.append_nil]; exact begins)
      ⟨⟨rfl,fun k f at_ => by simp at at_⟩,le_refl _,⟨Nat.zero_mod _,Nat.zero_mod _⟩,fun i _ lt => absurd lt (Nat.not_lt_zero _)⟩ (Nat.zero_le _) few
  unfold wide_strings
  dsimp only
  split
  · split
    · rename_i two
      have : unit = 2#usize := (UScalar.eq_equiv _ _).mpr two
      subst this
      exact blocks_sound logs hashable data hash2 small _ some_ (by decide) whole t begins few wide
    · rename_i four
      have : unit = 4#usize := (UScalar.eq_equiv _ _).mpr four
      subst this
      exact blocks_sound logs hashable data hash2 small _ some_ (by decide) whole t begins few wide
    · exact plain
  · exact plain

/-- Data that ends with a NUL has a view of its strings. -/
theorem new_opens {data : Slice Std.U8} (last : data.val[data.val.length - 1]? = some 0#u8) :
    Ends (bald_binary_read.nul_strings.NulStrings.new data) fun o => o = some data := by
  unfold bald_binary_read.nul_strings.NulStrings.new
  have some_ : data.val.getLast? = some 0#u8 := by rw [List.getLast?_eq_getElem?]; exact last
  simp only [core.slice.Slice.last,some_,bind_ok,core.option.PartialEqOption.eq]
  refine Returns.step (m := core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU8 0#u8 0#u8) ⟨true,rfl⟩ fun b yes => ?_
  obtain rfl : true = b := by
    have : core.cmp.impls.PartialEqShared.eq core.cmp.PartialEqU8 0#u8 0#u8 = ok true := rfl
    rw [this] at yes; simpa using yes
  exact ⟨some data,rfl,rfl⟩

/-- A mergeable section falls into its strings or constants. -/
theorem split_sound {T : Type} {inst : core.ops.function.FnMut T (Std.U64 × Std.U64 × Std.U32) Unit} {log : T → List FragStage → Prop} {cap : Nat}
    (logs : Logs inst log cap) (hashable : Hashable (σ := σ)) (data : Slice Std.U8) (strings hash2 : Bool) (unit : Std.Usize) (some_ : 0 < unit.val)
    (filled : 0 < data.val.length) (small : data.val.length < 2^32) (whole : data.val.length % unit.val = 0)
    (ends : strings = true → zeroAt data.val unit.val (data.val.length - unit.val)) (t : T) {base : List FragStage} (begins : log t base)
    (few : base.length + data.val.length ≤ cap) (wide : data.val.length + 16 ≤ Std.Usize.max) :
    Ends (split inst data strings unit hash2 t) fun r => r.1 = true ∧
      ∃ st, log r.2 (base ++ st) ∧ Cut data.val strings unit.val hash2 st data.val.length := by
  have big : unit.val ≤ data.val.length := Nat.le_of_dvd filled (Nat.dvd_of_mod_eq_zero whole)
  unfold split
  cases strings with
  | false =>
    rw [ite_eq_right (by simp)]
    have most : (core.cmp.impls.OrdUsize.max unit 1#usize).val = unit.val := by
      simp [core.cmp.impls.OrdUsize.max]
      (split <;> simp_all); omega
    simp only [lift,bind_ok]
    generalize core.cmp.impls.OrdUsize.max unit 1#usize = u at most
    obtain ⟨n,quotient,eq⟩ := UScalar.div_spec (Slice.len data) (y := u) (by omega)
    refine Returns.step ⟨n,quotient⟩ fun n' again => ?_
    obtain rfl : n = n' := by rw [quotient] at again; simpa using again
    have count : data.val.length = u.val * n.val := by
      have len : (Slice.len data).val = data.val.length := by simp
      rw [eq,len,most,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
    refine Ends.step (constants_sound logs hashable data hash2 u (by omega) small n count t begins few) fun t' cut => Ends.ret ⟨rfl,?_⟩
    rwa [most] at cut
  | true =>
    rw [ite_eq_left rfl]
    have ends := ends rfl
    have last : data.val[data.val.length - 1]? = some 0#u8 := by
      have := ends (unit.val - 1) (by omega)
      rwa [show data.val.length - unit.val + (unit.val - 1) = data.val.length - 1 by omega] at this
    refine Ends.step (mid := fun o => o = some data) (new_opens last) fun o opened => ?_
    subst opened
    · dsimp only
      split
      · refine Ends.step (wide_sound logs hashable data hash2 small unit some_ whole t begins few wide) fun t' ⟨st,logged,start,looked⟩ => Ends.ret ?_
        exact ⟨rfl,st,logged,looked.done some_ big ends⟩
      · rename_i one
        have one : unit.val = 1 := by
          have : ¬(1#usize : Std.Usize).val < unit.val := by simpa [UScalar.lt_equiv] using one
          have : ¬1 < unit.val := this
          omega
        rw [one] at ends big ⊢
        split
        · refine Returns.step ⟨_,rfl⟩ fun i first => Returns.step ?_ fun iter second => ?_
          · obtain ⟨e,run,_⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
              (core.iter.traits.iterator.IteratorSliceIter Std.U8) i)
            exact ⟨e,run⟩
          have first := start_slice data i first
          have place := start_count _ i iter second
          refine Ends.step (short_sound logs hashable data hash2 small iter (by rw [place,first]) (by
            obtain ⟨e,run,_,eq⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
              (core.iter.traits.iterator.IteratorSliceIter Std.U8) i)
            rw [second] at run
            have : iter = e := by simpa using run
            rw [this,eq]) t begins few) fun t' ⟨st,logged,start,looked⟩ => Ends.ret ?_
          exact ⟨rfl,st,logged,looked.done (by decide) big ends⟩
        · exact Ends.step (strings_sound logs hashable data hash2 small _ (by simp) t begins (fun _ => last) few) fun t' cut => Ends.ret ⟨rfl,cut⟩

#print axioms split_sound
end bald_layout_bin_merge_dedup
