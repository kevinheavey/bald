import MergeDeal
import MergeParts
import ParLaws

/-! A scan of a large string section by several workers. Whatever the
schedule, it finds the strings that one worker finds. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_parts bald_layout_bin_merge_scan
variable {σ : Type} [Foreign σ]

theorem push_sound {shards : Std.Usize} (some_ : 0 < shards.val) (p : Part shards) (f : FragStage) (c : Counted p)
    (small : p.fragments.val.length + 1 < 2^32) (fits : p.fragments.val.length < Std.Usize.max) :
    Ends (p.push f) fun q => q.range = p.range ∧ q.fragments.val = p.fragments.val ++ [f] ∧ Counted q := by
  unfold Part.push
  refine (shard_returns shards f.h some_).step fun s shard => ?_
  have shard := shard_value shards f some_ s shard
  have low := shard_small shards.val f some_
  obtain ⟨n,hn,vn⟩ := c _ low
  have wide : p.counts.val.length = shards.val := p.counts.property
  refine (read_array (by omega)).step fun i idx => ?_
  have idx := at_array i idx
  rw [shard,hn] at idx
  cases idx
  have few := before_le (shardOf shards.val) p.fragments.val (shardOf shards.val f) p.fragments.val.length
  have last : (p.fragments.val ++ [f])[p.fragments.val.length]? = some f := by simp
  have each (s : Nat) : before (shardOf shards.val) (p.fragments.val ++ [f]) s (p.fragments.val ++ [f]).length =
      before (shardOf shards.val) p.fragments.val s p.fragments.val.length + if shardOf shards.val f = s then 1 else 0 := by
    rw [show (p.fragments.val ++ [f]).length = p.fragments.val.length + 1 by simp,before_step last,before_left _ _ _ _ (le_refl _)]
  obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 n 1#u32 (by have : (1#u32 : Std.U32).val = 1 := rfl; scalar_tac)
  simp only [run,wraps,lift,bind_ok]
  refine (write_array (by omega)).step fun a set_ => (push_returns fits).step fun v more => Ends.ret ?_
  obtain ⟨room_,seta⟩ := set_array a set_
  have more := pushed v more
  refine ⟨rfl,more,fun t lt => ?_⟩
  dsimp only
  rw [seta,shard,List.getElem?_set,more,each]
  by_cases eq : shardOf shards.val f = t
  · subst eq
    exact ⟨z,by rw [ite_eq_left rfl,ite_eq_left (by rw [shard] at room_; exact room_)],by rw [sum,vn]; simp⟩
  · obtain ⟨m,hm,vm⟩ := c t lt
    exact ⟨m,by simp [eq,hm],by rw [vm]; simp [eq]⟩

/-- The bytes of a range. -/
def bytesOf (data : List Std.U8) (p : Nat × Nat) : List Std.U8 := (data.drop p.1).take (p.2 - p.1)

/-- A worker finds the strings of its range, which ends with a NUL. -/
theorem scan_part_sound {T : Type} {shards : Std.Usize} (some_ : 0 < shards.val) (inst : core.ops.function.Fn T Std.U64 Unit) (data : Slice Std.U8)
    (p : Part shards) (hash2 : Bool) (estimate : T) (empty : p.fragments.val = []) (c : Counted p) (small : data.val.length < 2^32)
    (hashable : Hashable (σ := σ)) (estimates : ∀ h, Returns (inst.call estimate h)) (order : p.range.start.val < p.range.end.val) (inside : p.range.end.val ≤ data.val.length) (ends : data.val[p.range.end.val - 1]? = some 0#u8) :
    Ends (scan_part inst data p hash2 estimate) fun q => q.range = p.range ∧ Counted q ∧
      Cut (bytesOf data.val (p.range.start.val,p.range.end.val)) true 1 hash2 q.fragments.val (p.range.end.val - p.range.start.val) := by
  generalize from_ : p.range.start = a at *
  generalize upto_ : p.range.end = b at *
  have at_ (i : Nat) (lt : i < b.val - a.val) : (bytesOf data.val (a.val,b.val))[i]? = data.val[a.val + i]? := by
    unfold bytesOf
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
  have long : (bytesOf data.val (a.val,b.val)).length = b.val - a.val := by
    unfold bytesOf
    rw [List.length_take,List.length_drop]
    dsimp only
    omega
  unfold scan_part
  refine Ends.step (mid := fun r => r = p.range) ⟨p.range,by simp [Part.impl.range,core.ops.range.CloneRange.clone],rfl⟩ fun r copied => ?_
  subst copied
  rw [from_,upto_]
  unfold scan_part_loop
  refine Ends.loops (fun x : Part shards × Std.Usize => x.1.range = p.range ∧ Counted x.1 ∧ a.val ≤ x.2.val ∧ x.2.val ≤ b.val ∧
      x.1.fragments.val.length ≤ x.2.val - a.val ∧ Cut (bytesOf data.val (a.val,b.val)) true 1 hash2 x.1.fragments.val (x.2.val - a.val))
    (fun x => b.val - x.2.val) ?_
    ⟨rfl,c,le_refl _,Nat.le_of_lt order,by simp [empty],by rw [empty]; exact ⟨by simp [startOf],fun k f at_ => by simp at at_⟩⟩
  rintro ⟨q,start⟩ ⟨same,counted_,low,high,few,cut⟩
  dsimp only at same counted_ low high few cut
  dsimp only [uncurry]
  unfold scan_part_loop.body
  split
  swap
  · rename_i no
    have : start.val = b.val := by
      have : ¬start.val < b.val := by simpa [UScalar.lt_equiv] using no
      omega
    rw [this] at cut
    refine Ends.ret ?_
    exact ⟨same,counted_,cut⟩
  rename_i yes
  have yes : start.val < b.val := by simpa [UScalar.lt_equiv] using yes
  refine (suffix_returns (by omega)).step fun s from_ => ?_
  obtain ⟨_,bytes⟩ := suffix_cut s from_
  refine (first_returns hashable (n := b.val - 1 - start.val) (by
    rw [bytes,List.getElem?_drop,show start.val + (b.val - 1 - start.val) = b.val - 1 by omega]; exact ends)).step fun r first => ?_
  obtain ⟨n,len,zero,open_,hashed⟩ := first_sound r first
  obtain ⟨l,h,h2⟩ := r
  dsimp only at len hashed ⊢
  simp only [lift,bind_ok]
  rw [bytes,List.getElem?_drop] at zero
  -- The range ends with a NUL, so no string goes past it.
  have within : start.val + n < b.val := by
    by_contra far
    refine open_ (b.val - 1 - start.val) (by omega) ?_
    rw [bytes,List.getElem?_drop,show start.val + (b.val - 1 - start.val) = b.val - 1 by omega]
    exact ends
  have most := data.property
  refine Ends.step (push_sound some_ q _ counted_ (by omega) (by omega)) fun q1 ⟨same1,more,counted1⟩ => (estimates h).step fun _ _ => ?_
  obtain ⟨e,run,wraps,sum⟩ := Straight.plusSize start l (by omega)
  simp only [run,wraps,bind_ok]
  have cast : (UScalar.cast .U32 l).val = n + 1 := by
    rw [UScalar.cast_val_eq,len]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) small)
  refine Ends.ret ⟨⟨same1.trans same,counted1,by dsimp only; omega,by dsimp only; omega,by
    dsimp only; rw [more,List.length_append]; simp only [List.length_cons,List.length_nil]; omega,?_⟩,by dsimp only; omega⟩
  dsimp only
  have part_ : ((bytesOf data.val (a.val,b.val)).drop (start.val - a.val)).take (n + 1) = s.val.take (n + 1) := by
    unfold bytesOf
    dsimp only
    rw [List.drop_take,List.drop_drop,show a.val + (start.val - a.val) = start.val by omega,List.take_take,Nat.min_eq_left (by omega),bytes]
  have := cut.push ⟨h,h2,UScalar.cast .U32 l⟩ ⟨by dsimp only; omega,by dsimp only; omega,Nat.mod_one _,Nat.mod_one _,by
    rw [ite_eq_left rfl]
    dsimp only
    rw [cast]
    refine ⟨zero_one.mpr ?_,fun i lo hi _ no => ?_⟩
    · rw [at_ _ (by omega),show a.val + (start.val - a.val + (n + 1) - 1) = start.val + n by omega]
      exact zero
    · have := open_ (a.val + i - start.val) (by omega)
      rw [bytes,List.getElem?_drop,show start.val + (a.val + i - start.val) = a.val + i by omega] at this
      have no := zero_one.mp no
      rw [at_ _ (by omega)] at no
      exact this no⟩ (by dsimp only; rw [cast,part_]; exact hashed)
  rw [more,show e.val - a.val = start.val - a.val + (n + 1) by omega]
  rwa [cast] at this

/-- The closure of a scan does this for each range that it gets. -/
def Scans {T : Type} {shards : Std.Usize} (inst : core.ops.function.Fn T (Part shards) (Part shards)) (scan : T) (data : List Std.U8) (hash2 : Bool) : Prop :=
  ∀ p : Part shards, p.fragments.val = [] → Counted p → p.range.start.val < p.range.end.val → p.range.end.val ≤ data.length →
    data[p.range.end.val - 1]? = some 0#u8 → Ends (inst.call scan p) fun q => q.range = p.range ∧ Counted q ∧
      Cut (bytesOf data (p.range.start.val,p.range.end.val)) true 1 hash2 q.fragments.val (p.range.end.val - p.range.start.val)

theorem empty_counted {shards : Std.Usize} (r : core.ops.range.Range Std.Usize) (n : Std.Usize) :
    Counted (⟨r,alloc.vec.Vec.with_capacity FragStage n,Array.repeat shards 0#u32⟩ : Part shards) :=
  fun s lt => ⟨0#u32,by simp [Array.repeat,lt],by simp [alloc.vec.Vec.with_capacity,before]⟩

/-- The parts of a section that some workers scanned are one scan of it. -/
theorem parts_scanned {T : Type} {shards : Std.Usize} (inst : core.ops.function.Fn T (Part shards) (Part shards)) (scan_ : T) (par : bald_par.Par)
    (strings : Slice Std.U8) (hash2 : Bool) (scans : Scans inst scan_ strings.val hash2)
    (wide : strings.val.length + 2^19 ≤ Std.Usize.max) (ends : strings.val ≠ [] → strings.val[strings.val.length - 1]? = some 0#u8) :
    Ends (scan inst par strings scan_) fun parts => (∀ p ∈ parts.val, Counted p) ∧ Follows 0 parts.val ∧
      Cut strings.val true 1 hash2 (together parts.val) strings.val.length := by
  unfold scan
  have shifted := Straight.shl (512#usize : Std.Usize) (10#i32 : Std.I32)
    ⟨by decide,by have := System.Platform.numBits_eq; show (10 : Nat) < System.Platform.numBits; omega⟩
  refine Returns.step ⟨_,show PART = _ from by unfold PART; exact shifted⟩ fun size part_size => ?_
  have size_ : size.val = 2^19 := by
    unfold PART at part_size
    have : (512#usize : Std.Usize) <<< (10#i32 : Std.I32) = ok size := part_size
    rw [Straight.shl _ _ ⟨by decide,by have := System.Platform.numBits_eq; show (10 : Nat) < System.Platform.numBits; omega⟩] at this
    have this : (⟨(512#usize : Std.Usize).bv <<< 10⟩ : Std.Usize) = size := by simpa using this
    rw [← this]
    show ((512#usize : Std.Usize).bv <<< 10).toNat = _
    rw [BitVec.toNat_shiftLeft]
    exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> · show _ < 2 ^ System.Platform.numBits; rw [h]; decide)
  refine Ends.step (cut_sound strings size (by omega) (by omega) ends) fun ranges runs => ?_
  unfold scan_parts
  refine Ends.step (mid := fun ii => ii = ⟨par,ranges⟩) ⟨_,rfl,rfl⟩ fun ii eq => ?_
  subst eq
  refine Ends.step (mid := fun ml => ml = ⟨⟨par,ranges⟩⟩) ⟨_,rfl,rfl⟩ fun ml eq => ?_
  subst eq
  refine Ends.step (mid := fun m => m = ⟨⟨⟨par,ranges⟩⟩,scan_⟩) ⟨_,rfl,rfl⟩ fun m eq => ?_
  subst eq
  -- Each range that `cut` gives can be scanned.
  have fine : ∀ (rs : List (core.ops.range.Range Std.Usize)) (s e : Nat), Adjoin strings.val s (rs.map span) e →
      ∀ r ∈ rs, r.start.val < r.end.val ∧ r.end.val ≤ strings.val.length ∧ strings.val[r.end.val - 1]? = some 0#u8 := by
    intro rs
    induction rs with
    | nil => intro _ _ _ r mr; cases mr
    | cons r rs ih =>
      intro s e runs q mq
      obtain ⟨_,lt,le,nul,runs⟩ := runs
      rcases List.mem_cons.mp mq with rfl | mq
      · exact ⟨lt,le,nul⟩
      · exact ih _ e runs q mq
  have one_ (r : core.ops.range.Range Std.Usize) (lt : r.start.val < r.end.val) (le : r.end.val ≤ strings.val.length)
      (nul : strings.val[r.end.val - 1]? = some 0#u8) : Ends (scan_parts.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePart.call inst scan_ r)
        fun q => q.range = r ∧ Counted q ∧ Cut (bytesOf strings.val (r.start.val,r.end.val)) true 1 hash2 q.fragments.val (r.end.val - r.start.val) := by
    unfold scan_parts.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePart.call
    obtain ⟨d,b1,b2,_⟩ := Straight.minusSize r.end r.start (Nat.le_of_lt lt)
    obtain ⟨n,quotient,_⟩ := UScalar.div_spec d (y := 32#usize) (by decide)
    simp only [b1,b2,lift,bind_ok]
    refine Ends.step (mid := fun _ => True) ⟨n,quotient,trivial⟩ fun n _ => ?_
    exact scans _ (by simp [alloc.vec.Vec.with_capacity]) (empty_counted r n) lt le nul
  obtain ⟨_,all,paired⟩ := ParLaws.each_ok ((scan_parts.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePart inst).call scan_) (fun _ _ => True) ranges.val
    fun r mr => by
      obtain ⟨lt,le,nul⟩ := fine ranges.val 0 _ runs r mr
      obtain ⟨y,run,_⟩ := one_ r lt le nul
      exact ⟨y,run,trivial⟩
  refine Returns.ends (returns_imp (ParLaws.collect_ok (ParLaws.gives_map _ scan_ (ParLaws.gives_vec par ranges) all) (by
    rw [← paired.length_eq]; exact ranges.property)) fun _ h => h.1) fun parts ran => ?_
  have each := ParLaws.collect_map (ParLaws.gives_vec par ranges) _ scan_ ran
  -- Follow the ranges and their parts together.
  have go : ∀ (rs : List (core.ops.range.Range Std.Usize)) (ps : List (Part shards)) (s e : Nat), Adjoin strings.val s (rs.map span) e →
      bald_par.each ((scan_parts.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePart inst).call scan_) rs = ok ps →
      (∀ p ∈ ps, Counted p) ∧ Follows s ps ∧
        List.Forall₂ (fun p st => Cut ((strings.val.drop p.1).take (p.2 - p.1)) true 1 hash2 st (p.2 - p.1)) (rs.map span) (ps.map (·.fragments.val)) := by
    intro rs
    induction rs with
    | nil =>
      intro ps s e _ run
      obtain rfl : [] = ps := by simpa [bald_par.each] using run
      exact ⟨by simp,trivial,.nil⟩
    | cons r rs ih =>
      intro ps s e runs run
      obtain ⟨at_,lt,le,nul,runs⟩ := runs
      unfold bald_par.each at run
      obtain ⟨p,one,run⟩ := bound run
      obtain ⟨rest,two,run⟩ := bound run
      obtain rfl : p :: rest = ps := by simpa using run
      obtain ⟨counted_,follows,cuts⟩ := ih rest _ e runs two
      obtain ⟨range_,mine,cut⟩ := (one_ r lt le nul).gives' p one
      have total := cut.total
      refine ⟨by simpa using ⟨mine,counted_⟩,⟨by rw [range_]; exact at_,?_⟩,.cons cut cuts⟩
      rw [total]
      have : s = r.start.val := at_.symm
      rw [show s + (r.end.val - r.start.val) = r.end.val by have lt : r.start.val < r.end.val := lt; omega]
      exact follows
  obtain ⟨counted_,follows,cuts⟩ := go ranges.val parts.val 0 _ runs each
  refine ⟨counted_,follows,?_⟩
  have := whole (a := []) runs cuts ⟨rfl,fun k f at_ => by simp at at_⟩
  rwa [List.nil_append,← List.flatMap_def] at this

/-- Bald's closure is `scan_part`. -/
theorem scan_part_scans {T U : Type} {shards : Std.Usize} (some_ : 0 < shards.val) (inst : core.ops.function.Fn T Std.U64 Unit) (estimate : T)
    (data : Slice Std.U8) (hash2 : Bool) (small : data.val.length < 2^32)
    (hashable : Hashable (σ := σ)) (estimates : ∀ h, Returns (inst.call estimate h)) (closure : core.ops.function.Fn U (Part shards) (Part shards)) (scan_ : U)
    (calls : ∀ p, closure.call scan_ p = scan_part inst data p hash2 estimate) : Scans closure scan_ data.val hash2 := by
  intro p empty c order inside ends
  rw [calls]
  exact scan_part_sound some_ inst data p hash2 estimate empty c small hashable estimates order inside ends



/-- The parallel route: a scan in parts, then the sort of the parts. It gives a good scan of
the section's strings, as `strings_sound` and `bucket_sound` say of one worker. -/
theorem parallel_sound {T : Type} {shards : Std.Usize} (n : Std.Usize) (storage : bald_input_storage.LinkStorage) (some_ : 0 < shards.val)
    (most : shards.val ≤ 32) (offsets : n.val = shards.val + 1) (inst : core.ops.function.Fn T (Part shards) (Part shards)) (scan_ : T) (par : bald_par.Par)
    (strings : Slice Std.U8) (hash2 : Bool) (scans : Scans inst scan_ strings.val hash2) (small : strings.val.length < 2^32)
    (wide : strings.val.length + 2^19 ≤ Std.Usize.max) (ends : strings.val ≠ [] → strings.val[strings.val.length - 1]? = some 0#u8) :
    Ends (do let parts ← scan inst par strings scan_; bucket n par storage (alloc.vec.Vec.deref parts)) fun sec =>
      ∃ st, Cut strings.val true 1 hash2 st strings.val.length ∧ GoodScan sec st (shardOf shards.val) := by
  refine Ends.step (parts_scanned inst scan_ par strings hash2 scans wide ends) fun parts ⟨counted_,follows,cut⟩ => ?_
  have deref : (alloc.vec.Vec.deref parts).val = parts.val := by simp [alloc.vec.Vec.deref]
  have good := parts_sound n par storage (alloc.vec.Vec.deref parts) some_ most offsets (by rw [deref]; exact counted_) (by rw [deref]; exact follows)
    (by rw [deref]; have := cut.short; omega) (by rw [deref,cut.total]; exact small)
  rw [deref] at good
  exact good.imp fun sec h => ⟨_,cut,h⟩

/-- A section can be cut in only one way, so both routes have the same fragments. -/
theorem cut_unique {data : List Std.U8} {strings hash2 : Bool} {u upto : Nat} {a b : List FragStage} (some_ : 0 < u)
    (one : Cut data strings u hash2 a upto) (two : Cut data strings u hash2 b upto) : a = b := by
  have same (k : Nat) (begins : startOf a k = startOf b k) (f g : FragStage) (af : a[k]? = some f) (bg : b[k]? = some g) : f = g := by
    obtain ⟨p,s,sb,hs,hs2⟩ := one.pieces k f af
    obtain ⟨q,t,tb,ht,ht2⟩ := two.pieces k g bg
    rw [← begins] at q tb
    have len : f.len.val = g.len.val := by
      cases strings with
      | false =>
        have x := p.shape
        have y := q.shape
        simp only [Bool.false_eq_true,ite_false] at x y
        omega
      | true =>
        have x := p.shape
        have y := q.shape
        simp only [ite_true] at x y
        -- The shorter string would end inside the longer one.
        have go {m n : Nat} (mu : m % u = 0) (nu : n % u = 0) (mp : 0 < m) (lt : m < n) (zero : zeroAt data u (startOf a k + m - u))
            (none_ : ∀ i, startOf a k ≤ i → i + u < startOf a k + n → i % u = 0 → ¬zeroAt data u i) : False := by
          have big : u ≤ m := Nat.le_of_dvd mp (Nat.dvd_of_mod_eq_zero mu)
          refine none_ _ (by omega) (by omega) ?_ zero
          rw [show startOf a k + m - u = startOf a k + (m - u) by omega,Nat.add_mod,p.start,Nat.sub_mod_eq_zero_of_mod_eq (by simp [mu])]
          simp
        rcases Nat.lt_trichotomy f.len.val g.len.val with lt | eq | lt
        · exact (go p.length q.length p.some_ lt x.1 y.2).elim
        · exact eq
        · exact (go q.length p.length q.some_ lt y.1 x.2).elim
    have : t = s := Slice.ext _ _ (by rw [sb,tb,len])
    subst this
    obtain ⟨h,h2,l⟩ := f
    obtain ⟨h',h2',l'⟩ := g
    dsimp only at hs hs2 ht ht2 len
    rw [hs] at ht
    obtain rfl : h = h' := by simpa using ht
    obtain rfl : l = l' := (UScalar.eq_equiv _ _).mpr len
    cases hash2 with
    | true =>
      simp only [ite_true] at hs2 ht2
      rw [hs2] at ht2
      obtain rfl : h2 = h2' := by simpa using ht2
      rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hs2 ht2
      rw [hs2,ht2]
  have go : ∀ k, k ≤ a.length → startOf a k = startOf b k ∧ ∀ j < k, a[j]? = b[j]? := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl,fun j lt => absurd lt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro le
      obtain ⟨begins,before_⟩ := ih (by omega)
      have at_ : a[k]? = some a[k] := List.getElem?_eq_getElem le
      have room_ : k < b.length := by
        by_contra out
        have ends := start_mono b (show b.length ≤ k by omega)
        have := start_mono a le
        have := (one.pieces k _ at_).1.some_
        have := start_step at_
        have := one.total
        have := two.total
        omega
      have at' : b[k]? = some b[k] := List.getElem?_eq_getElem room_
      have eq := same k begins _ _ at_ at'
      refine ⟨by rw [start_step at_,start_step at',begins,eq],fun j lt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
      · exact before_ j lt
      · rw [at_,at',eq]
  obtain ⟨begins,all⟩ := go _ (le_refl _)
  have lens : a.length = b.length := by
    refine le_antisymm ?_ ?_
    · by_contra out
      have := all b.length (by omega)
      rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_none (le_refl _)] at this
      simp at this
    · by_contra out
      have at' : b[a.length]? = some b[a.length] := List.getElem?_eq_getElem (by omega)
      have := (two.pieces _ _ at').1.some_
      have := start_step at'
      have := start_mono b (show a.length + 1 ≤ b.length by omega)
      have := one.total
      have := two.total
      omega
  refine List.ext_getElem? fun k => ?_
  by_cases lt : k < a.length
  · exact all k lt
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

#print axioms scan_part_sound
#print axioms scan_part_scans
#print axioms parallel_sound
#print axioms cut_unique
#print axioms parts_scanned
end bald_layout_bin_merge_dedup
