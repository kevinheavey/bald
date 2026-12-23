import MergeSplit

/-! That the index over the starts of a section's fragments can be built. It has
an entry for each 64 bytes. In the compact form an entry is 16 bits wide and
counts from the first entry of its block. Each fragment has a byte, so a block
of 16 KiB never needs more. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_merge_radix
variable {σ : Type} [Foreign σ]

/-- Each fragment starts after the one before it. -/
def Grows (off : Nat → Nat) (n : Nat) : Prop := ∀ k, k + 1 < n → off k < off (k+1)

theorem Grows.far {off : Nat → Nat} {n : Nat} (h : Grows off n) {a b : Nat} (le : a ≤ b) (lt : b < n) : off a + (b - a) ≤ off b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            simp
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le le) with less | rfl
    · have := ih (by omega) (by omega)
      have := h b lt
      omega
    · simp

/-- The state of the index when the first n fragments, up to `last`, have been seen
and the fragments below `known` have a known start. -/
structure Entries (r : OrderedRadix) (off : Nat → Nat) (last known : Nat) : Prop where
  fine : r.fine.val.length ≤ r.next_bucket.val
  coarse : r.coarse.val.length ≤ r.next_bucket.val
  wide : r.wide.val.length ≤ r.next_bucket.val
  reached : off last ≤ r.next_bucket.val * 64
  small : r.next_bucket.val ≤ 2^27
  base : r.compact = true → r.next_bucket.val % 256 ≠ 0 → r.base.val ≤ last ∧ r.base.val + 1 < known ∧ r.next_bucket.val / 256 * 256 * 64 < off (r.base.val + 1)

theorem blocks : BLOCK_BUCKETS = 256#usize := by unfold BLOCK_BUCKETS; rfl
theorem shift_ : FRAG_BUCKET_SHIFT = 6#u32 := by unfold FRAG_BUCKET_SHIFT; rfl

/-- The shape of the compact form: a base for each 256 entries, and each entry gives
the number of a fragment. -/
structure Blocks (r : OrderedRadix) : Prop where
  fine : r.fine.val.length = r.next_bucket.val
  coarse : r.coarse.val.length = (r.next_bucket.val + 255) / 256
  base : r.next_bucket.val % 256 ≠ 0 → r.coarse.val[r.next_bucket.val / 256]? = some r.base
  sums : ∀ (i : Nat) (c : Std.U32) (f : Std.U16), r.coarse.val[i / 256]? = some c → r.fine.val[i]? = some f → c.val + f.val < 2^32

theorem Blocks.again {r : OrderedRadix} (h : Blocks r) (last : Option (Std.U32 × Std.U32)) : Blocks { r with last } :=
  ⟨h.fine,h.coarse,h.base,h.sums⟩

theorem same_block {n : Nat} (ne : (n + 1) % 256 ≠ 0) : (n + 1) / 256 = n / 256 := by omega

/-- One more entry, for a bucket that starts no later than the next fragment. -/
theorem assign_ends {r : OrderedRadix} {off : Nat → Nat} {last known : Nat} (h : Entries r off last known) (grows : Grows off known)
    (blocks_ : r.compact = true → Blocks r) (seen : last < known) (p : Std.U32) (is : p.val = last) (room : r.next_bucket.val < 2^27)
    (next_ : last + 1 < known ∧ r.next_bucket.val * 64 < off (last + 1) ∨ r.next_bucket.val * 64 = off last) :
    Ends (OrderedRadix.assign r p) fun r' => r'.next_bucket.val = r.next_bucket.val + 1 ∧ r'.last = r.last ∧ r'.compact = r.compact ∧
      r'.fine.val.length ≤ r'.next_bucket.val ∧ r'.coarse.val.length ≤ r'.next_bucket.val ∧ r'.wide.val.length ≤ r'.next_bucket.val ∧
      (r'.compact = true → Blocks r') ∧ (last + 1 < known ∧ r.next_bucket.val * 64 < off (last + 1) → Entries r' off last known) := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨i,run,wraps,sum⟩ := Straight.plusSize r.next_bucket 1#usize (by omega)
  rw [one] at sum
  unfold OrderedRadix.assign
  simp only [run,wraps,lift,bind_ok]
  split
  swap
  · rename_i no
    refine (push_returns (by have := h.wide; omega)).step fun v put => Ends.ret ?_
    have put := pushed v put
    have length : v.val.length = r.wide.val.length + 1 := by rw [put,List.length_append]; rfl
    have := h.fine; have := h.coarse; have := h.wide; have := h.reached
    refine ⟨sum,rfl,rfl,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun yes => absurd yes no,fun ⟨a,b⟩ =>
      ⟨by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun yes => ?_⟩⟩
    exact absurd yes no
  rename_i yes
  have := h.fine; have := h.coarse; have := h.wide; have := h.reached
  have old := blocks_ yes
  have hundred : (256#usize : Std.Usize).val = 256 := rfl
  obtain ⟨b,multiple,tells⟩ := Straight.result (UScalar.is_multiple_of.spec r.next_bucket 256#usize)
  rw [hundred] at tells
  have multiple : core.num.Usize.is_multiple_of r.next_bucket BLOCK_BUCKETS = ok b := by rw [blocks]; exact multiple
  simp only [multiple,bind_ok]
  -- The entry that this one counts from.
  have from_ : Ends (if b = true then do
        let v1 ← alloc.vec.Vec.push r.coarse p
        ok (v1,p)
      else ok (r.coarse,r.base)) fun x => (x.1.val.length = (r.next_bucket.val + 256) / 256 ∧
        x.1.val[r.next_bucket.val / 256]? = some x.2 ∧ ∀ i < r.coarse.val.length, x.1.val[i]? = r.coarse.val[i]?) ∧ x.2.val ≤ last ∧ last < x.2.val + 65536 ∧
        (last + 1 < known ∧ r.next_bucket.val * 64 < off (last + 1) → x.2.val + 1 < known ∧ r.next_bucket.val / 256 * 256 * 64 < off (x.2.val + 1)) := by
    split
    · rename_i start
      have start : r.next_bucket.val % 256 = 0 := by rw [start] at tells; simpa using tells.symm
      refine (push_returns (by omega)).step fun v put => Ends.ret ?_
      have put := pushed v put
      have count := old.coarse
      have here : r.coarse.val.length = r.next_bucket.val / 256 := by omega
      refine ⟨⟨by dsimp only; rw [put,List.length_append]; simp only [List.length_cons,List.length_nil]; omega,by
          dsimp only; rw [put,← here]; simp,fun i lt => by dsimp only; rw [put,List.getElem?_append_left lt]⟩,by dsimp only; omega,by dsimp only; omega,
        fun ⟨a,b⟩ => ?_⟩
      dsimp only
      rw [is]
      exact ⟨a,by omega⟩
    · rename_i inner
      have inner : r.next_bucket.val % 256 ≠ 0 := by
        intro zero
        rw [zero] at tells
        exact inner (by simpa using tells)
      obtain ⟨le,lt,block⟩ := h.base yes inner
      have count := old.coarse
      refine Ends.ret ⟨⟨by dsimp only; omega,old.base inner,fun _ _ => rfl⟩,le,?_,fun _ => ⟨lt,block⟩⟩
      dsimp only
      by_cases same : r.base.val = last
      · omega
      · have := grows.far (a := r.base.val + 1) (b := last) (by omega) seen
        omega
  refine Ends.step from_ fun x ⟨⟨count,here,kept⟩,le,near,stays⟩ => ?_
  obtain ⟨v,base⟩ := x
  dsimp only at count here kept le near stays
  dsimp only [uncurry]
  obtain ⟨d,sub,wrapped,less⟩ := Straight.minus32 p base (by omega)
  simp only [sub,wrapped,bind_ok]
  have most : (core.convert.num.FromU32U16.from core.num.U16.MAX).val = 65535 := by decide
  try refine Returns.step (m := massert _) ⟨_,Straight.holds _ ((UScalar.le_equiv ..).mpr (by rw [most]; omega))⟩ fun _ _ => ?_
  refine (push_returns (by omega)).step fun w put => Ends.ret ?_
  have put := pushed w put
  have length : w.val.length = r.fine.val.length + 1 := by rw [put,List.length_append]; rfl
  have full := old.fine
  have some_ := old.coarse
  have cast : (UScalar.cast .U16 d : Std.U16).val = d.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show d.val < 2^16; omega)
  have shape : Blocks { r with fine := w, coarse := v, base := base, next_bucket := i } := by
    refine ⟨by dsimp only; omega,by dsimp only; omega,fun ne => ?_,fun j c f hc hf => ?_⟩
    · dsimp only at ne ⊢
      rw [sum] at ne ⊢
      rw [same_block ne]
      exact here
    · dsimp only at hc hf
      rw [put] at hf
      by_cases before_ : j < r.next_bucket.val
      · rw [List.getElem?_append_left (by omega)] at hf
        rw [kept _ (by omega)] at hc
        exact old.sums j c f hc hf
      · have : j = r.next_bucket.val := by
          have := (List.getElem?_eq_some_iff.mp hf).1
          rw [List.length_append] at this
          simp only [List.length_cons,List.length_nil] at this
          omega
        subst this
        rw [here] at hc
        rw [List.getElem?_append_right (by omega),full,Nat.sub_self] at hf
        cases hc
        cases hf
        rw [cast]
        have := p.hBounds
        have : p.val < 2^32 := this
        omega
  refine ⟨sum,rfl,rfl,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun _ => shape,fun more =>
    ⟨by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,by dsimp only; omega,fun _ ne => ?_⟩⟩
  dsimp only at ne ⊢
  obtain ⟨a,b⟩ := stays more
  refine ⟨le,a,?_⟩
  rw [sum]
  rw [sum] at ne
  rw [same_block ne]
  exact b

/-- The bucket of an entry starts here. -/
theorem bucket_start (b : Std.Usize) (small : b.val ≤ 2^27) : ∃ z, (UScalar.cast .U64 b) <<< FRAG_BUCKET_SHIFT = ok z ∧
    Std.U64.wrapping_shl (UScalar.cast .U64 b) FRAG_BUCKET_SHIFT = z ∧ z.val = b.val * 64 := by
  rw [shift_]
  generalize same : (UScalar.cast .U64 b : Std.U64) = x
  refine ⟨⟨x.bv <<< 6⟩,Straight.shlBy x 6#u32 (by decide),rfl,?_⟩
  subst same
  show ((UScalar.cast .U64 b).bv <<< 6).toNat = _
  have cast : (UScalar.cast .U64 b).bv.toNat = b.val := by
    have : (UScalar.cast .U64 b).val = b.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show b.val < 2^64; omega)
    exact this
  rw [BitVec.toNat_shiftLeft,cast,Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by show b.val * 2^6 < 2^64; omega)

/-- An index of the first n fragments. -/
structure Indexed (r : OrderedRadix) (off : Nat → Nat) (n : Nat) : Prop where
  last : n = 0 ∧ r.last = none ∨ ∃ p o, r.last = some (p,o) ∧ p.val + 1 = n ∧ o.val = off p.val
  entries : 0 < n → Entries r off (n-1) n
  blocks : r.compact = true → Blocks r
  none_ : n = 0 → r.next_bucket.val = 0 ∧ r.fine.val.length = 0 ∧ r.coarse.val.length = 0 ∧ r.wide.val.length = 0

theorem new_ends (compact : Bool) (n : Std.Usize) (off : Nat → Nat) : Ends (OrderedRadix.new compact n) fun r => Indexed r off 0 := by
  unfold OrderedRadix.new
  split
  · obtain ⟨z,run⟩ : Returns (core.num.Usize.div_ceil n BLOCK_BUCKETS) := by
      rw [blocks]
      unfold Returns core.num.Usize.div_ceil UScalar.div_ceil
      simp
    simp only [run,bind_ok]
    exact Ends.ret ⟨.inl ⟨rfl,rfl⟩,fun h => absurd h (Nat.lt_irrefl _),fun _ => ⟨rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],fun ne => absurd rfl ne,fun _ _ _ no => by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new] at no⟩,
      fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact Ends.ret ⟨.inl ⟨rfl,rfl⟩,fun h => absurd h (Nat.lt_irrefl _),fun _ => ⟨rfl,by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],fun ne => absurd rfl ne,fun _ _ _ no => by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new] at no⟩,
      fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

theorem push_ends {r : OrderedRadix} {off : Nat → Nat} {n : Nat} (h : Indexed r off n) (grows : Grows off (n+1)) (small : off n < 2^32)
    (zero : off 0 = 0) (p o : Std.U32) (is : p.val = n) (at_ : o.val = off n) :
    Ends (OrderedRadix.push r p o) fun r' => Indexed r' off (n+1) := by
  unfold OrderedRadix.push
  rcases h.last with ⟨none_,last⟩ | ⟨q,w,last,before,_⟩
  · rw [last]
    dsimp only
    subst none_
    obtain ⟨a,b,c,d⟩ := h.none_ rfl
    refine Ends.ret ⟨.inr ⟨p,o,rfl,by omega,by rw [is]; exact at_⟩,fun _ => ⟨?_,?_,?_,?_,?_,?_⟩,fun yes => (h.blocks yes).again _,fun h => by omega⟩ <;> dsimp only <;> try omega
    show off 0 ≤ _
    omega
  · rw [last]
    dsimp only [uncurry]
    have some_ : 0 < n := by omega
    have old := h.entries some_
    have now : Entries r off (n-1) (n+1) := ⟨old.fine,old.coarse,old.wide,old.reached,old.small,fun c ne => by
      obtain ⟨a,b,d⟩ := old.base c ne; exact ⟨a,by omega,d⟩⟩
    refine Ends.step (mid := fun x : Bool × alloc.vec.Vec Std.U16 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize =>
      ∃ r' : OrderedRadix, x = (r'.compact,r'.fine,r'.coarse,r'.wide,r'.base,r'.next_bucket) ∧ Entries r' off (n-1) (n+1) ∧ (r'.compact = true → Blocks r') ∧ off n ≤ r'.next_bucket.val * 64) ?_ ?_
    · unfold OrderedRadix.push_loop
      refine Ends.loops (fun r' : OrderedRadix => Entries r' off (n-1) (n+1) ∧ (r'.compact = true → Blocks r')) (fun r' => 2^27 - r'.next_bucket.val) ?_ ⟨now,h.blocks⟩
      rintro r' ⟨e,shape⟩
      unfold OrderedRadix.push_loop.body
      obtain ⟨z,run,wraps,value⟩ := bucket_start r'.next_bucket e.small
      simp only [lift,bind_ok,run,wraps]
      have cast : (core.convert.num.FromU64U32.from o).val = o.val := by simp
      split
      · rename_i less
        have less : r'.next_bucket.val * 64 < off n := by
          rw [UScalar.lt_equiv,value,cast,at_] at less; exact less
        have next_ : n - 1 + 1 < n + 1 ∧ r'.next_bucket.val * 64 < off (n - 1 + 1) := by rw [show n - 1 + 1 = n by omega]; exact ⟨by omega,less⟩
        refine Ends.step (assign_ends e grows shape (by omega) q (by omega) (by omega) (.inl next_)) fun r2 ⟨fwd,_,_,_,_,_,shape1,then_⟩ => Ends.ret ?_
        exact ⟨⟨then_ next_,shape1⟩,by omega⟩
      · rename_i no
        refine Ends.ret ⟨r',rfl,e,shape,?_⟩
        rw [UScalar.lt_equiv,value,cast,at_] at no
        omega
    · rintro _ ⟨r',rfl,e,shape,over⟩
      refine Ends.ret ⟨.inr ⟨p,o,rfl,by omega,by rw [is]; exact at_⟩,fun _ => ⟨e.fine,e.coarse,e.wide,over,e.small,fun c ne => ?_⟩,fun yes => (shape yes).again _,fun h => by omega⟩
      obtain ⟨a,b,d⟩ := e.base c ne
      exact ⟨by dsimp only; omega,b,d⟩

/-- A finished index. It passes the check of `PreparedOffsetMap::compact`, and every lookup in it returns. -/
def Prepared : PreparedOffsetMap → Prop
  | .Wide _ => True
  | .Compact fine coarse => coarse.val.length = (fine.val.length + 255) / 256 ∧
      ∀ (i : Nat) (c : Std.U32) (f : Std.U16), coarse.val[i / 256]? = some c → fine.val[i]? = some f → c.val + f.val < 2^32

theorem finish_ends {r : OrderedRadix} {off : Nat → Nat} {n : Nat} (h : Indexed r off n) (grows : Grows off n) (small : ∀ k < n, off k < 2^32)
    (storage : bald_input_storage.LinkStorage) : Ends (OrderedRadix.finish r storage) Prepared := by
  unfold OrderedRadix.finish
  refine Ends.step (mid := fun r' => r'.compact = true → Blocks r') ?_ fun r' shape => ?_
  swap
  · refine Returns.step ⟨_,rfl⟩ fun map made => Ends.ret ?_
    unfold OrderedRadix.retain at made
    simp only [ok.injEq] at made
    subst made
    split
    · rename_i yes
      have shape := shape yes
      refine ⟨?_,?_⟩
      · simpa [shape.fine] using shape.coarse
      · simpa using shape.sums
    · trivial
  rcases h.last with ⟨none_,last⟩ | ⟨q,w,last,before,at_⟩
  · rw [last]
    exact Ends.ret h.blocks
  rw [last]
  dsimp only [uncurry]
  have e := h.entries (by omega)
  have small := small q.val (by omega)
  have eq : n - 1 = q.val := by omega
  rw [eq] at e
  unfold OrderedRadix.complete
  refine Ends.step (mid := fun x : Bool × alloc.vec.Vec Std.U16 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × Std.U32 × Std.Usize × Option (Std.U32 × Std.U32) =>
    ∃ r' : OrderedRadix, x = (r'.compact,r'.fine,r'.coarse,r'.wide,r'.base,r'.next_bucket,r'.last) ∧ (r'.compact = true → Blocks r')) ?_ ?_
  swap
  · rintro _ ⟨r',rfl,shape⟩
    exact Ends.ret shape
  unfold OrderedRadix.complete_loop
  -- One more entry is enough.
  refine Ends.loops (fun r' : OrderedRadix => (Entries r' off q.val n ∨ off q.val < r'.next_bucket.val * 64) ∧ (r'.compact = true → Blocks r'))
    (fun r' => 2^28 - r'.next_bucket.val) ?_ ⟨.inl e,h.blocks⟩
  rintro r' ⟨e,shape⟩
  unfold OrderedRadix.complete_loop.body
  have shifted : w >>> FRAG_BUCKET_SHIFT = ok ⟨w.bv >>> 6⟩ ∧ Std.U32.wrapping_shr w FRAG_BUCKET_SHIFT = ⟨w.bv >>> 6⟩ := by
    rw [shift_]; exact ⟨Straight.shrBy w 6#u32 (by decide),rfl⟩
  have value : (UScalar.cast .Usize (⟨w.bv >>> 6⟩ : Std.U32)).val = w.val / 64 := by
    rw [small_size]
    show (w.bv >>> 6).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  simp only [shifted.1,shifted.2,lift,bind_ok]
  split
  · rename_i more
    rw [UScalar.le_equiv,value,at_] at more
    rcases e with e | e
    · have := e.reached
      refine Ends.step (assign_ends e grows shape (by omega) q rfl (by omega) (.inr (by omega))) fun r2 ⟨fwd,_,_,_,_,_,shape1,_⟩ => Ends.ret ?_
      exact ⟨⟨.inr (by omega),shape1⟩,by omega⟩
    · omega
  · exact Ends.ret ⟨r',rfl,shape⟩

theorem start_returns {map : PreparedOffsetMap} (h : Prepared map) (bucket : Std.Usize) : Returns (PreparedOffsetMap.start map bucket) := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have least (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val ≤ b.val := by
    simp only [core.cmp.impls.OrdUsize.min]
    split
    · exact le_refl _
    · rename_i no
      simpa [UScalar.lt_equiv] using no
  refine Returns.of (p := fun _ => True) ?_
  unfold PreparedOffsetMap.start
  cases map with
  | Wide slots =>
    have sub := Usize.checked_sub_bv_spec (Slice.len slots) 1#usize
    simp only [lift,bind_ok]
    cases is : Usize.checked_sub (Slice.len slots) 1#usize with
    | none => simp only [is,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact ⟨_,rfl,trivial⟩
    | some last =>
      rw [is] at sub
      obtain ⟨_,less,_⟩ := sub
      simp only [is,core.option.Try.branch,bind_ok]
      have len : (Slice.len slots).val = slots.val.length := by simp
      have := least bucket last
      exact (read_slice (by omega)).step fun _ _ => Ends.ret trivial
  | Compact fine coarse =>
    obtain ⟨count,sums⟩ := h
    have sub := Usize.checked_sub_bv_spec (Slice.len fine) 1#usize
    simp only [lift,bind_ok]
    cases is : Usize.checked_sub (Slice.len fine) 1#usize with
    | none => simp only [is,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact ⟨_,rfl,trivial⟩
    | some last =>
      rw [is] at sub
      obtain ⟨_,less,_⟩ := sub
      simp only [is,core.option.Try.branch,bind_ok]
      have len : (Slice.len fine).val = fine.val.length := by simp
      have low := least bucket last
      generalize core.cmp.impls.OrdUsize.min bucket last = b at low ⊢
      obtain ⟨q,quotient,value⟩ := UScalar.div_spec b (y := 256#usize) (by decide)
      have hundred : (256#usize : Std.Usize).val = 256 := rfl
      rw [hundred] at value
      rw [blocks]
      simp only [quotient,bind_ok]
      refine (read_slice (by omega)).step fun c hc => (read_slice (by omega)).step fun f hf => ?_
      have hc := at_slice c hc
      have hf := at_slice f hf
      rw [value] at hc
      have small := sums _ c f hc hf
      have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
      have cast : (UScalar.cast .Usize f : Std.Usize).val = f.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := f.hBounds; have : f.val < 2^16 := this; have := (0#usize : Std.Usize).hBounds; scalar_tac)
      obtain ⟨z,run,wraps,_⟩ := Straight.plusSize (UScalar.cast .Usize c) (UScalar.cast .Usize f) (by rw [small_size,cast]; omega)
      simp only [run,wraps,bind_ok]
      exact Ends.ret trivial

#print axioms assign_ends
#print axioms new_ends
#print axioms push_ends
#print axioms finish_ends
#print axioms start_returns
end bald_layout_bin_merge_dedup
