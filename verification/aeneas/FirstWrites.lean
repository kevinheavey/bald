import ResolveWalk
import PartialLoop

/-! The globals of a shard are memory that nothing wrote. Each is written at the first symbol of its name, and a bit
says so. In the model of `MaybeUninit`, reading a cell that nothing wrote fails. -/
open Aeneas Aeneas.Std Result
namespace FirstWrites
open PartialLoop (bound)
open bald_resolve_walk.bald_resolve_shard_state bald_resolve_walk.bald_resolve_shard_state.first_uses
set_option linter.unusedSimpArgs false
variable {T : Type}

abbrev Cells (T : Type) := Slice (Option T)

/-- The cell of a name. -/
def place (id : ShardGlobalId) : Nat := UScalar.val (ty := .U32) id

/-- The bit of cell `i`. -/
def bit (ready : InitializedGlobals) (i : Nat) : Bool :=
  match ready.words.val[i/64]? with
  | some w => w.bv.getLsbD (i%64)
  | none => false

/-- The bits say which cells hold a value, and the count how many. -/
structure Fits (cells : Cells T) (ready : InitializedGlobals) : Prop where
  room : cells.val.length ≤ 64 * ready.words.val.length
  bits : ∀ i v, cells.val[i]? = some v → bit ready i = v.isSome
  count : ready.count.val = cells.val.countP Option.isSome

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- The word and the bit of a name. -/
private theorem position (id : ShardGlobalId) : ∃ w b, InitializedGlobals.position id = ok (w,b) ∧
    w.val = place id / 64 ∧ b.bv = (1#64) <<< (place id % 64) := by
  have wide : (UScalar.cast .Usize (src_ty := .U32) id).val = place id := by simp [place]
  obtain ⟨w,div,q⟩ := UScalar.div_spec (UScalar.cast .Usize (src_ty := .U32) id) (y := 64#usize) (by decide)
  obtain ⟨s,rem,r⟩ := Straight.result (UScalar.rem_spec (UScalar.cast .Usize (src_ty := .U32) id) (y := 64#usize) (by decide))
  have off : s.val = place id % 64 := by rw [r,wide]; rfl
  have small : s.val < 64 := by rw [off]; exact Nat.mod_lt _ (by decide)
  have shift : 1#u64 <<< s = ok ⟨(1#64) <<< (place id % 64)⟩ := by
    change UScalar.shiftLeft 1#u64 s.val = _
    rw [UScalar.shiftLeft,ite_eq_left (show s.val < UScalarTy.U64.numBits from small),off]; rfl
  refine ⟨w,_,?_,by rw [q,wide]; rfl,rfl⟩
  simp only [InitializedGlobals.position,ShardGlobalId.index,bind_ok,bind_tc_ok]
  rw [div]; simp only [bind_ok,bind_tc_ok]
  rw [rem]; simp only [bind_ok,bind_tc_ok]
  -- Without overflow checks, the count of a shift wraps, which this one never does.
  have count : (UScalar.cast .U32 s).val = place id % 64 := by rw [← off]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 s (by simp; omega)
  have wraps : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 s) = ⟨(1#64) <<< (place id % 64)⟩ := by
    rw [Straight.shlU64By _ _ (by rw [count]; exact Nat.mod_lt _ (by decide)),count]; rfl
  simp only [shift,wraps,lift,bind_ok,bind_tc_ok]

private theorem single (i j : Nat) (hi : i < 64) (hj : j < 64) : ((1#64) <<< i).getLsbD j = decide (i = j) := by
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one]
  by_cases h : i = j
  · subst h; simp [hi]
  · by_cases l : j < i
    · simp [l,h]
    · have : j - i ≠ 0 := by omega
      simp [h,hj,l,this]

private theorem tested (w b : Std.U64) (i : Nat) (hi : i < 64) (is : b.bv = (1#64) <<< i) :
    decide (w &&& b = 0#u64) = !w.bv.getLsbD i := by
  have zero : (w &&& b = 0#u64) ↔ w.bv.getLsbD i = false := by
    rw [UScalar.eq_equiv_bv_eq]
    change w.bv &&& b.bv = 0 ↔ _
    rw [is]
    constructor
    · intro h
      have := congrArg (·.getLsbD i) h
      simpa [single i i hi hi] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro j lt
      rw [BitVec.getLsbD_and,single i j hi lt]
      by_cases e : i = j
      · subst e; simp [h]
      · simp [e]
  by_cases h : w.bv.getLsbD i = false <;> simp_all

theorem new_fits (cells : Cells T) (fresh : ∀ c ∈ cells.val, c = none) :
    ∃ ready back, FirstUses.new cells = ok (⟨cells,ready⟩,back) ∧ Fits cells ready := by
  obtain ⟨m,call,lo,hi⟩ := Straight.result (UScalar.div_ceil.spec_bounds (Slice.len cells) 64#usize (by decide))
  obtain ⟨words,init,eq,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 m rfl)
  refine ⟨⟨words,0#usize⟩,_,by simp only [FirstUses.new,InitializedGlobals.new,core.num.Usize.div_ceil,call,init,bind_ok,bind_tc_ok]; rfl,?_,?_,?_⟩
  · rw [eq]; simp at lo hi ⊢; omega
  · intro i v here
    obtain rfl := fresh v (List.mem_of_getElem? here)
    simp only [bit,eq,List.getElem?_replicate]
    split_ifs <;> simp
  · rw [List.countP_eq_zero.mpr (fun c mem => by rw [fresh c mem]; simp)]; rfl

/-- What `get` gives is the value that is there, or a new one if there is none. It changes only this cell. -/
theorem get_exact {F : Type} (inst : core.ops.function.FnOnce F Unit T) {cells : Cells T} {ready ready' : InitializedGlobals}
    {id : ShardGlobalId} {first : F} {v : T} {back : T → Cells T} (fits : Fits cells ready)
    (run : get inst cells ready id first = ok (v,back,ready')) :
    (cells.val[place id]? = some (some v) ∨
      cells.val[place id]? = some none ∧ inst.call_once first () = ok v) ∧
    ∀ v', Fits (back v') ready' ∧ (back v').val = cells.val.set (place id) (some v') := by
  obtain ⟨n,nd⟩ : ∃ n, n = place id := ⟨_,rfl⟩
  rw [← nd]
  have wide : (UScalar.cast .Usize (src_ty := .U32) id).val = n := by rw [nd]; simp [place]
  unfold bald_resolve_walk.bald_resolve_shard_state.first_uses.get at run
  simp only [ShardGlobalId.index,bind_ok,bind_tc_ok] at run
  by_cases inside : n < cells.val.length
  swap
  · have out : ¬ (UScalar.cast .Usize (src_ty := .U32) id).val < cells.val.length := by rw [wide]; exact inside
    have none_ : cells.val[(UScalar.cast .Usize (src_ty := .U32) id).val]? = none := List.getElem?_eq_none (by omega)
    have bad : Slice.index_mut_usize cells (UScalar.cast .Usize (src_ty := .U32) id) = fail .arrayOutOfBounds := by
      have none_ : cells.val[(UScalar.val (ty := .U32) id)]? = none := by simpa using none_
      simp [Slice.index_mut_usize,Slice.index_usize,none_]
    rw [bad] at run; simp at run
  obtain ⟨⟨cell,put⟩,cut,here,back_is⟩ := Straight.result (Slice.index_mut_usize_spec cells (UScalar.cast .Usize (src_ty := .U32) id) (by rw [wide]; exact inside))
  have here : cells.val[n]? = some cell := by rw [here]; simp only [wide]; exact List.getElem?_eq_getElem inside
  have put_is : ∀ c, (put c).val = cells.val.set n c := fun c => by rw [back_is]; simp [Slice.set,Slice.setAtNat,wide]
  obtain ⟨w,b,at_,wv,bv⟩ := position id
  rw [← nd] at wv bv
  have fit : w.val < ready.words.val.length := by have := fits.room; omega
  have low : n % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨old,got⟩ : ∃ old, ready.words.val[w.val]? = some old := ⟨_,List.getElem?_eq_getElem fit⟩
  have seen : old.bv.getLsbD (n % 64) = cell.isSome := by
    have := fits.bits n cell here
    rw [bit,← wv,got] at this; exact this
  have asks : InitializedGlobals.missing ready id = ok (!cell.isSome) := by
    have load : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) ready.words w = ok old := by
      rw [alloc.vec.Vec.index_slice_index]
      obtain ⟨x,run,is⟩ := Straight.result (alloc.vec.Vec.index_usize_spec ready.words w fit)
      rw [run,is]; congr 1
      have := List.getElem?_eq_getElem fit ▸ got
      simpa using this
    simp only [InitializedGlobals.missing,at_,bind_ok,bind_tc_ok]
    change (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) ready.words w >>= _) = _
    simp only [load,lift,bind_ok,bind_tc_ok]
    exact congrArg ok ((tested old b _ low bv).trans (by rw [seen]))
  simp only [cut,bind_ok,bind_tc_ok] at run
  change (InitializedGlobals.missing ready id >>= _) = _ at run
  simp only [asks,bind_ok,bind_tc_ok] at run
  have counted : ∀ c : Option T, (cells.val.set n c).countP Option.isSome + (if cell.isSome then 1 else 0) =
      cells.val.countP Option.isSome + (if c.isSome then 1 else 0) := by
    intro c
    have is : cells.val[n] = cell := by have := List.getElem?_eq_getElem inside ▸ here; simpa using this
    have some_ : cell.isSome = true → 0 < cells.val.countP Option.isSome := fun h =>
      List.countP_pos_iff.mpr ⟨cell,is ▸ List.getElem_mem inside,h⟩
    rw [List.countP_set inside,is]
    by_cases h : cell.isSome = true <;> simp only [h,ite_true,ite_false,Bool.false_eq_true] <;> (try have := some_ h) <;> omega
  cases cell with
  | some x =>
    simp only [Option.isSome_some,Bool.not_true,Bool.false_eq_true,ite_false,bald_resolve_walk.core.mem.maybe_uninit.MaybeUninit.assume_init_mut,bind_ok,bind_tc_ok,ite_true] at run
    have run : ok (x,(fun t => put (some t)),ready) = ok (v,back,ready') := by simpa using run
    have run := same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    refine ⟨.inl here,fun v' => ⟨⟨?_,?_,?_⟩,put_is _⟩⟩
    · rw [put_is,List.length_set]; exact fits.room
    · intro i c at_i
      rw [put_is,List.getElem?_set] at at_i
      split_ifs at at_i with e
      · subst e; rw [fits.bits _ _ here]; cases at_i; rfl
      · exact fits.bits i c at_i
    · rw [fits.count,put_is]
      have := counted (some v'); simp only [Option.isSome_some,ite_true] at this; omega
  | none =>
    simp only [Option.isSome_none,Bool.not_false,ite_true] at run
    obtain ⟨⟨r1,v1,b1,back1⟩,run,last⟩ := bound run
    obtain ⟨made,call,run⟩ := bound run
    simp only [bald_resolve_walk.core.mem.maybe_uninit.MaybeUninit.write,bind_ok,bind_tc_ok] at run
    obtain ⟨marked,mark,run⟩ := bound run
    have run := same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl,rfl,rfl⟩ := run
    have last : ok (made,(fun t => put (some t)),marked) = ok (v,back,ready') := by simpa using last
    have last := same last
    simp only [Prod.mk.injEq] at last
    obtain ⟨rfl,rfl,rfl⟩ := last
    -- The bit and the count of the new value.
    obtain ⟨⟨x,store⟩,cut2,xv,sv⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec ready.words w fit)
    have xo : x = old := by have := List.getElem?_eq_getElem fit ▸ got; rw [xv]; simpa using this
    simp only [InitializedGlobals.mark,at_,bind_ok,bind_tc_ok] at mark
    change (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) ready.words w >>= _) = _ at mark
    rw [alloc.vec.Vec.index_mut_slice_index,cut2] at mark
    have grown := counted (some made)
    simp only [Option.isSome_some,Option.isSome_none,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at grown
    have most : ready.count.val + 1 ≤ cells.val.length := by
      rw [fits.count,← grown]; exact Nat.le_trans List.countP_le_length (by rw [List.length_set])
    obtain ⟨z,add,wadd,zv⟩ := Straight.plusSize ready.count 1#usize (Nat.le_trans most cells.property)
    simp only [add,wadd,lift,bind_ok,bind_tc_ok] at mark
    have mark := same mark
    have words : marked.words.val = ready.words.val.set w.val (old ||| b) := by rw [← mark,sv,xo]; simp
    have count : marked.count = z := by rw [← mark]
    refine ⟨.inr ⟨here,call⟩,fun v' => ⟨⟨?_,?_,?_⟩,put_is _⟩⟩
    · rw [put_is,words,List.length_set,List.length_set]; exact fits.room
    · intro i c at_i
      rw [put_is,List.getElem?_set] at at_i
      have high : i % 64 < 64 := Nat.mod_lt _ (by decide)
      have both : (old ||| b).bv.getLsbD (i % 64) = (old.bv.getLsbD (i % 64) || decide (n % 64 = i % 64)) := by
        rw [show (old ||| b).bv = old.bv ||| b.bv from rfl,BitVec.getLsbD_or,bv,single _ _ low high]
      by_cases e : n = i
      · subst e
        rw [ite_eq_left rfl,ite_eq_left inside] at at_i
        cases at_i
        rw [bit,words,← wv,List.getElem?_set_self (by exact fit)]
        exact both.trans (by simp)
      · rw [ite_eq_right e] at at_i
        rw [← fits.bits i c at_i,bit,bit,words]
        by_cases k : w.val = i / 64
        · rw [← k,List.getElem?_set_self (by exact fit),got]
          have : ¬ n % 64 = i % 64 := by omega
          simp only [both,this,decide_false,Bool.or_false]
        · rw [List.getElem?_set_ne k]
    · rw [count,zv,fits.count,put_is]
      have := counted (some v')
      simp only [Option.isSome_some,Option.isSome_none,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at this
      exact this.symm

/-- After a use of every name, the shard's globals are all values, in order. -/
theorem finish_exact {cells : Cells T} {ready : InitializedGlobals} (fits : Fits cells ready) (values : List T)
    (all : cells.val = values.map some) :
    ∃ s back, FirstUses.finish ⟨cells,ready⟩ = ok (s,back) ∧ s.val = values := by
  have most : ready.count = Slice.len cells := by
    apply UScalar.eq_of_val_eq
    rw [fits.count,all]; simp [all]
  obtain ⟨⟨t,back⟩,cut,tv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec (α := Option T) ⟨ready.count⟩ cells
    (by rw [most]; exact Nat.le_refl _))
  have tv : t.val = values.map some := by
    rw [tv,← all]; simp [List.slice,most]
  have whole : t.val.all Option.isSome := by rw [tv]; simp
  have made : bald_resolve_walk.core.mem.maybe_uninit.SliceMaybeUninit.assume_init_mut t = ok (.from (t.val.filterMap id) (Nat.le_trans (List.length_filterMap_le _ _) t.property),
      fun u => .from (u.val.map some) (by simp)) := by
    simp only [bald_resolve_walk.core.mem.maybe_uninit.SliceMaybeUninit.assume_init_mut,whole,ite_true]
  refine ⟨_,_,by
    unfold FirstUses.finish
    simp only [bald_resolve_walk.bald_resolve_shard_state.InitializedGlobals.impl.count,most,massert,ite_true,bind_ok,bind_tc_ok]
    simp only [most] at cut
    change (core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice (Option T)) cells ⟨Slice.len cells⟩ >>= _) = _
    simp only [core.slice.index.Slice.index_mut,cut,bind_ok,bind_tc_ok]
    change (bald_resolve_walk.core.mem.maybe_uninit.SliceMaybeUninit.assume_init_mut t >>= _) = _
    simp only [made,bind_ok,bind_tc_ok]
    rfl,?_⟩
  simp [tv,List.filterMap_map]

#print axioms new_fits
#print axioms get_exact
#print axioms finish_exact
end FirstWrites
