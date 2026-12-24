import PatchTables

/-! The writer of the tables in a patch blob. -/
open Aeneas Aeneas.Std Result
namespace PatchWrite
open CacheImage CacheFields CacheWrites CacheEncode PatchHead PatchRows PatchTables bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

/-- `e` is `d` but for the bytes at the places `P`. -/
def Only (P : Nat → Prop) (d e : Bytes) : Prop := e.length = d.length ∧ ∀ i, ¬ P i → e[i]? = d[i]?

theorem Only.refl (P : Nat → Prop) (d : Bytes) : Only P d d := ⟨rfl,fun _ _ => rfl⟩
theorem Only.trans {P : Nat → Prop} {c d e : Bytes} (x : Only P c d) (y : Only P d e) : Only P c e :=
  ⟨y.1.trans x.1,fun i no => (y.2 i no).trans (x.2 i no)⟩
theorem Only.more {P Q : Nat → Prop} {d e : Bytes} (x : Only P d e) (sub : ∀ i, P i → Q i) : Only Q d e := ⟨x.1,fun i no => x.2 i fun p => no (sub i p)⟩
theorem Only.at {P : Nat → Prop} {d e : Bytes} (x : Only P d e) {p : Nat} {b : Bytes} (h : At d p b) (apart : ∀ i, p ≤ i → i < p + b.length → ¬ P i) : At e p b := by
  refine ⟨?_,by rw [x.1]; exact h.2⟩
  conv => rhs; rw [← h.1]
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
  split
  · exact x.2 _ (apart _ (by omega) (by omega))
  · rfl

theorem put_only (d : Bytes) (k : Nat) (x : Bytes) (room : k + x.length ≤ d.length) : Only (fun i => k ≤ i ∧ i < k + x.length) d (put d k x) := by
  refine ⟨put_length _ _ _,fun i no => ?_⟩
  rw [put_get d k x room i,ite_eq_right no]
theorem put_at (d : Bytes) (k : Nat) (x : Bytes) (room : k + x.length ≤ d.length) : At (put d k x) k x := ⟨part_self d k x room,by rw [put_length]; exact room⟩

/-- **One step of the writer.** -/
theorem append_ok (buf : Slice Std.U8) (k : Std.Usize) (x : Slice Std.U8) (room : k.val + x.val.length ≤ buf.val.length) :
    ∃ e m, append buf k x = ok (some (),e,m) ∧ m.val = k.val + x.val.length ∧ At e.val k.val x.val ∧ Only (fun i => k.val ≤ i ∧ i < k.val + x.val.length) buf.val e.val := by
  have cap : buf.val.length ≤ Std.Usize.max := buf.property
  have len : x.len.val = x.val.length := by simp
  obtain ⟨m,sum,mv⟩ := add_ok k x.len (by omega)
  have sum : lift (Std.Usize.checked_add k x.len) = ok (some m) := congrArg ok sum
  obtain ⟨t,back,cut,tv,set⟩ := get_mut_exact buf k m (by omega) (by omega)
  have tl : t.val.length = x.val.length := by rw [tv,part_length _ _ _ (by omega)]; omega
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t x (by change t.val.length = x.val.length; exact tl))
  subst same
  have ev := set c (by omega)
  refine ⟨back (some c),m,?_,by omega,by rw [ev]; exact put_at _ _ _ room,by rw [ev]; exact put_only _ _ _ room⟩
  unfold append
  follow [↓known sum,↓known (some_try m),↓known cut,↓known (branch_some t),↓known copy]

theorem as_slice {n : Std.Usize} (a : Std.Array Std.U8 n) : (Std.Array.to_slice a).val = a.val := by simp [Std.Array.to_slice]

/-! ### Rows after one another -/

open core.iter.traits.iterator in
/-- A loop that appends one row for each item. -/
theorem rows_written {I T : Type} {it : Iterator I T} (body : I × Slice Std.U8 × Std.Usize → Result (ControlFlow (I × Slice Std.U8 × Std.Usize) (Option Unit × Slice Std.U8)))
    (bytes : T → Bytes) (stop : ∀ i j b k, it.next i = ok (none,j) → body (i,b,k) = ok (.done (some (),b)))
    (step : ∀ i x j (b : Slice Std.U8) (k : Std.Usize), it.next i = ok (some x,j) → k.val + (bytes x).length ≤ b.val.length →
      ∃ e m, body (i,b,k) = ok (.cont (j,e,m)) ∧ m.val = k.val + (bytes x).length ∧ At e.val k.val (bytes x) ∧ Only (fun n => k.val ≤ n ∧ n < k.val + (bytes x).length) b.val e.val)
    {i : I} {l : List T} (items : it.Yields i l) : ∀ (b : Slice Std.U8) (k : Std.Usize), k.val + (l.flatMap bytes).length ≤ b.val.length →
      ∃ e, loop body (i,b,k) = ok (some (),e) ∧ At e.val k.val (l.flatMap bytes) ∧ Only (fun n => k.val ≤ n ∧ n < k.val + (l.flatMap bytes).length) b.val e.val := by
  induction items with
  | nil last =>
    intro b k room
    refine ⟨b,?_,⟨by simp [part,Stub.field],by simpa using room⟩,Only.refl _ _⟩
    rw [loop.eq_1,stop _ _ b k last]; simp only [bind_ok,bind_tc_ok]
  | @cons i j x l next _ ih =>
    intro b k room
    simp only [List.flatMap_cons,List.length_append] at room ⊢
    obtain ⟨e,m,run,mv,here,new⟩ := step i x j b k next (by omega)
    obtain ⟨r,rest,there,after⟩ := ih e m (by rw [new.1]; omega)
    refine ⟨r,(round run).trans rest,at_append.mpr ⟨after.at here fun n _ _ => by omega,by rw [← mv]; exact there⟩,?_⟩
    exact (new.more fun n => by omega).trans (after.more fun n => by omega)

private theorem unsigned_append (a b : Bytes) : Stub.unsigned (a ++ b) = Stub.unsigned a + 256 ^ a.length * Stub.unsigned b := by
  induction a with
  | nil => simp [Stub.unsigned]
  | cons x a ih => simp only [List.cons_append,Stub.unsigned,ih,List.length_cons,Nat.pow_succ]; ring

theorem pair_ok (a b : Std.U32) : ∃ r, pair a b = ok r ∧ r.val = both a b := by
  have la := a.hBounds
  have lb := b.hBounds
  simp only [UScalarTy.U32_numBits_eq] at la lb
  have low : (core.convert.num.FromU64U32.from a).val = a.val := long_val a
  have high : (core.convert.num.FromU64U32.from b).val = b.val := long_val b
  have shift : core.convert.num.FromU64U32.from b <<< 32#i32 = ok ⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩ := Straight.shl _ 32#i32 (by decide)
  have wrap : lift (Std.U64.wrapping_shl (core.convert.num.FromU64U32.from b) (IScalar.hcast .U32 32#i32)) = ok ⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩ :=
    congrArg ok (Straight.shlU64 (core.convert.num.FromU64U32.from b) 32#i32 (by decide))
  have hv : ((⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩ : Std.U64)).val = b.val * 2 ^ 32 := by
    change ((core.convert.num.FromU64U32.from b).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (core.convert.num.FromU64U32.from b).val <<< 32 % 2 ^ 64 = _
    rw [high,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  generalize (⟨(core.convert.num.FromU64U32.from b).bv <<< 32⟩ : Std.U64) = h at *
  refine ⟨core.num.U64.to_le_bytes (core.convert.num.FromU64U32.from a ||| h),?_,?_⟩
  · unfold pair
    follow [↓known shift,↓known wrap]
  · refine unsigned_inj (by rw [both_length]; exact le64_length _) ?_
    have or : (core.convert.num.FromU64U32.from a ||| h).val = a.val + b.val * 2 ^ 32 := by
      change (BitVec.or (core.convert.num.FromU64U32.from a).bv h.bv).toNat = _
      rw [show ∀ x y : BitVec 64, (BitVec.or x y).toNat = x.toNat ||| y.toNat from fun _ _ => rfl]
      change (core.convert.num.FromU64U32.from a).val ||| h.val = _
      rw [low,hv,Nat.or_comm,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]; omega
    rw [both,unsigned_append,le32_value,le32_value,le32_length]
    exact (le64_value _).trans (by rw [or]; norm_num; ring)

open core.iter.traits.iterator in
private theorem whole {T : Type} (s : Slice T) : (IteratorSliceIter T).Yields ⟨s,0⟩ s.val := by simpa using Iterator.Yields.ofSlice s 0

theorem symbols_written (buf : Slice Std.U8) (k : Std.Usize) (l : Slice Std.U32) (room : k.val + (CacheGc.words4 l.val).length ≤ buf.val.length) :
    ∃ e, write_symbols buf k l = ok (some (),e) ∧ At e.val k.val (CacheGc.words4 l.val) ∧ Only (fun n => k.val ≤ n ∧ n < k.val + (CacheGc.words4 l.val).length) buf.val e.val := by
  obtain ⟨e,run,here,new⟩ := rows_written (fun x => write_symbols_loop.body x.1 x.2.1 x.2.2) le32
    (fun i j b k (stop : core.slice.iter.IteratorSliceIter.next i = _) => by
      dsimp only; unfold write_symbols_loop.body; follow [↓known stop])
    (fun i x j b k (step : core.slice.iter.IteratorSliceIter.next i = _) room => by
      have same : (Std.Array.to_slice (core.num.U32.to_le_bytes x)).val = le32 x := as_slice _
      obtain ⟨e,m,run,mv,here,new⟩ := append_ok b k (Std.Array.to_slice (core.num.U32.to_le_bytes x)) (by rw [same]; exact room)
      rw [same] at mv here new
      refine ⟨e,m,?_,mv,here,new⟩
      dsimp only; unfold write_symbols_loop.body
      follow [↓known step,↓known run,↓known (some_try ())])
    (whole l) buf k room
  refine ⟨e,?_,here,new⟩
  unfold write_symbols
  follow [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

def slotRow {T : Type} (get : T → Std.U32) (x : bald_input_cache_types.SymbolSlot T) : Std.U32 × Std.U32 := (x.input,get x.output)
theorem pairs_map {α : Type} (row : α → Std.U32 × Std.U32) (l : List α) : pairs (l.map row) = l.flatMap fun x => both (row x).1 (row x).2 := by
  rw [pairs,List.flatMap_map]

theorem symtab_written (buf : Slice Std.U8) (k : Std.Usize) (l : Slice (bald_input_cache_types.SymbolSlot bald_input_types.SymbolTableId))
    (room : k.val + (pairs (l.val.map (slotRow id))).length ≤ buf.val.length) :
    ∃ e, write_symtab_slots buf k l = ok (some (),e) ∧ At e.val k.val (pairs (l.val.map (slotRow id))) ∧
      Only (fun n => k.val ≤ n ∧ n < k.val + (pairs (l.val.map (slotRow id))).length) buf.val e.val := by
  rw [pairs_map] at room ⊢
  obtain ⟨e,run,here,new⟩ := rows_written (fun x => write_symtab_slots_loop.body x.1 x.2.1 x.2.2) (fun x => both (slotRow id x).1 (slotRow id x).2)
    (fun i j b k (stop : core.slice.iter.IteratorSliceIter.next i = _) => by
      dsimp only; unfold write_symtab_slots_loop.body; follow [↓known stop])
    (fun i x j b k (step : core.slice.iter.IteratorSliceIter.next i = _) room => by
      obtain ⟨r,packed,rv⟩ := pair_ok x.input x.output
      have same : (Std.Array.to_slice r).val = both (slotRow id x).1 (slotRow id x).2 := (as_slice r).trans rv
      obtain ⟨e,m,run,mv,here,new⟩ := append_ok b k (Std.Array.to_slice r) (by rw [same]; exact room)
      rw [same] at mv here new
      refine ⟨e,m,?_,mv,here,new⟩
      have in_ : bald_input_types.SymbolId.get x.input = ok x.input := rfl
      have out : bald_input_types.SymbolTableId.get x.output = ok x.output := rfl
      dsimp only; unfold write_symtab_slots_loop.body
      follow [↓known step,↓known in_,↓known out,↓known packed,↓known run,↓known (some_try ())])
    (whole l) buf k room
  refine ⟨e,?_,here,new⟩
  unfold write_symtab_slots
  follow [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

theorem dynsym_written (buf : Slice Std.U8) (k : Std.Usize) (l : Slice (bald_input_cache_types.SymbolSlot bald_input_types.DynamicSymbolId))
    (room : k.val + (pairs (l.val.map (slotRow id))).length ≤ buf.val.length) :
    ∃ e, write_dynsym_slots buf k l = ok (some (),e) ∧ At e.val k.val (pairs (l.val.map (slotRow id))) ∧
      Only (fun n => k.val ≤ n ∧ n < k.val + (pairs (l.val.map (slotRow id))).length) buf.val e.val := by
  rw [pairs_map] at room ⊢
  obtain ⟨e,run,here,new⟩ := rows_written (fun x => write_dynsym_slots_loop.body x.1 x.2.1 x.2.2) (fun x => both (slotRow id x).1 (slotRow id x).2)
    (fun i j b k (stop : core.slice.iter.IteratorSliceIter.next i = _) => by
      dsimp only; unfold write_dynsym_slots_loop.body; follow [↓known stop])
    (fun i x j b k (step : core.slice.iter.IteratorSliceIter.next i = _) room => by
      obtain ⟨r,packed,rv⟩ := pair_ok x.input x.output
      have same : (Std.Array.to_slice r).val = both (slotRow id x).1 (slotRow id x).2 := (as_slice r).trans rv
      obtain ⟨e,m,run,mv,here,new⟩ := append_ok b k (Std.Array.to_slice r) (by rw [same]; exact room)
      rw [same] at mv here new
      refine ⟨e,m,?_,mv,here,new⟩
      have in_ : bald_input_types.SymbolId.get x.input = ok x.input := rfl
      have out : bald_input_types.DynamicSymbolId.get x.output = ok x.output := rfl
      dsimp only; unfold write_dynsym_slots_loop.body
      follow [↓known step,↓known in_,↓known out,↓known packed,↓known run,↓known (some_try ())])
    (whole l) buf k room
  refine ⟨e,?_,here,new⟩
  unfold write_dynsym_slots
  follow [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run
