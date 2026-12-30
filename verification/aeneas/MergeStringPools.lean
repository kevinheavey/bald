import MergeStringAll
import MergeStringIndex

/-! `Strings::merge` and `Strings::address`: each segment's strings are in the pool of its group, and an offset in a string leads to the same place there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_strings
namespace MergeStrings
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]
open WasmRun CollectRuns

abbrev Key := Std.Usize × Std.Usize

/-- What `merge_ok` says of a segment and its rows. -/
def RowsOf (bytes : List Std.U8) (segment : List Std.U8) (rows : Part) : Prop :=
  ∃ ts, Split segment ts ∧ rows.val.map (·.1.val) = starts 0 ts ∧ List.Forall₂ (fun x t => Holds bytes (x : Std.U64 × Std.U64).2.val t) rows.val ts

theorem contents_ok : ∀ (inputs : List (Key × Slice Std.U8)) {iter : core.slice.iter.Iter (Key × Slice Std.U8)} {contents contents' : alloc.vec.Vec (Slice Std.U8)},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter inputs → strings.Strings.merge_loop0_loop0 iter contents = ok (contents', none) →
    contents'.val = contents.val ++ inputs.map (·.2) := by
  intro inputs
  induction inputs with
  | nil =>
    intro iter contents contents' yields run
    cases yields with | nil stop =>
    unfold strings.Strings.merge_loop0_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold strings.Strings.merge_loop0_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
    simp
  | cons x inputs ih =>
    intro iter contents contents' yields run
    cases yields with | cons next_ yields =>
    unfold strings.Strings.merge_loop0_loop0 at run
    rw [unroll] at run
    unbind run with y, hx
    unfold strings.Strings.merge_loop0_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at hx
    obtain ⟨key, bytes⟩ := x
    simp only [uncurry_apply_pair] at hx
    unbind hx with o1, h1
    unbind hx with r, h2
    unfold bald_binary_read.nul_strings.NulStrings.new at h1
    have h1 := same h1
    have h2 := same h2
    split at h1
    rotate_left
    · subst h1 h2
      dsimp only at hx
      rw [branch_err, bind_ok] at hx
      dsimp only at hx
      unbind hx with r1, h3
      cases same hx
      cases same run
    subst h1 h2
    dsimp only at hx
    rw [branch_ok, bind_ok] at hx
    dsimp only at hx
    unbind hx with s, h3
    unbind hx with contents1, h4
    cases same h3
    cases same hx
    rw [ih yields run, pushed h4]; simp

/-- What stops this loop early is an error. -/
theorem stops_ok : ∀ (inputs : List (Key × Slice Std.U8)) {iter : core.slice.iter.Iter (Key × Slice Std.U8)} {contents contents' : alloc.vec.Vec (Slice Std.U8)} {r},
    (core.iter.traits.iterator.IteratorSliceIter _).Yields iter inputs → strings.Strings.merge_loop0_loop0 iter contents = ok (contents', some r) →
    ∃ e, r = .Err e := by
  intro inputs
  induction inputs with
  | nil =>
    intro iter contents contents' r yields run
    cases yields with | nil stop =>
    unfold strings.Strings.merge_loop0_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold strings.Strings.merge_loop0_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from stop, bind_ok] at hx
    cases same hx
    cases same run
  | cons x inputs ih =>
    intro iter contents contents' r yields run
    cases yields with | cons next_ yields =>
    unfold strings.Strings.merge_loop0_loop0 at run
    rw [unroll] at run
    unbind run with y, hx
    unfold strings.Strings.merge_loop0_loop0.body at hx
    dsimp only at hx
    rw [show core.slice.iter.IteratorSliceIter.next iter = _ from next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with o1, h1
    unbind hx with r0, h2
    cases r0 with
    | Err e =>
      rw [branch_err, bind_ok] at hx
      dsimp only at hx
      unbind hx with r1, h3
      cases same hx
      cases same run
      exact residual_err h3
    | Ok v =>
      rw [branch_ok, bind_ok] at hx
      dsimp only at hx
      unbind hx with s, h3
      unbind hx with contents1, h4
      cases same hx
      exact ih yields run

/-- The rows go to `pieces`, and the index says where. -/
theorem pieces_ok {pool : Std.Usize} : ∀ (inputs : List (Key × Slice Std.U8)) (rows : List Part)
    {iter : core.iter.adapters.zip.Zip (alloc.vec.into_iter.IntoIter (Key × Slice Std.U8)) (alloc.vec.into_iter.IntoIter Part)}
    {i i' : strings.PieceIndex} {ps ps' : alloc.vec.Vec strings.Pieces}, alloc.vec.Vec.val iter.fst = inputs → alloc.vec.Vec.val iter.snd = rows →
    inputs.length = rows.length → strings.Strings.merge_loop0_loop1 iter i ps pool = ok (i', ps') →
    ∃ new, ps'.val = ps.val ++ new ∧ new.length = inputs.length ∧ (∀ k, (∀ x ∈ inputs, x.1 ≠ k) → strings.PieceIndex.get i' k = strings.PieceIndex.get i k) ∧
      ((inputs.map (·.1)).Nodup → ∀ (n : Nat) k s r, inputs[n]? = some (k, s) → rows[n]? = some r → ∃ (at_ : Std.Usize) (p : strings.Pieces),
        strings.PieceIndex.get i' k = ok (some at_) ∧ ps'.val[at_.val]? = some p ∧ p.pool = pool ∧ p.offsets = r ∧ p.size.val = s.val.length) := by
  intro inputs
  induction inputs with
  | nil =>
    intro rows iter i i' ps ps' left right_ len run
    unfold strings.Strings.merge_loop0_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold strings.Strings.merge_loop0_loop1.body at hx
    unbind hx with ⟨o, it⟩, h1
    have none_ : o = none := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h1
      unbind h1 with ⟨oa, a'⟩, h2
      change alloc.vec.into_iter.IteratorIntoIter.next _ = _ at h2
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
      split at h2
      · cases same h2; cases same h1; rfl
      · next e => rw [left] at e; cases e
    subst none_
    cases same hx
    cases same run
    exact ⟨[], by simp, rfl, fun _ _ => rfl, by simp⟩
  | cons x inputs ih =>
    intro rows iter i i' ps ps' left right_ len run
    cases rows with
    | nil => cases len
    | cons row rows =>
    unfold strings.Strings.merge_loop0_loop1 at run
    rw [unroll] at run
    unbind run with y, hx
    unfold strings.Strings.merge_loop0_loop1.body at hx
    unbind hx with ⟨o, it⟩, h1
    have some_ : o = some (x, row) ∧ alloc.vec.Vec.val it.fst = inputs ∧ alloc.vec.Vec.val it.snd = rows := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at h1
      unbind h1 with ⟨oa, a'⟩, h2
      change alloc.vec.into_iter.IteratorIntoIter.next _ = _ at h2
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h2
      split at h2
      · next e => rw [left] at e; cases e
      next e =>
      rw [left] at e; cases e; cases same h2
      dsimp only at h1
      unbind h1 with ⟨ob, b'⟩, h3
      change alloc.vec.into_iter.IteratorIntoIter.next _ = _ at h3
      unfold alloc.vec.into_iter.IteratorIntoIter.next at h3
      split at h3
      · next e => rw [right_] at e; cases e
      next e =>
      rw [right_] at e; cases e; cases same h3
      cases same h1
      exact ⟨rfl, by simp, by simp⟩
    obtain ⟨rfl, tail, tail'⟩ := some_
    obtain ⟨key, bytes⟩ := x
    simp only [uncurry_apply_pair] at hx
    unbind hx with i1, h2
    unbind hx with size, h3
    unbind hx with ps1, h4
    cases same hx
    have here := index_ok _ _ _ _ h2
    obtain ⟨new, grown, count, others, found⟩ := ih rows tail tail' (by simpa using len) run
    refine ⟨⟨pool, row, size⟩ :: new, by rw [grown, pushed h4]; simp, by simp [count], fun k no => ?_, fun nodup n k s r one two => ?_⟩
    · rw [others k (fun x mem => no x (List.mem_cons_of_mem _ mem)), here, ite_eq_right fun e => no (key, bytes) (by simp) e.symm]
    · rw [List.map_cons, List.nodup_cons] at nodup
      cases n with
      | succ n => exact found nodup.2 n k s r (by simpa using one) (by simpa using two)
      | zero =>
        cases one
        cases two
        refine ⟨alloc.vec.Vec.len ps, ⟨pool, row, size⟩, ?_, ?_, rfl, rfl, ?_⟩
        · rw [others key (fun x mem e => nodup.1 (List.mem_map.mpr ⟨x, mem, e⟩)), here, ite_eq_left rfl]
        · show ps'.val[ps.val.length]? = _
          rw [grown, pushed h4]; simp
        · rw [lifted h3]; exact widened (Slice.len bytes)

abbrev Group := Str × alloc.vec.Vec (Key × Slice Std.U8)

/-- What is true of the segments of a group, which is number `j`. -/
def Pooled (s : strings.Strings) (j : Nat) (g : Group) : Prop :=
  ∃ pool, s.pools.val[j]? = some pool ∧ pool.base = none ∧ ∀ key seg, (key, seg) ∈ g.2.val → ∃ (at_ : Std.Usize) (p : strings.Pieces),
    strings.PieceIndex.get s.index key = ok (some at_) ∧ s.pieces.val[at_.val]? = some p ∧ p.pool.val = j ∧ p.size.val = seg.val.length ∧
      RowsOf pool.bytes.val seg.val p.offsets

/-- A pool consists of strings of its group. It has no address yet. -/
def Pure (s : strings.Strings) (j : Nat) (g : Group) : Prop :=
  ∃ pool ns, s.pools.val[j]? = some pool ∧ pool.base = none ∧ pool.bytes.val = joined ns ∧ ∀ n ∈ ns, ∃ x ∈ g.2.val, ∃ ts, Split x.2.val ts ∧ n ∈ ts

theorem pools_loop (laid : LaysOut (σ := σ)) {par : Option bald_par.Par} : ∀ (gs : List Group) {v : alloc.vec.Vec strings.Pool}
    {i : strings.PieceIndex} {ps : alloc.vec.Vec strings.Pieces} {s : strings.Strings},
    strings.Strings.merge_loop0 gs par v i ps = ok (.Ok s) → (gs.flatMap (·.2.val.map (·.1))).Nodup →
    ∃ pools pieces, s.pools.val = v.val ++ pools ∧ s.pieces.val = ps.val ++ pieces ∧ pools.length = gs.length ∧
      (∀ k, k ∉ gs.flatMap (·.2.val.map (·.1)) → strings.PieceIndex.get s.index k = strings.PieceIndex.get i k) ∧
      ∀ j g, gs[j]? = some g → Pooled s (v.val.length+j) g ∧ Pure s (v.val.length+j) g := by
  intro gs
  induction gs with
  | nil =>
    intro v i ps s run _
    unfold strings.Strings.merge_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold strings.Strings.merge_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    cases same h1
    cases same hx
    cases same run
    exact ⟨[], [], by simp, by simp, rfl, fun _ _ => rfl, by simp⟩
  | cons g gs ih =>
    intro v i ps s run nodup
    obtain ⟨label, inputs⟩ := g
    unfold strings.Strings.merge_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    unfold strings.Strings.merge_loop0.body at hx
    unbind hx with ⟨o, it⟩, h1
    cases same h1
    simp only [List.head?_cons, List.tail_cons, uncurry_apply_pair] at hx
    unbind hx with iter2, h2
    change (ok _ : Result _) = _ at h2
    cases same h2
    unbind hx with ⟨contents, failed⟩, h3
    simp only [uncurry_apply_pair] at hx
    cases failed with
    | some r =>
      cases same hx
      cases same run
      obtain ⟨e, bad⟩ := stops_ok inputs.val (by
        have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref inputs) 0
        rwa [List.drop_zero, show (alloc.vec.Vec.deref inputs).val = inputs.val from Slice.from_val _ _] at this) h3
      cases bad
    | none =>
    dsimp only at hx
    unbind hx with ⟨bytes, offsets⟩, h4
    simp only [uncurry_apply_pair] at hx
    unbind hx with ii, h5
    change (ok _ : Result _) = _ at h5
    cases same h5
    unbind hx with iter3, h6
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at h6
    unbind h6 with other, h6'
    change (ok _ : Result _) = _ at h6'
    cases same h6'
    cases same h6
    unbind hx with ⟨i1, ps1⟩, h7
    simp only [uncurry_apply_pair] at hx
    unbind hx with text, h8
    unbind hx with v1, h9
    cases same hx
    have over : (core.iter.traits.iterator.IteratorSliceIter (Key × Slice Std.U8)).Yields ⟨alloc.vec.Vec.deref inputs, 0⟩ inputs.val := by
      have := core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref inputs) 0
      rwa [List.drop_zero, show (alloc.vec.Vec.deref inputs).val = inputs.val from Slice.from_val _ _] at this
    have contents_ : contents.val = inputs.val.map (·.2) := by rw [contents_ok inputs.val over h3]; simp [alloc.vec.Vec.with_capacity]
    obtain ⟨merged, sources⟩ := merge_ok laid h4
    rw [show (alloc.vec.Vec.deref contents).val = contents.val from Slice.from_val _ _, contents_] at merged sources
    have len : inputs.val.length = offsets.val.length := by simpa using merged.length_eq
    rw [List.flatMap_cons, List.nodup_append] at nodup
    obtain ⟨own, theirs, apart⟩ := nodup
    obtain ⟨new, grown, count, others, found⟩ := pieces_ok inputs.val offsets.val rfl rfl len h7
    obtain ⟨pools, pieces, a, b, c, d, e⟩ := ih run theirs
    have a : s.pools.val = v.val ++ ⟨text, bytes, none⟩ :: pools := by rw [a, pushed h9]; simp
    refine ⟨⟨text, bytes, none⟩ :: pools, new ++ pieces, a, by rw [b, grown]; simp, by simp [c], fun k no => ?_, fun j g at_ => ?_⟩
    · rw [List.flatMap_cons, List.mem_append, not_or] at no
      rw [d k no.2]
      exact others k fun x mem e => no.1 (List.mem_map.mpr ⟨x, mem, e⟩)
    · cases j with
      | succ j =>
        have := e j g (by simpa using at_)
        rwa [show v1.val.length+j = v.val.length+(j+1) by rw [pushed h9]; simp; omega] at this
      | zero =>
        cases at_
        constructor
        rotate_left
        · obtain ⟨ns, is, own⟩ := sources
          refine ⟨⟨text, bytes, none⟩, ns, by rw [a]; simp, rfl, is, fun n mem => ?_⟩
          obtain ⟨_, im, rest⟩ := own n mem
          obtain ⟨x, xm, rfl⟩ := List.mem_map.mp im
          exact ⟨x, xm, rest⟩
        refine ⟨⟨text, bytes, none⟩, by rw [a]; simp, rfl, fun key seg mem => ?_⟩
        obtain ⟨n, ln, is⟩ := List.mem_iff_getElem.mp mem
        have ln' : n < offsets.val.length := by rw [← len]; exact ln
        obtain ⟨at_, p, one, two, three, four, five⟩ := found own n key seg offsets.val[n] (by rw [List.getElem?_eq_getElem ln, is]) (List.getElem?_eq_getElem ln')
        refine ⟨at_, p, ?_, ?_, by rw [three]; rfl, five, ?_⟩
        · rw [d key (fun h => apart key (List.mem_map.mpr ⟨_, mem, rfl⟩) key h rfl)]; exact one
        · rw [b, List.getElem?_append_left (List.getElem?_eq_some_iff.mp two).1]; exact two
        · have := (List.forall₂_iff_get.mp merged).2 n (by simpa using ln) ln'
          simp only [List.get_eq_getElem, List.getElem_map, is] at this
          rw [four]; exact this

/-- **Every segment is in the pool of its group.** Each is in one group, and once. Nothing else is in the pool. -/
theorem pools_ok (laid : LaysOut (σ := σ)) {par : Option bald_par.Par} {groups : alloc.collections.btree.map.BTreeMap Str (alloc.vec.Vec (Key × Slice Std.U8)) alloc.alloc.Global}
    {s : strings.Strings} (run : strings.Strings.merge par groups = ok (.Ok s)) (once : (groups.entries.flatMap (·.2.val.map (·.1))).Nodup) :
    s.pools.val.length = groups.entries.length ∧ ∀ j g, groups.entries[j]? = some g → Pooled s j g ∧ Pure s j g := by
  unfold strings.Strings.merge at run
  unbind run with i, h1
  unbind run with it, h2
  cases same h2
  obtain ⟨pools, pieces, a, -, c, -, e⟩ := pools_loop laid groups.entries run once
  exact ⟨by rw [a]; simpa using c, fun j g at_ => by simpa using e j g at_⟩

/-- **A segment starts inside its pool,** where its first string is. -/
theorem start_ok {s : strings.Strings} {j : Nat} {g : Group} (h : Pooled s j g) {key : Key} {segment : Slice Std.U8} (mem : (key, segment) ∈ g.2.val)
    (some_ : segment.val ≠ []) : ∃ (at_ : Std.Usize) (p : strings.Pieces) (pool : strings.Pool) (row : Std.U64 × Std.U64),
      strings.PieceIndex.get s.index key = ok (some at_) ∧ s.pieces.val[at_.val]? = some p ∧ p.pool.val = j ∧ s.pools.val[j]? = some pool ∧
        p.offsets.val[0]? = some row ∧ row.2.val < pool.bytes.val.length := by
  obtain ⟨pool, there, -, all⟩ := h
  obtain ⟨at_, p, found, piece, is, -, ts, split, -, holds⟩ := all key segment mem
  cases ts with
  | nil => exact absurd split.all some_
  | cons t ts =>
    generalize rows : p.offsets.val = l at holds
    cases holds with
    | cons first _ =>
      refine ⟨at_, p, pool, _, found, piece, is, there, by rw [rows]; rfl, ?_⟩
      have := congrArg List.length first
      simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil] at this
      omega

/-- Where string `j` starts. -/
theorem starts_at (a : Nat) (ts : List Text) (j : Nat) (lt : j < ts.length) : (starts a ts)[j]? = some (a+(joined (ts.take j)).length) := by
  induction ts generalizing a j with
  | nil => cases lt
  | cons t ts ih =>
    cases j with
    | zero => simp [starts, joined]
    | succ j =>
      rw [starts, List.getElem?_cons_succ, ih _ j (by simpa using lt), List.take_succ_cons]
      simp [joined]; omega

theorem joined_mono (ts : List Text) {i j : Nat} (le : i ≤ j) : (joined (ts.take i)).length ≤ (joined (ts.take j)).length := by
  rw [show j = i+(j-i) by omega, List.take_add, joined_append, List.length_append]
  omega

theorem joined_next {ts : List Text} {j : Nat} {t : Text} (at_ : ts[j]? = some t) :
    (joined (ts.take (j+1))).length = (joined (ts.take j)).length+t.length+1 := by
  rw [List.take_add_one, at_, joined_append, List.length_append]
  simp [joined]; omega

/-- **An offset in a string, or at its zero, leads to that place of the string in the pool.** The pool has bytes `bytes` and is at `base`. -/
theorem address_ok {s : strings.Strings} {key : Key} {at_ : Std.Usize} {p : strings.Pieces} {pool : strings.Pool} {segment : List Std.U8} {base : Std.U64}
    (index : strings.PieceIndex.get s.index key = ok (some at_)) (pieces : s.pieces.val[at_.val]? = some p) (there : s.pools.val[p.pool.val]? = some pool)
    (based : pool.base = some base) (fits : base.val+pool.bytes.val.length ≤ Std.U64.max) (size : p.size.val = segment.length)
    (rows : RowsOf pool.bytes.val segment p.offsets) {offset : Std.U64} {r : Option Std.U64} (run : strings.Strings.address s key offset = ok r) :
    ∃ ts, Split segment ts ∧ ∀ (j : Nat) t d, ts[j]? = some t → d ≤ t.length → offset.val = (joined (ts.take j)).length+d →
      ∃ o a : Std.U64, Holds pool.bytes.val o.val t ∧ r = some a ∧ a.val = base.val+o.val+d := by
  obtain ⟨ts, split, first, holds⟩ := rows
  refine ⟨ts, split, fun j t d tj le offset_ => ?_⟩
  unfold strings.Strings.address at run
  rw [index, bind_ok] at run
  unbind run with cf, h1
  cases same h1
  dsimp only at run
  unbind run with p', h2
  cases (index_at h2).symm.trans pieces
  have lt := (List.getElem?_eq_some_iff.mp tj).1
  have after := joined_next tj
  have total := joined_mono ts (show j+1 ≤ ts.length by omega)
  rw [List.take_length, ← split.all, ← size] at total
  have small : offset.val ≤ p.size.val := by omega
  have count : p.offsets.val.length = ts.length := holds.length_eq
  have begins : ∀ i (h : i < p.offsets.val.length), p.offsets.val[i].1.val = (joined (ts.take i)).length := by
    intro i h
    have one := congrArg (·[i]?) first
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some] at one
    rw [starts_at 0 ts i (by omega)] at one
    simpa using one
  split at run
  · next big => exact absurd small (by scalar_tac)
  unbind run with i, h3
  have i_ : i.val = j+1 := by
    obtain ⟨i', run3, is⟩ := Straight.result (core.slice.Slice.partition_point.spec
      strings.Strings.address.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool (alloc.vec.Vec.deref p.offsets) offset (j+1)
      (by rw [show (alloc.vec.Vec.deref p.offsets).val = p.offsets.val from Slice.from_val _ _]; omega) (fun i hi => by
        have hi' : i < p.offsets.val.length := by rwa [show (alloc.vec.Vec.deref p.offsets).val = p.offsets.val from Slice.from_val _ _] at hi
        have row : (alloc.vec.Vec.deref p.offsets).val[i] = p.offsets.val[i] := by
          simp only [show (alloc.vec.Vec.deref p.offsets).val = p.offsets.val from Slice.from_val _ _]
        rw [row]
        show strings.Strings.address.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut offset p.offsets.val[i] = _
        unfold strings.Strings.address.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut
        have start := begins i hi'
        generalize p.offsets.val[i] = row' at start ⊢
        obtain ⟨from_, to_⟩ := row'
        have same_ : from_ ≤ offset ↔ i < j+1 := by
          rw [UScalar.le_equiv, start]
          constructor
          · intro h
            by_contra no
            have := joined_mono ts (show j+1 ≤ i by omega)
            omega
          · intro h
            have := joined_mono ts (show i ≤ j by omega)
            omega
        show ok (decide (from_ ≤ offset), offset) = _
        rw [decide_eq_decide.mpr same_]))
    cases same (run3.symm.trans h3)
    exact is
  unbind run with o1, h4
  unbind run with cf1, h5
  obtain ⟨k, rfl, k_⟩ : ∃ k, o1 = some k ∧ k.val = j := by
    have spec := Std.Usize.checked_sub_bv_spec i 1#usize
    have o1_ := lifted h4
    have one : (1#usize : Std.Usize).val = 1 := rfl
    cases found : Std.Usize.checked_sub i 1#usize with
    | none => rw [found] at spec; simp only [one] at spec; omega
    | some k => rw [found] at spec; exact ⟨k, o1_.trans found, by rw [spec.2.1, one]; omega⟩
  cases same h5
  dsimp only at run
  unbind run with ⟨start, target⟩, h6
  simp only [uncurry_apply_pair] at run
  unbind run with pool', h7
  cases (index_at h7).symm.trans there
  unbind run with cf2, h8
  rw [based] at h8
  cases same h8
  dsimp only at run
  unbind run with i1, h9
  unbind run with i2, h10
  unbind run with i3, h11
  have lj : j < p.offsets.val.length := by omega
  have row : p.offsets.val[j] = (start, target) := by
    have := index_at h6
    rw [k_, List.getElem?_eq_getElem lj] at this
    exact Option.some.inj this
  have start_ := begins j lj
  have held := (List.forall₂_iff_get.mp holds).2 j lj lt
  simp only [List.get_eq_getElem, row] at start_ held
  rw [show ts[j] = t from (List.getElem?_eq_some_iff.mp tj).2] at held
  have inside : target.val+(t.length+1) ≤ pool.bytes.val.length := by
    have := congrArg List.length held
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at this
    omega
  have i1_ := plus64 (by first | exact .inl h9 | exact .inr h9) (by omega)
  have i2_ := minus64 (by first | exact .inl h10 | exact .inr h10) (by omega)
  have i3_ := plus64 (by first | exact .inl h11 | exact .inr h11) (by omega)
  exact ⟨target, i3, held, (same run).symm, by omega⟩

/-- **No pool has an address** before anything is placed. -/
theorem unplaced {s : strings.Strings} {groups : List Group} (count : s.pools.val.length = groups.length) (all : ∀ j g, groups[j]? = some g → Pooled s j g ∧ Pure s j g) :
    ∀ j : Nat, (s.pools.val[j]?).bind (·.base) = none := by
  intro j
  cases e : s.pools.val[j]? with
  | none => rfl
  | some pool =>
    have lt := (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨pool', _, there, free, _⟩ := (all j _ (List.getElem?_eq_getElem (count ▸ lt))).2
    cases e.symm.trans there
    exact free

#print axioms pools_ok
#print axioms unplaced
#print axioms start_ok
#print axioms address_ok

end MergeStrings
