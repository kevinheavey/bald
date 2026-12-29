import WasmChunks
import WasmSegmentWrite

/-! The data section of a movable module. One segment, at the base that a loader picks, has all bytes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_segments WasmRun LinkBytes
open CoreLink (Codec putAll)
open core.iter.traits.iterator core.slice.iter
open WasmSegment (Chunk reads byte_last)
namespace WasmData
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Bytes := alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)

def text : Bytes → List Std.U8
  | .Borrowed b => b.val
  | .Owned v => v.val

theorem deref_text (b : Bytes) {s : Slice Std.U8}
    (h : alloc.borrow.Cow.deref (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) b = ok s) : s.val = text b := by
  cases b with
  | Borrowed b => cases same h; rfl
  | Owned v =>
    have := same (show ok (alloc.vec.Vec.deref v) = ok s from h)
    rw [← this]; simp [text, alloc.vec.Vec.deref]

/-- The bytes that a segment stores, with their address. -/
def laid (o : segments.Output) : Chunk := (o.runtime.address.val, text o.bytes)

/-- Whether the segment for all data has this one. Thread-local ones can be `separate`. -/
def shared (separate : Bool) (o : segments.Output) : Bool := o.runtime.index.isSome && !(separate && o.runtime.tls)

theorem end_loop {separate : Bool} {os : List segments.Output} {i : Iter segments.Output} (all : (IteratorSliceIter _).Yields i os)
    (low : ∀ o ∈ os, (laid o).stop < 2^64)
    {e e' : Option Std.U64} (run : segments.combined_loop0 i separate e = ok e') :
    (e' = none ↔ e = none ∧ os.filter (shared separate) = []) ∧
    ∀ n, e' = some n → (∀ m, e = some m → m.val ≤ n.val) ∧ ∀ o ∈ os.filter (shared separate), (laid o).stop ≤ n.val := by
  induction os generalizing i e with
  | nil =>
    cases all with | nil stop =>
    have stop : IteratorSliceIter.next i = _ := stop
    unfold segments.combined_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.combined_loop0.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨by simp, fun n e => ⟨fun m e' => by rw [e] at e'; cases e'; exact Nat.le_refl _, by simp⟩⟩
  | cons o os ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    have next_ : IteratorSliceIter.next i = _ := next_
    have ih := @ih _ rest (fun x h => low x (by simp [h]))
    unfold segments.combined_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.combined_loop0.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    cases index : o.runtime.index with
    | none =>
      have is : shared separate o = false := by simp [shared, index]
      rw [index] at hx
      cases same hx
      have := ih run
      rwa [List.filter_cons, is]
    | some k =>
    simp only [index, core.option.Option.is_some, Option.isSome, ite_true] at hx
    by_cases apart : separate = true ∧ o.runtime.tls = true
    · have is : shared separate o = false := by simp [shared, apart]
      simp only [apart, ite_true] at hx
      cases same hx
      have := ih run
      rwa [List.filter_cons, is]
    have is : shared separate o = true := by
      cases separate <;> cases tls : o.runtime.tls <;> simp_all [shared]
    have stops : (laid o).stop = o.runtime.address.val+(text o.bytes).length := rfl
    have below := low o (by simp)
    rw [stops] at below
    have next_end : ∃ m : Std.U64, x = cont (t, some m) ∧ (laid o).stop ≤ m.val ∧ ∀ k, e = some k → k.val ≤ m.val := by
      have ⟨a, b⟩ : (separate = false ∨ o.runtime.tls = false) ∧ True := ⟨by cases separate <;> simp_all, trivial⟩
      rcases a with a | a <;> simp only [a, Bool.false_eq_true, ite_false, ite_self] at hx
      all_goals
        unbind hx with s, hs
        unbind hx with n, hn
        unbind hx with stop, h1
        unbind hx with old, h2
        unbind hx with top, h3
        refine ⟨top, (same hx).symm, ?_, ?_⟩
        all_goals
          have s_ := congrArg List.length (deref_text _ hs)
          have n_ : n.val = s.val.length := by
            rw [lifted hn, UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by change s.val.length < 2^64; rw [s_]; scalar_tac)
          have stop_ := plus64 (by first | exact .inl h1 | exact .inr h1) (by rw [n_, s_]; scalar_tac)
          have top_ : top.val = max stop.val old.val := by 
            rw [lifted h3]
            unfold core.cmp.impls.OrdU64.max
            split
            · next lt => have lt : old.val < stop.val := lt; omega
            · next lt => have lt : ¬old.val < stop.val := lt; omega
        · rw [stops]; omega
        · rintro k rfl
          have : old = k := lifted h2
          subst this; omega
    obtain ⟨m, rfl, le, more⟩ := next_end
    obtain ⟨none_, every⟩ := ih run
    rw [List.filter_cons, is]
    refine ⟨by rw [none_]; simp, fun n eq => ?_⟩
    obtain ⟨a, b⟩ := every n eq
    have := a m rfl
    exact ⟨fun k h => (more k h).trans this, by simpa using ⟨le.trans this, by simpa using b⟩⟩

/-- The bytes at a range are replaced. -/
theorem range_ok {v : Buffer} {i j : Std.Usize} {x : Slice Std.U8} {back} (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    ⟨i, j⟩ = ok (x, back)) : i.val ≤ j.val ∧ j.val ≤ v.val.length ∧ x.val.length = j.val-i.val ∧
      ∀ t : Slice Std.U8, t.val.length = j.val-i.val → (back t).val = v.val.take i.val ++ t.val ++ v.val.drop j.val := by
  change (do let (s, back) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨i, j⟩ v.slice; ok (_, _)) = _ at h
  unbind h with y, hy
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hy
  split at hy
  rotate_left
  · simp at hy
  next inside =>
  cases same hy
  cases same h
  simp only [UScalar.le_equiv, Slice.length] at inside
  have inside : i.val ≤ j.val ∧ j.val ≤ v.val.length := inside
  refine ⟨inside.1, inside.2, ?_, fun t len => ?_⟩
  · change (Slice.from (List.slice i.val j.val v.val) _).val.length = _
    simp only [Slice.from_val, List.slice, List.length_drop, List.length_take]; omega
  · change (Slice.from (v.val.setSlice! i.val t.val) _).val = _
    refine (Slice.from_val _ _).trans ?_
    unfold List.setSlice!
    have few : min t.val.length (v.val.length-i.val) = j.val-i.val := by omega
    simp only [few, List.append_assoc]
    rw [show t.val.take (j.val-i.val) = t.val by rw [← len, List.take_length], show i.val+(j.val-i.val) = j.val by omega]

theorem byte_loop {separate : Bool} {os : List segments.Output} {i : Iter segments.Output} (all : (IteratorSliceIter _).Yields i os)
    {b b' : Buffer} (run : segments.combined_loop1 i separate b = ok b')
    (inside : ∀ o ∈ os.filter (shared separate), (laid o).stop ≤ b.val.length) {done_ : List Chunk}
    (before : ∀ a, (lt : a < b.val.length) → b.val[a] = reads done_ a)
    (order : (done_ ++ (os.filter (shared separate)).map laid).Pairwise fun a b => a.stop ≤ b.1) :
    b'.val.length = b.val.length ∧
      ∀ a, (lt : a < b'.val.length) → b'.val[a] = reads (done_ ++ (os.filter (shared separate)).map laid) a := by
  induction os generalizing i b done_ with
  | nil =>
    cases all with | nil stop =>
    have stop : IteratorSliceIter.next i = _ := stop
    unfold segments.combined_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.combined_loop1.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨rfl, by simpa using before⟩
  | cons o os ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    have next_ : IteratorSliceIter.next i = _ := next_
    have ih := @ih _ rest
    unfold segments.combined_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.combined_loop1.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    cases index : o.runtime.index with
    | none =>
      have is : shared separate o = false := by simp [shared, index]
      rw [index] at hx
      cases same hx
      rw [List.filter_cons, is] at inside order ⊢
      exact ih run inside before order
    | some k =>
    simp only [index, core.option.Option.is_some, Option.isSome, ite_true] at hx
    by_cases apart : separate = true ∧ o.runtime.tls = true
    · have is : shared separate o = false := by simp [shared, apart]
      simp only [apart, ite_true] at hx
      cases same hx
      rw [List.filter_cons, is] at inside order ⊢
      exact ih run inside before order
    have is : shared separate o = true := by
      cases separate <;> cases tls : o.runtime.tls <;> simp_all [shared]
    rw [List.filter_cons, is] at inside order ⊢
    simp only [ite_true, List.map_cons] at inside order ⊢
    have stops : (laid o).stop = o.runtime.address.val+(text o.bytes).length := rfl
    have le := inside o (by simp)
    have room := b.property
    have next_bytes : ∃ m : Buffer, x = cont (t, m) ∧
        m.val = b.val.take o.runtime.address.val ++ text o.bytes ++ b.val.drop (laid o).stop := by
      rw [stops] at le ⊢
      have ⟨a, _⟩ : (separate = false ∨ o.runtime.tls = false) ∧ True := ⟨by cases separate <;> simp_all, trivial⟩
      rcases a with a | a <;> simp only [a, Bool.false_eq_true, ite_false, ite_self] at hx
      all_goals
        unbind hx with start, h1
        unbind hx with s, hs
        unbind hx with stop, h2
        unbind hx with y, h3
        obtain ⟨old, back⟩ := y
        simp only [uncurry_apply_pair] at hx
        unbind hx with new, h4
        cases same hx
        refine ⟨_, rfl, ?_⟩
        have s_ := deref_text _ hs
        have start_ : start.val = o.runtime.address.val := by
          rw [lifted h1, UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        have stop_ : stop.val = start.val+s.val.length := plus (by first | exact .inl h2 | exact .inr h2) (by
          change start.val+s.val.length ≤ _; rw [start_, s_]; scalar_tac)
        have new_ : new = s := by
          unfold core.slice.Slice.copy_from_slice at h4
          split at h4
          · exact (same h4).symm
          · simp at h4
        subst new_
        obtain ⟨_, _, _, put⟩ := range_ok h3
        rw [put _ (by omega), start_, s_, stop_, start_, s_]
    obtain ⟨m, rfl, m_⟩ := next_bytes
    have m_len : m.val.length = b.val.length := by
      rw [m_, List.length_append, List.length_append, List.length_take, List.length_drop]
      rw [stops] at le ⊢
      omega
    have := @ih m run (fun x h => by rw [m_len]; exact inside x (by simp [h])) (done_ ++ [laid o]) ?_ (by simpa using order)
    · rw [m_len] at this
      simpa using this
    intro a lt
    have first : (laid o).1 = o.runtime.address.val := rfl
    have second : (laid o).2 = text o.bytes := rfl
    rw [byte_last (fun d hd => (List.pairwise_append.mp order).2.2 d hd _ (by simp)), first, second]
    have old := before a (by omega)
    have := stops
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, m_]
    split
    · next h =>
      have here : a-o.runtime.address.val < (text o.bytes).length := by omega
      rw [List.append_assoc, List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
        show a-min o.runtime.address.val b.val.length = a-o.runtime.address.val by omega, List.getElem?_append_left here,
        List.getElem?_eq_getElem here]
      rfl
    · next h =>
      rw [← old, ← List.getElem?_eq_getElem]
      by_cases early : a < o.runtime.address.val
      · rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt early]
      · rw [List.getElem?_append_right (by rw [List.length_append, List.length_take]; omega), List.length_append, List.length_take,
          List.getElem?_drop]
        congr 1; omega

theorem combined_ok {separate : Bool} {s : Slice segments.Output} {r} (run : segments.combined s separate = ok (.Ok r))
    (low : ∀ o ∈ s.val, (laid o).stop < 2^64) (order : s.val.Pairwise fun a b => (laid a).stop ≤ (laid b).1) :
    (r = none ↔ s.val.filter (shared separate) = []) ∧
    ∀ b, r = some b → (∀ o ∈ s.val.filter (shared separate), (laid o).stop ≤ b.val.length) ∧
      ∀ a, (lt : a < b.val.length) → b.val[a] = reads ((s.val.filter (shared separate)).map laid) a := by
  unfold segments.combined at run
  unbind run with it, h1
  cases same h1
  unbind run with e, h2
  have all : (IteratorSliceIter segments.Output).Yields ⟨s, 0⟩ s.val := by simpa using Iterator.Yields.ofSlice s 0
  obtain ⟨none_, every⟩ := end_loop all low h2
  cases e with
  | none =>
    cases same run
    exact ⟨by simpa using none_, nofun⟩
  | some stop =>
  dsimp only at run
  unbind run with r, hr
  rcases index_ok hr with ⟨n, rfl, hn⟩ | rfl
  rotate_left
  · rw [branch_err, bind_ok] at run
    obtain ⟨_, eq⟩ := residual_err run
    cases eq
  passes run
  unbind run with zeros, h3
  unbind run with it, h4
  cases same h4
  unbind run with b, h5
  cases same run
  obtain ⟨w, run', zeros_, -⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n rfl)
  cases same (run'.symm.trans h3)
  obtain ⟨_, inside⟩ := every stop rfl
  have len : zeros.val.length = n.val := by rw [zeros_, List.length_replicate]
  obtain ⟨len', at_⟩ := byte_loop all h5 (done_ := []) (by rw [len, hn]; exact inside) (fun a lt => by simp [zeros_, reads])
    (by rw [List.nil_append]; exact List.pairwise_map.mpr (order.sublist List.filter_sublist))
  refine ⟨by simpa using none_, fun b' e => ?_⟩
  cases e
  exact ⟨by rw [len', len, hn]; exact inside, by simpa using at_⟩

#print axioms combined_ok

theorem byte_ok {v w : Buffer} {x : Std.U8} (h : alloc.vec.Vec.push v x = ok w) : bytes w.val = bytes v.val ++ CoreLink.single (raw x) := by
  rw [pushed h, bytes_append]; rfl

/-- A blob that was written had room. -/
theorem blob_ok {v w : Buffer} {s : Slice Std.U8} (h : bald_wasm_segments.bald_wasm_binary.binary.blob v s = ok w) (room : v.val.length+5 ≤ Std.Usize.max) :
    s.val.length < 2^32 ∧ bytes w.val = bytes v.val ++ Codec.blob.put (bytes s.val) := by
  unfold bald_wasm_segments.bald_wasm_binary.binary.blob at h
  unbind h with r, hr
  unbind h with n, hn
  unbind h with u, hu
  rcases small hr with ⟨x, rfl, hx⟩ | rfl
  rotate_left
  · simp [core.result.Result.expect] at hn
  cases same hn
  have hx : n.val = s.val.length := hx
  refine ⟨by rw [← hx]; scalar_tac, ?_⟩
  rw [extended h, bytes_append, uint_ok room hu, hx, ByteArray.append_assoc]
  show _ ++ (_ ++ _) = _ ++ (Codec.u32.put (bytes s.val).size ++ _)
  rw [bytes_size]

theorem passive_piece (wide : Bool) (p : Slice Std.U8) : piece wide (none, p) = CoreLink.single (raw 1#u8) ++ Codec.blob.put (bytes p.val) := by
  have one : Codec.u32.put 1 = CoreLink.single (raw 1#u8) := by
    show CoreLink.putUnsigned 1 = _
    rw [CoreLink.putUnsigned]; rfl
  show (Codec.u32.put 1 ++ Codec.u32.put p.val.length) ++ bytes p.val = _ ++ (Codec.u32.put (bytes p.val).size ++ _)
  rw [one, bytes_size, ByteArray.append_assoc]

/-- The passive segments. -/
theorem passive_loop {I : Type} {it : Iterator I (Slice Std.U8)} {ps : List (Slice Std.U8)} {i : I} (all : it.Yields i ps) {v w : Buffer}
    (run : segments.emit_movable_loop0 it i v = ok w)
    (room : v.val.length+16+(putAll (piece false) (ps.map (none, ·))).size ≤ Std.Usize.max) :
    bytes w.val = bytes v.val ++ putAll (piece false) (ps.map (none, ·)) := by
  induction ps generalizing i v with
  | nil =>
    cases all with | nil stop =>
    unfold segments.emit_movable_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.emit_movable_loop0.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    simp [putAll]
  | cons p ps ih =>
    cases all with | cons next_ rest =>
    unfold segments.emit_movable_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.emit_movable_loop0.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with v1, h1
    unbind hx with v2, h2
    cases same hx
    rw [List.map_cons, CoreLink.putAll_cons, ByteArray.size_append] at room
    have one := byte_ok h1
    have len1 : v1.val.length = v.val.length+1 := by rw [pushed h1]; simp
    obtain ⟨_, two⟩ := blob_ok h2 (by omega)
    have here : bytes v2.val = bytes v.val ++ piece false (none, p) := by
      rw [two, one, ByteArray.append_assoc, passive_piece]
    have len2 := congrArg ByteArray.size here
    rw [ByteArray.size_append, bytes_size, bytes_size] at len2
    rw [ih rest run (by omega), here, List.map_cons, CoreLink.putAll_cons, ByteArray.append_assoc]

/-- The templates that threads copy: each stored thread-local segment, by itself. -/
def templates (os : List segments.Output) : List segments.Output := os.filter fun o => o.runtime.tls && o.runtime.index.isSome

def template (o : segments.Output) : ByteArray := CoreLink.single (raw 1#u8) ++ Codec.blob.put (bytes (text o.bytes))

theorem template_loop {os : List segments.Output} {i : Iter segments.Output} (all : (IteratorSliceIter _).Yields i os) {v w : Buffer}
    (run : segments.emit_movable_loop1 i v = ok w)
    (room : v.val.length+16+(putAll template (templates os)).size ≤ Std.Usize.max) :
    bytes w.val = bytes v.val ++ putAll template (templates os) := by
  induction os generalizing i v with
  | nil =>
    cases all with | nil stop =>
    have stop : IteratorSliceIter.next i = _ := stop
    unfold segments.emit_movable_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.emit_movable_loop1.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    simp [putAll, templates]
  | cons o os ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    have next_ : IteratorSliceIter.next i = _ := next_
    unfold segments.emit_movable_loop1 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.emit_movable_loop1.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    cases tls : o.runtime.tls with
    | false =>
      have is : templates (o :: os) = templates os := by simp [templates, tls]
      simp only [tls, Bool.false_eq_true, ite_false] at hx
      cases same hx
      rw [is] at room ⊢
      exact ih rest run room
    | true =>
    cases index : o.runtime.index with
    | none =>
      have is : templates (o :: os) = templates os := by simp [templates, index]
      simp only [tls, index, core.option.Option.is_some, Option.isSome, ite_true, Bool.false_eq_true, ite_false] at hx
      cases same hx
      rw [is] at room ⊢
      exact ih rest run room
    | some k =>
    have is : templates (o :: os) = o :: templates os := by simp [templates, index, tls]
    simp only [tls, index, core.option.Option.is_some, Option.isSome, ite_true] at hx
    unbind hx with v1, h1
    unbind hx with s, hs
    unbind hx with v2, h2
    cases same hx
    rw [is, CoreLink.putAll_cons] at room ⊢
    rw [ByteArray.size_append] at room
    have one := byte_ok h1
    have len1 : v1.val.length = v.val.length+1 := by rw [pushed h1]; simp
    obtain ⟨_, two⟩ := blob_ok h2 (by omega)
    have here : bytes v2.val = bytes v.val ++ template o := by
      rw [two, one, ByteArray.append_assoc, deref_text _ hs]; rfl
    have len2 := congrArg ByteArray.size here
    rw [ByteArray.size_append, bytes_size, bytes_size] at len2
    rw [ih rest run (by omega), here, ByteArray.append_assoc]

/-- The segment for all data, at the address in global `base`. -/
def whole (base : Nat) (b : List Std.U8) : ByteArray :=
  bytes [0#u8, 35#u8] ++ (Codec.u32.put base ++ (CoreLink.single (raw 11#u8) ++ Codec.blob.put (bytes b)))

/-- The contents of the section. -/
def moved (count base : Nat) (passive : List (Slice Std.U8)) (all : Option (List Std.U8)) (own : List segments.Output) : ByteArray :=
  Codec.u32.put count ++ (putAll (piece false) (passive.map (none, ·)) ++ ((all.map (whole base)).getD .empty ++ putAll template own))

theorem section_ok {out w : Buffer} {s : Slice Std.U8} (room : out.val.length+6 ≤ Std.Usize.max)
    (run : bald_wasm_segments.bald_wasm_binary.binary.section out 11#u8 s = ok w) :
    s.val.length < 2^32 ∧ bytes w.val = bytes out.val ++ (CoreLink.single 11 ++ Codec.blob.put (bytes s.val)) := by
  unfold bald_wasm_segments.bald_wasm_binary.binary.section at run
  unbind run with v, hv
  have len : v.val.length = out.val.length+1 := by rw [pushed hv]; simp
  obtain ⟨few, is⟩ := blob_ok run (by omega)
  refine ⟨few, ?_⟩
  rw [is, byte_ok hv, ByteArray.append_assoc]
  rfl

/-- **The data section of a movable module.** -/
theorem emit_movable_ok {I : Type} {it : Iterator I (Slice Std.U8)} {ps : List (Slice Std.U8)} {i : I} (all : it.Yields i ps)
    {output out : Buffer} {count base : Std.U32} {s : Slice segments.Output} {separate : Bool}
    (run : segments.emit_movable it output count i s separate base = ok (.Ok (), out)) (first : output.val.length+6 ≤ Std.Usize.max) :
    ∃ r, segments.combined s separate = ok (.Ok r) ∧
      let c := moved count.val base.val ps (r.map (·.val)) (if separate then templates s.val else [])
      (c.size+16 ≤ Std.Usize.max → c.size < 2^32 ∧ bytes out.val = bytes output.val ++ (CoreLink.single 11 ++ Codec.blob.put c)) := by
  have big : (2 : Nat)^32 ≤ Std.Usize.max+1 := by scalar_tac
  unfold segments.emit_movable at run
  unbind run with v1, h1
  unbind run with v2, h2
  unbind run with r, h3
  cases r with
  | Err e =>
    fails run
    cases same run
  | Ok r =>
  passes run
  refine ⟨r, h3, ?_⟩
  intro c room
  unbind run with v3, h4
  have one := uint_ok (by simp [alloc.vec.Vec.new]; omega) h1
  rw [show (alloc.vec.Vec.new Std.U8).val = [] from rfl, bytes_nil, ByteArray.empty_append] at one
  have len1 := congrArg ByteArray.size one
  rw [bytes_size] at len1
  have size : c.size = (Codec.u32.put count.val).size+((putAll (piece false) (ps.map (none, ·))).size+
      ((((r.map (·.val)).map (whole base.val)).getD .empty).size+(putAll template (if separate then templates s.val else [])).size)) := by
    simp only [c, moved, ByteArray.size_append]
  have two := passive_loop all h2 (by omega)
  have len2 := congrArg ByteArray.size two
  rw [ByteArray.size_append, bytes_size, bytes_size] at len2
  have three : bytes v3.val = bytes v2.val ++ ((r.map (·.val)).map (whole base.val)).getD .empty := by
    cases r with
    | none => cases same h4; simp
    | some b =>
    dsimp only at h4
    have low := u32_size (n := base.val) (by scalar_tac)
    unbind h4 with x, h5
    unbind h4 with v3', h6
    unbind h4 with v4, h7
    unbind h4 with v5, h8
    have x_ : x.val = [0#u8, 35#u8] := by rw [lifted h5]; simp [Array.to_slice, Array.make]
    have a := extended h6
    have a_len : v3'.val.length = v2.val.length+2 := by rw [a, x_]; simp
    change _ = _+(_+((whole base.val b.val).size+_)) at size
    have parts : (whole base.val b.val).size = 2+((Codec.u32.put base.val).size+(1+(Codec.blob.put (bytes b.val)).size)) := by
      simp only [whole, ByteArray.size_append, CoreLink.size_single, bytes_size]; rfl
    have more : 0 < (Codec.blob.put (bytes b.val)).size := by
      show 0 < (Codec.u32.put _ ++ _).size
      rw [ByteArray.size_append]
      have : 0 < (Codec.u32.put (bytes b.val).size).size := by
        show 0 < (CoreLink.putUnsigned _).size
        rw [CoreLink.putUnsigned]
        split <;> simp <;> omega
      omega
    have b_ := uint_ok (by omega) h7
    have b_len := congrArg ByteArray.size b_
    rw [ByteArray.size_append, bytes_size, bytes_size] at b_len
    have c_ := byte_ok h8
    have c_len : v5.val.length = v4.val.length+1 := by rw [pushed h8]; simp
    rw [(blob_ok h4 (by omega)).2, c_, b_, a, x_, bytes_append, show (alloc.vec.Vec.deref b).val = b.val from Slice.from_val _ _]
    simp only [Option.map, Option.getD, whole, ByteArray.append_assoc]
  have len3 := congrArg ByteArray.size three
  rw [ByteArray.size_append, bytes_size, bytes_size] at len3
  have four : ∃ v4 : Buffer, bald_wasm_segments.bald_wasm_binary.binary.section output 11#u8 (alloc.vec.Vec.deref v4) = ok out ∧
      bytes v4.val = bytes v3.val ++ putAll template (if separate then templates s.val else []) := by
    split at run
    · next yes =>
      rw [ite_eq_left yes] at size ⊢
      unbind run with it', h5
      cases same h5
      unbind run with v4, h6
      unbind run with o, h7
      cases same run
      exact ⟨v4, h7, template_loop (by simpa using Iterator.Yields.ofSlice s 0) h6 (by omega)⟩
    · next no =>
      rw [ite_eq_right no]
      unbind run with o, h7
      cases same run
      exact ⟨v3, h7, by simp [putAll]⟩
  obtain ⟨v4, h7, four⟩ := four
  obtain ⟨few, is⟩ := section_ok first h7
  rw [show (alloc.vec.Vec.deref v4).val = v4.val from Slice.from_val _ _] at few is
  have whole_ : bytes v4.val = c := by
    rw [four, three, two, one]
    simp only [c, moved, ByteArray.append_assoc]
  rw [whole_] at is
  exact ⟨by rw [← whole_, bytes_size]; exact few, is⟩

#print axioms emit_movable_ok

end WasmData
