import WasmSegmentJoin

/-! Which bytes go to which address: the patched segments of the inputs, then common symbols, then pools of strings. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_data bald_wasm_image_data.bald_wasm_segments WasmRun
open core.iter.traits.iterator core.slice.iter
namespace WasmSegment
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

theorem slice_at {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  next y e => rw [← same h]; exact e

theorem at_ok {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := slice_at h

abbrev Key := Std.Usize × Std.Usize

/-- Whether the strings of a segment are in a pool. -/
def Pooled (input : Input) (k : Key) (b : Bool) : Prop :=
  ∃ o flag, input.patcher.inputs.objects.val[k.1.val]? = some o ∧ o.data_strings.val[k.2.val]? = some flag ∧
    if flag then ∃ p, bald_wasm_image_data.bald_wasm_strings.strings.Strings.pool input.strings k = ok p ∧ b = p.isSome else b = false

/-- What is pushed for a segment: its bytes as they are if it has no fields, or patched ones. -/
structure Given (input : Input) (k : Key) (e : Entry) : Prop where
  address : ∃ s, bald_wasm_image_data.bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index input.patcher.data_addrs k.1 = ok s ∧
    s.val[k.2.val]? = some (some e.2.1)
  bytes : ∃ o c, input.patcher.inputs.objects.val[k.1.val]? = some o ∧ o.data.val[k.2.val]? = some c ∧ e.2.2.2.1 = c.tls ∧
    (e.2.2.1 = .Borrowed c.bytes ∧ core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize c.relocs = ok true ∨
      core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize c.relocs = ok false ∧ ∃ v before after, e.2.2.1 = .Owned v ∧
        bald_wasm_image_data.bald_wasm_patch.Patcher.patch_data input.patcher k.1 k.2 input.code_offsets before = ok (.Ok v, after))

theorem patched_loop_ok {input : Input} {b : Bool} {ks : List Key} {i : Iter Key} (all : (IteratorSliceIter _).Yields i ks) {p q : pending.Pending}
    {offs offs'} (run : patched_loop input i b p offs input.patcher.inputs.objects = ok (.Ok (q, offs'))) {es : List Entry} (h : Holds p es) :
    ∃ (own : List Key) (new : List Entry), List.Forall₂ (Given input) own new ∧ own.Sublist ks ∧ Holds q (es ++ new) ∧ InOrder q = InOrder p ∧
      (∀ k ∈ ks, ∃ b, Pooled input k b ∧ (b = false → k ∈ own)) ∧ ∀ k ∈ own, Pooled input k false := by
  induction ks generalizing i p offs es with
  | nil =>
    cases all with | nil stop =>
    have stop : IteratorSliceIter.next i = _ := stop
    unfold patched_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold patched_loop.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], [], .nil, .slnil, by simpa using h, rfl, nofun, nofun⟩
  | cons k ks ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    have next_ : IteratorSliceIter.next i = _ := next_
    unfold patched_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold patched_loop.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    obtain ⟨oi, di⟩ := k
    unbind hx with o, h1
    unbind hx with flag, h2
    unbind hx with pooled, h3
    have h1 := at_ok h1
    have h2 := at_ok h2
    have pool : Pooled input (oi, di) pooled := by
      refine ⟨o, flag, h1, h2, ?_⟩
      cases flag with
      | true =>
        unbind h3 with p, hp
        exact ⟨p, hp, (same h3).symm⟩
      | false => exact (same h3).symm
    cases pooled with
    | true =>
      cases same hx
      obtain ⟨own, new, given, sub, holds, kind, every, others⟩ := ih rest run h
      refine ⟨own, new, given, sub.cons _, holds, kind, List.forall_mem_cons.mpr ⟨⟨true, pool, nofun⟩, every⟩, others⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at hx
    unbind hx with row, h4
    unbind hx with a, h5
    unbind hx with r, h6
    cases a with
    | none =>
      cases same h6
      fails hx
      cases same hx
      cases same run
    | some a =>
    cases same h6
    passes hx
    unbind hx with c, h7
    unbind hx with n, h8
    unbind hx with plain, h9
    have h7 := at_ok h7
    have pushed_ : ∃ (e : Entry) (p' : pending.Pending) (offs1 : _), pending.Pending.push p e = ok p' ∧ x = cont (t, p', offs1) ∧ Given input (oi, di) e := by
      have at_ : row.val[di.val]? = some (some a) := slice_at h5
      cases plain with
      | true =>
        simp only [ite_true] at hx
        unbind hx with starts, h10
        unbind hx with omit_, h11
        unbind hx with p', h12
        exact ⟨_, p', _, h12, (same hx).symm, ⟨row, h4, at_⟩, o, c, h1, h7, rfl, .inl ⟨rfl, h9⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hx
        unbind hx with y, h10
        obtain ⟨r, offs1⟩ := y
        simp only [uncurry_apply_pair] at hx
        cases r with
        | Err e =>
          fails hx
          cases same hx
          cases same run
        | Ok v =>
        passes hx
        unbind hx with starts, h11
        unbind hx with omit_, h12
        unbind hx with p', h13
        exact ⟨_, p', _, h13, (same hx).symm, ⟨row, h4, at_⟩, o, c, h1, h7, rfl, .inr ⟨h9, v, _, _, rfl, h10⟩⟩
    obtain ⟨e, p', offs1, push, rfl, given_⟩ := pushed_
    obtain ⟨holds', kind'⟩ := push_ok push h
    obtain ⟨own, new, given, sub, holds, kind, every, others⟩ := ih rest run holds'
    exact ⟨(oi, di) :: own, e :: new, .cons given_ given, sub.cons_cons _, by simpa using holds, kind.trans kind',
      List.forall_mem_cons.mpr ⟨⟨false, pool, fun _ => by simp⟩, fun k mem => by
        obtain ⟨b, a, c⟩ := every k mem
        exact ⟨b, a, fun e => List.mem_cons_of_mem _ (c e)⟩⟩, List.forall_mem_cons.mpr ⟨pool, others⟩⟩

/-- A common symbol is zeros. -/
def IsCommon (c : Std.U64 × Std.U64) (e : Entry) : Prop := e.chunk = (c.1.val, List.replicate c.2.val 0#u8)

/-- A pool that has a place. -/
def IsPool (p : bald_wasm_image_data.bald_wasm_strings.strings.Pool) (e : Entry) : Prop :=
  p.base = some e.2.1 ∧ ∃ s, alloc.vec.Vec.as_slice alloc.alloc.Global p.bytes = ok s ∧ e.2.2.1 = .Borrowed s

theorem pool_loop {ps : List bald_wasm_image_data.bald_wasm_strings.strings.Pool} {i : Iter bald_wasm_image_data.bald_wasm_strings.strings.Pool} (all : (IteratorSliceIter _).Yields i ps)
    {p q : pending.Pending} (run : join_loop0_loop0 i p = ok q) {es : List Entry} (h : Holds p es) :
    ∃ new, List.Forall₂ IsPool ps new ∧ Holds q (es ++ new) ∧ InOrder q = InOrder p := by
  induction ps generalizing i p es with
  | nil =>
    cases all with | nil stop =>
    have stop : IteratorSliceIter.next i = _ := stop
    unfold join_loop0_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold join_loop0_loop0.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨[], .nil, by simpa using h, rfl⟩
  | cons k ks ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    have next_ : IteratorSliceIter.next i = _ := next_
    unfold join_loop0_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold join_loop0_loop0.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with n, h1
    unbind hx with a, h2
    unbind hx with s, h3
    unbind hx with p', h4
    cases same hx
    obtain ⟨holds', kind'⟩ := push_ok h4 h
    obtain ⟨new, given, holds, kind⟩ := ih rest run holds'
    refine ⟨_ :: new, .cons ⟨?_, s, h3, rfl⟩ given, by simpa using holds, kind.trans kind'⟩
    cases base : k.base with
    | none =>
      rw [base] at h2
      simp [core.option.Option.unwrap, Result.ofOption] at h2
    | some b => rw [base] at h2; cases same (show ok b = ok a from h2); rfl

theorem common_loop {I : Type} {it : Iterator I (Std.U64 × Std.U64)} {cs : List (Std.U64 × Std.U64)} {i : I} (all : it.Yields i cs)
    {pools : Slice bald_wasm_image_data.bald_wasm_strings.strings.Pool} {b : Bool} {p : pending.Pending} {offs r done_}
    (run : join_loop0 it i b pools p offs = ok (.Ok r, done_)) {es : List Entry} (h : Holds p es) :
    ∃ (new more : List Entry) (q : pending.Pending), List.Forall₂ IsCommon cs new ∧ List.Forall₂ IsPool pools.val more ∧
      Holds q (es ++ new ++ more) ∧ InOrder q = InOrder p ∧ pending.Pending.finish q = ok (.Ok r.1) ∧ r.2 = offs := by
  induction cs generalizing i p es with
  | nil =>
    cases all with | nil stop =>
    unfold join_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold join_loop0.body at hx
    rw [stop, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    unbind hx with i', h1
    cases same h1
    unbind hx with q, h2
    unbind hx with r', h3
    cases r' with
    | Err e =>
      fails hx
      cases same hx
      cases same run
    | Ok os =>
    passes hx
    cases same hx
    cases same run
    obtain ⟨more, given, holds, kind⟩ := pool_loop (by simpa using Iterator.Yields.ofSlice pools 0) h2 h
    exact ⟨[], more, q, .nil, given, by simpa using holds, kind, h3, rfl⟩
  | cons c cs ih =>
    cases all with | @cons _ t _ _ next_ rest =>
    unfold join_loop0 at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold join_loop0.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    obtain ⟨address, size⟩ := c
    unbind hx with n, h1
    rcases index_ok h1 with ⟨n, rfl, hn⟩ | rfl
    rotate_left
    · fails hx
      cases same hx
      cases same run
    passes hx
    unbind hx with v, h2
    unbind hx with p', h3
    cases same hx
    obtain ⟨w, run', zeros_, -⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n rfl)
    have w_ : w = v := same (run'.symm.trans h2)
    subst w_
    obtain ⟨holds', kind'⟩ := push_ok h3 h
    obtain ⟨new, more, q, given, given', holds, kind, fin, off⟩ := ih rest run holds'
    refine ⟨_ :: new, more, q, .cons ?_ given, given', by simpa using holds, kind.trans kind', fin, off⟩
    show (_, w.val) = _
    rw [zeros_, hn]

/-- **What `join` returns has the bytes of all data at their addresses.** Of the segments, only those of strings that a pool has are left out. -/
theorem join_ok {I : Type} {it : Iterator I (Std.U64 × Std.U64)} {cs : List (Std.U64 × Std.U64)} {i : I} (all : it.Yields i cs)
    {input : Input} (count : input.commons.val = cs.length) {os offs} (run : join it input i = ok (.Ok (os, offs))) :
    ∃ (own : List Key) (one two three : List Entry) (pools : Slice bald_wasm_image_data.bald_wasm_strings.strings.Pool),
      bald_wasm_image_data.bald_wasm_strings.strings.Strings.pools input.strings = ok pools ∧
      List.Forall₂ (Given input) own one ∧ List.Forall₂ IsCommon cs two ∧ List.Forall₂ IsPool pools.val three ∧
      own.Sublist input.data.val ∧ (∀ k ∈ input.data.val, ∃ b, Pooled input k b ∧ (b = false → k ∈ own)) ∧
      (∀ k ∈ own, Pooled input k false) ∧
      let es := one ++ two ++ three
      ((pools.val = [] → cs = [] → es.Pairwise Before) → (es.Pairwise fun a b => Before a b ∨ Before b a ∧ b.chunk.1 < a.chunk.1) →
        ∃ es' : List Entry, es'.Perm es ∧ es'.Pairwise Before ∧ Joined es' os.val) := by
  unfold join at run
  unbind run with pools, h1
  unbind run with none_, h2
  unbind run with ordered, h3
  unbind run with p, h4
  unbind run with r, h5
  cases r with
  | Err e =>
    rw [branch_err, bind_ok] at run
    obtain ⟨_, eq⟩ := residual_err run
    cases eq
  | Ok r =>
  obtain ⟨p', offs'⟩ := r
  passes run
  simp only [uncurry_apply_pair] at run
  unbind run with y, h6
  obtain ⟨r, done_⟩ := y
  simp only [uncurry_apply_pair, ite_self] at run
  cases same run
  have start : Holds p [] ∧ (InOrder p = true → pools.val = [] ∧ cs = []) := by
    unfold pending.Pending.new at h4
    cases ordered with
    | false =>
      cases same h4
      exact ⟨rfl, nofun⟩
    | true =>
      cases same h4
      refine ⟨fun _ _ => ⟨by simp, by simp, fun _ => rfl, by simp, by simp, [], rfl, .nil⟩, fun _ => ?_⟩
      have none_ : none_ = decide (pools.length = 0) := (same h2).symm
      subst none_
      split at h3
      · next empty =>
        have zero := same h3
        exact ⟨List.eq_nil_of_length_eq_zero (by simpa using empty), List.eq_nil_of_length_eq_zero (by
          rw [← count, of_decide_eq_true zero]; rfl)⟩
      · cases same h3
  unfold patched at h5
  unbind h5 with objects, h7
  unbind h5 with it', h8
  cases same h8
  have objects_ : objects = input.patcher.inputs.objects := by
    simpa [bald_wasm_image_data.bald_wasm_object.numbering.FinalInputs.impl.objects, eq_comm] using h7
  subst objects_
  obtain ⟨own, one, given, sub, holds, kind, every, others⟩ := patched_loop_ok (by simpa using Iterator.Yields.ofSlice input.data 0) h5 start.1
  obtain ⟨two, three, q, given', given'', holds', kind', fin, _⟩ := common_loop all h6 holds
  refine ⟨own, one, two, three, pools, h1, given, given', given'', sub, every, others, fun order apart => ?_⟩
  exact finish_ok fin (by simpa using holds') (fun yes => by
    obtain ⟨a, b⟩ := start.2 (by rw [← kind, ← kind']; exact yes)
    exact order a b) apart

#print axioms join_ok

end WasmSegment
