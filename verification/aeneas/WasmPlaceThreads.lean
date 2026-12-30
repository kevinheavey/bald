import WasmPlacePool

/-! The thread-locals are one output segment. Its start is aligned for all of them, as other threads get a copy with that alignment. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_layout PartialLoop
open core.iter.traits.iterator
namespace WasmPlace
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `max` gives the greatest of some numbers. -/
theorem max_ok {I : Type} {it : Iterator I Std.U32} {i : I} {xs : List Std.U32} (run : it.Yields i xs) :
    Gives (Iterator.max.default it core.cmp.OrdU32 i) fun o => ∀ x ∈ xs, x.val ≤ (o.getD 0#u32).val := by
  unfold Iterator.max.default
  suffices h : ∀ f : core.ops.function.FnMut Unit (Option Std.U32 × Std.U32) (Option Std.U32),
      (∀ b x, f.call_mut () (b, x) = (do
        let a ← Iterator.max.default.step core.cmp.OrdU32 b x
        ok (a, ()))) → ∀ b, Gives (Iterator.fold.default it f i b ()) fun o => (b.getD 0#u32).val ≤ (o.getD 0#u32).val ∧ ∀ x ∈ xs, x.val ≤ (o.getD 0#u32).val from
    fun o run => (h _ (fun _ _ => rfl) none o run).2
  intro f call
  have next : ∀ b x, ∃ a : Option Std.U32, f.call_mut () (b, x) = ok (a, ()) ∧ (b.getD 0#u32).val ≤ (a.getD 0#u32).val ∧ x.val ≤ (a.getD 0#u32).val := by
    intro b x
    rw [call]
    cases b with
    | none => exact ⟨some x, by simp [Iterator.max.default.step], by simp, by simp⟩
    | some y =>
      refine ⟨some (if compare y.val x.val = .gt then y else x), by simp [Iterator.max.default.step, core.cmp.impls.OrdU32.cmp], ?_⟩
      split
      · next h => exact ⟨Nat.le_refl _, Nat.le_of_lt (Nat.compare_eq_gt.mp h)⟩
      · next h => exact ⟨Nat.le_of_not_gt (mt Nat.compare_eq_gt.mpr h), Nat.le_refl _⟩
  unfold Iterator.fold.default
  induction run with
  | nil stop =>
    intro b o h
    rw [loop.eq_def] at h
    simp [stop] at h
    subst h
    exact ⟨Nat.le_refl _, by simp⟩
  | @cons _ _ x xs step _ ih =>
    intro b o h
    obtain ⟨a, called, one, two⟩ := next b x
    rw [loop.eq_def] at h
    simp [step, called] at h
    obtain ⟨low, all⟩ := ih a o h
    exact ⟨Nat.le_trans one low, fun y mem => (List.mem_cons.mp mem).elim (fun e => e ▸ Nat.le_trans two low) (all y)⟩

omit [Calls σ] in
/-- The greatest alignment among some segments. -/
theorem most_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {segment : Slice Key} (known : Known objects segment.val) :
    Gives (Iterator.max.default (IteratorMap (IteratorSliceIter Key) place.segments.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeU32)
      core.cmp.OrdU32 ⟨⟨segment, 0⟩, objects⟩) fun o => ∀ k ∈ segment.val, align objects k ≤ (o.getD 0#u32).val := by
  classical
  have calls : ∀ k ∈ segment.val, ∃ p, place.segments.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeU32.call_mut objects k = ok (p, objects) ∧
      p.val = align objects k := by
    intro k mem
    obtain ⟨c, h, _⟩ := known k mem
    obtain ⟨oi, di⟩ := k
    obtain ⟨o, ho, hc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, same⟩ := alignment_ok c
    refine ⟨p, ?_, by simp only [align, h, Option.map_some, Option.getD_some, same]⟩
    unfold place.segments.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeU32.call_mut
    change (do
      let o ← objects.index_usize oi
      let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) o.data di
      let i ← bald_wasm_object.object.Chunk.alignment c1
      ok (i, objects)) = _
    exact (Straight.pass (got_slice ho) _).trans ((Straight.pass (got_vec hc) _).trans ((Straight.pass hp _).trans rfl))
  let f : Key → Std.U32 := fun k => if h : k ∈ segment.val then (calls k h).choose else default
  have trace := (Iterator.Yields.ofSlice segment 0).map place.segments.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeU32 objects f
    (fun k mem => by
      have mem : k ∈ segment.val := by simpa using mem
      simp only [f, mem, _root_.dite_true]
      exact (calls k mem).choose_spec.1)
  intro o run k mem
  have := max_ok trace o run (f k) (by simpa using ⟨k.1, k.2, mem, rfl⟩)
  simp only [f, mem, _root_.dite_true] at this
  rwa [(calls k mem).choose_spec.2] at this

/-- Whether an object marks a segment as thread-local. -/
def threaded (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (k : Key) : Bool := (chunk? objects k).any (·.tls)

omit [Calls σ] in
/-- What is known of a segment's flag, as `place` reads it. -/
theorem first_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {segment : Slice Key} {o} (first : core.slice.Slice.first segment = ok o) :
    Gives (core.option.Option.is_some_and place.segments.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6PairUsizeUsizeBool o objects)
      fun b => b = segment.val.head?.any (threaded objects) := by
  have is : o = segment.val.head? := by
    unfold core.slice.Slice.first at first
    have := ok_inj first
    rw [← this]
  subst is
  cases h : segment.val.head? with
  | none => exact Gives.ret (by simp)
  | some k =>
    obtain ⟨oi, di⟩ := k
    intro b run
    have run : (do
      let o ← Slice.index_usize objects oi
      let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_wasm_object.object.Chunk) o.data di
      ok c1.tls) = ok b := run
    obtain ⟨o, ho, run⟩ := bound run
    obtain ⟨c, hc, run⟩ := bound run
    have := got _ hc
    have there : objects.val[oi.val]? = some o := by
      unfold Slice.index_usize at ho
      split at ho
      · simp at ho
      next y hy => have := ok_inj ho; subst this; simpa using hy
    rw [← ok_inj run]
    simp [threaded, chunk?, there, this]

/-- An output segment from `s` to `e`: the start is aligned for all its segments, and those without merged strings are inside. -/
structure Spot (r : Rules Key) (segment : List Key) (xs : List Nat) (s e al : Nat) : Prop where
  aligned : s % 2^al = 0
  most : ∀ k ∈ segment, r.align k ≤ al
  inside : ∀ (i : Nat) k x, segment[i]? = some k → xs[i]? = some x → r.pool? k = none → s ≤ x ∧ x+r.size k ≤ e

theorem Placing.Ordered.mem {K : Type} : ∀ {rows : List (Row K)} {low high : Nat}, Placing.Ordered low rows high → ∀ x ∈ rows, low ≤ x.2.1 ∧ x.2.1+x.2.2 ≤ high
  | [], _, _, _, x, mem => by cases mem
  | y :: rest, low, high, h, x, mem => by
    have le : ∀ {rows : List (Row K)} {low high : Nat}, Placing.Ordered low rows high → low ≤ high := by
      intro rows
      induction rows with
      | nil => exact fun h => h
      | cons z rest ih => intro low high h; have := ih h.2; have := h.1; omega
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨h.1, le h.2⟩
    · have := Placing.Ordered.mem h.2 x mem
      have := h.1
      omega

theorem Placing.spot {r : Rules Key} {n e : Nat} {base base'} {ks : List Key} {xs rows} (h : Placing r n base ks xs e base' rows) {al : Nat}
    (aligned : n % 2^al = 0) (most : ∀ k ∈ ks, r.align k ≤ al) : Spot r ks xs n e al :=
  ⟨aligned, most, fun i k x hk hx free => by
    rcases h.at_ hk hx with ⟨_, _, mem⟩ | ⟨_, _, _, pooled, _⟩
    · exact h.ordered.mem _ mem
    · rw [free] at pooled; cases pooled⟩

/-- `tls` is where the last output segment of thread-locals is, or `before` if there is none from the first of `starts` on. -/
def Threads (r : Rules Key) (threaded : Key → Bool) (data : List Key) : List Nat → List Nat → Option (Nat × Nat × Nat) → Option (Nat × Nat × Nat) → Prop
  | a :: b :: more, xs, before, tls => ∃ s e al, Spot r ((data.drop a).take (b-a)) (xs.take (b-a)) s e al ∧
      Threads r threaded data (b :: more) (xs.drop (b-a)) (if ((data.drop a).take (b-a)).head?.any threaded then some (s, e, al) else before) tls
  | _, _, before, tls => tls = before

/-- A place for thread-locals, as numbers. -/
def bare (tls : Option (Std.U64 × Std.U64 × Std.U32)) : Option (Nat × Nat × Nat) := tls.map fun t => (t.1.val, t.2.1.val, t.2.2.val)

#print axioms most_ok
#print axioms first_ok
end WasmPlace
