import WasmPlaceThreads

/-! All output segments, one after another. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_layout PartialLoop
open core.iter.traits.iterator
namespace WasmPlace
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A run without merged strings is placed as `Placing` says. -/
theorem Run.placing {r : Rules Key} {base : Nat → Option Nat} {ks : List Key} {n xs e} (h : Run n (ks.map fun k => (2^r.align k, r.size k)) xs e)
    (free : ∀ k ∈ ks, r.pool? k = none) : ∃ rows, Placing r n base ks xs e base rows := by
  induction ks generalizing n xs with
  | nil => cases h; exact ⟨[], .nil⟩
  | cons k ks ih =>
    cases h with
    | cons least rest =>
      obtain ⟨rows, h⟩ := ih rest fun k mem => free k (List.mem_cons_of_mem _ mem)
      exact ⟨_, .own (free k List.mem_cons_self) least h⟩

theorem Puts.append {t t1 t2 : Table} {ks ks' xs xs'} (h : Puts t ks xs t1) (g : Puts t1 ks' xs' t2) : Puts t (ks ++ ks') (xs ++ xs') t2 := by
  induction h with
  | nil => exact g
  | cons put _ ih => exact .cons put (ih g)

/-- A new table has no addresses. -/
theorem filled_ok {T1 I : Type} {inst} {lengths : T1} :
    Gives (bald_ragged_table.RaggedTable.filled (T := Option Std.U64) (Clause1_IntoIter := I) (core.clone.CloneOption core.clone.CloneU64) inst lengths none)
      fun t => ∀ k a, look t k ≠ some (some a) := by
  unfold bald_ragged_table.RaggedTable.filled
  refine Gives.step fun _ _ => Gives.step fun sizes _ => Gives.ret fun k a h => ?_
  unfold look at h
  obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [List.getElem?_map] at hr
  obtain ⟨n, _, rfl⟩ := Option.map_eq_some_iff.mp hr
  have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
  cases this

/-- If `all` says yes, so did the test for each element. -/
theorem all_yes {T P : Type} {pred : core.ops.function.FnMut P T Bool} {v : Slice T} {p : P} (keeps : ∀ x b p', pred.call_mut p x = ok (b, p') → p' = p) :
    Gives (core.slice.iter.IteratorSliceIter.all pred ⟨v, 0⟩ p) fun r => r.1 = true → ∀ x ∈ v.val, pred.call_mut p x = ok (true, p) := by
  unfold core.slice.iter.IteratorSliceIter.all Iterator.all.default
  refine Gives.step fun ⟨bad, rest⟩ run => Gives.ret fun yes => ?_
  have none_ : bad = none := by simpa using yes
  subst none_
  unfold Iterator.find.default at run
  refine Gives.loops (post := fun r => r.1 = none → ∀ x ∈ v.val, pred.call_mut p x = ok (true, p))
    (inv := fun y : core.slice.iter.Iter T × P => y.1.slice = v ∧ y.2 = p ∧ ∀ x ∈ v.val.take y.1.i, pred.call_mut p x = ok (true, p)) ?_
    ⟨rfl, rfl, by simp⟩ _ run rfl
  rintro ⟨it, q⟩ ⟨same, rfl, before⟩
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨slice, ends, more⟩ := next_element _ next
  cases o with
  | none => exact Gives.ret fun _ x mem => before x (by rw [List.take_of_length_le (same ▸ (ends rfl).1)]; exact mem)
  | some x =>
    obtain ⟨here, moved⟩ := more _ rfl
    refine Gives.step fun ⟨b, q'⟩ call => ?_
    obtain ⟨⟨b', q''⟩, call, eq⟩ := bound call
    have eq := ok_inj eq
    cases eq
    have kept := keeps _ _ _ call
    subst kept
    cases b' with
    | false => exact Gives.ret (by nofun)
    | true =>
      refine Gives.ret ⟨slice.trans same, rfl, fun y mem => ?_⟩
      simp only at mem
      rw [moved, List.take_add_one, List.mem_append] at mem
      rcases mem with mem | mem
      · exact before y mem
      · rw [show v.val[it.i]? = some x from same ▸ here] at mem
        have : y = x := by simpa using mem
        exact this ▸ call

/-- If `all` says no, so did the test for some element. -/
theorem all_no {T P : Type} {pred : core.ops.function.FnMut P T Bool} {v : Slice T} {p : P} (keeps : ∀ x b p', pred.call_mut p x = ok (b, p') → p' = p) :
    Gives (core.slice.iter.IteratorSliceIter.all pred ⟨v, 0⟩ p) fun r => r.1 = false → ∃ x ∈ v.val, pred.call_mut p x = ok (false, p) := by
  unfold core.slice.iter.IteratorSliceIter.all Iterator.all.default
  refine Gives.step fun ⟨bad, rest⟩ run => Gives.ret fun no => ?_
  have some_ : bad ≠ none := by rintro rfl; simp at no
  unfold Iterator.find.default at run
  refine Gives.loops (post := fun r => r.1 ≠ none → ∃ x ∈ v.val, pred.call_mut p x = ok (false, p))
    (inv := fun y : core.slice.iter.Iter T × P => y.1.slice = v ∧ y.2 = p) ?_ ⟨rfl, rfl⟩ _ run some_
  rintro ⟨it, q⟩ ⟨same, rfl⟩
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨slice, ends, more⟩ := next_element _ next
  cases o with
  | none => exact Gives.ret fun h => absurd rfl h
  | some x =>
    obtain ⟨here, moved⟩ := more _ rfl
    refine Gives.step fun ⟨b, q'⟩ call => ?_
    obtain ⟨⟨b', q1⟩, call, eq⟩ := bound call
    have eq := ok_inj eq
    cases eq
    have kept := keeps _ _ _ call
    subst kept
    cases b' with
    | false => exact Gives.ret fun _ => ⟨x, same ▸ List.mem_of_getElem? here, call⟩
    | true => exact Gives.ret ⟨slice.trans same, rfl⟩

theorem pool_none {s : bald_wasm_strings.strings.Strings (σ := σ)} {k : Key} {o} (h : bald_wasm_strings.strings.Strings.pool s k = ok o) (none_ : o = none) :
    hit s k = none := by
  unfold bald_wasm_strings.strings.Strings.pool at h
  obtain ⟨i, hi, h⟩ := bound h
  cases i with
  | none => simp [hit, hi]
  | some i =>
    unfold core.option.Option.map at h
    obtain ⟨j, _, h⟩ := bound h
    have := ok_inj h
    subst none_
    cases this

theorem ordinary_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {s : bald_wasm_strings.strings.Strings (σ := σ)} {k : Key}
    (h : place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut (objects, s) k = ok (true, (objects, s))) :
    (rules objects s).pool? k = none := by
  obtain ⟨oi, di⟩ := k
  unfold place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut at h
  have h : (do
    let o ← Slice.index_usize objects oi
    let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) o.data_strings di
    if b then do
      let o1 ← bald_wasm_strings.strings.Strings.pool s (oi, di)
      ok (core.option.Option.is_none o1, (objects, s))
    else ok (true, (objects, s))) = ok (true, (objects, s)) := h
  obtain ⟨o, ho, h⟩ := bound h
  obtain ⟨b, hb, h⟩ := bound h
  have flag := got _ hb
  have there : objects.val[oi.val]? = some o := by
    unfold Slice.index_usize at ho
    split at ho
    · simp at ho
    next y hy => have := ok_inj ho; subst this; simpa using hy
  have flagged : ((objects.val[(oi, di).1.val]?).bind (·.data_strings.val[(oi, di).2.val]?)).getD false = b := by simp [there, flag]
  simp only [rules, flagged]
  cases b with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl] at h ⊢
    obtain ⟨o1, h1, h⟩ := bound h
    have := (Prod.mk.inj (ok_inj h)).1
    exact pool_none h1 (by simpa using this)

/-- Whether an object marks a segment as one of strings. -/
def stringy (objects : Slice (bald_wasm_object.object.Object (σ := σ))) (k : Key) : Bool := ((objects.val[k.1.val]?).bind (·.data_strings.val[k.2.val]?)).getD false

/-- Only a segment of strings isn't ordinary. -/
theorem merged_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {s : bald_wasm_strings.strings.Strings (σ := σ)} {k : Key}
    (h : place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut (objects, s) k = ok (false, (objects, s))) :
    stringy objects k = true := by
  obtain ⟨oi, di⟩ := k
  unfold place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut at h
  have h : (do
    let o ← Slice.index_usize objects oi
    let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) o.data_strings di
    if b then do
      let o1 ← bald_wasm_strings.strings.Strings.pool s (oi, di)
      ok (core.option.Option.is_none o1, (objects, s))
    else ok (true, (objects, s))) = ok (false, (objects, s)) := h
  obtain ⟨o, ho, h⟩ := bound h
  obtain ⟨b, hb, h⟩ := bound h
  have flag := got _ hb
  have there : objects.val[oi.val]? = some o := by
    unfold Slice.index_usize at ho
    split at ho
    · simp at ho
    next y hy => have := ok_inj ho; subst this; simpa using hy
  cases b with
  | false => simp at h
  | true => simp [stringy, there, flag]

theorem ordinary_keeps {c : place.segments.closure_2 (σ := σ)} {k : Key} {b c'}
    (h : place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut c k = ok (b, c')) : c' = c := by
  obtain ⟨os, s⟩ := c
  obtain ⟨oi, di⟩ := k
  unfold place.segments.closure_2.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool.call_mut at h
  have h : (do
    let o ← Slice.index_usize os oi
    let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) o.data_strings di
    if b then do
      let o1 ← bald_wasm_strings.strings.Strings.pool s (oi, di)
      ok (core.option.Option.is_none o1, (os, s))
    else ok (true, (os, s))) = ok (b, c') := h
  obtain ⟨o, _, h⟩ := bound h
  obtain ⟨b, _, h⟩ := bound h
  split at h
  · obtain ⟨_, _, h⟩ := bound h
    exact (Prod.mk.inj (ok_inj h)).2.symm
  · exact (Prod.mk.inj (ok_inj h)).2.symm

/-- What is known of the ends of the output segments in the list of all data. -/
def Cuts (starts : List Nat) (n : Nat) : Prop := starts.head? = some 0 ∧ starts.getLast? = some n

/-- The addresses `xs` of the segments from the first of `starts` on, for each output segment without strings: one after another, with no gaps
but for alignment. -/
def Runs (r : Rules Key) (strings : Key → Bool) (data : List Key) : List Nat → List Nat → Prop
  | a :: b :: more, xs => ((∀ k ∈ (data.drop a).take (b-a), strings k = false) →
      ∃ n e, Run n (((data.drop a).take (b-a)).map fun k => (2^r.align k, r.size k)) (xs.take (b-a)) e) ∧ Runs r strings data (b :: more) (xs.drop (b-a))
  | _, _ => True

/-- **Data placement.** On a fresh link, the live segments are placed as `Placing` says, from the given address on, and the table has the
address of each. No other segment has one. `tls` is where the thread-locals are. -/
theorem segments_ok {objects : Slice (bald_wasm_object.object.Object (σ := σ))} {data : Slice Key} {starts : Slice Std.Usize}
    {s : bald_wasm_strings.strings.Strings (σ := σ)} (known : Known objects data.val) (cuts : Cuts (starts.val.map (·.val)) data.val.length)
    (sound : Sound s) (from_ : Std.U64) :
    Gives (place.segments objects data starts s none from_) fun r => ∀ p, r.1 = .Ok p → Alike s r.2 ∧ Sound r.2 ∧
      ∃ xs rows t0, Placing (rules objects s) from_.val (based s) data.val xs p.«end».val (based r.2) rows ∧
        Puts t0 data.val xs p.addresses ∧ (∀ k a, look t0 k ≠ some (some a)) ∧ Runs (rules objects s) (stringy objects) data.val (starts.val.map (·.val)) xs ∧
        Threads (rules objects s) (threaded objects) data.val (starts.val.map (·.val)) xs none (bare p.tls) := by
  unfold place.segments
  refine Gives.step fun i _ => Gives.step fun m _ => Gives.step fun t0 made => Gives.step fun it hit_ => ?_
  have empty := filled_ok _ made
  have begins : it.rest = starts ∧ it.width = 2#usize := by
    unfold core.slice.Slice.windows at hit_
    split at hit_
    · have := ok_inj hit_
      subst this
      exact ⟨rfl, rfl⟩
    · simp at hit_
  unfold place.segments_loop
  refine Gives.loops
    (post := fun r : core.result.Result place.Placed anyhow.Error × bald_wasm_strings.strings.Strings (σ := σ) =>
      ∀ p, r.1 = .Ok p → Alike s r.2 ∧ Sound r.2 ∧
      ∃ xs rows t0, Placing (rules objects s) from_.val (based s) data.val xs p.«end».val (based r.2) rows ∧
        Puts t0 data.val xs p.addresses ∧ (∀ k a, look t0 k ≠ some (some a)) ∧ Runs (rules objects s) (stringy objects) data.val (starts.val.map (·.val)) xs ∧
        Threads (rules objects s) (threaded objects) data.val (starts.val.map (·.val)) xs none (bare p.tls))
    (inv := fun x : core.slice.iter.Windows Std.Usize × bald_wasm_strings.strings.Strings (σ := σ) × Table × Std.U64 × Option (Std.U64 × Std.U64 × Std.U32) =>
      x.1.width = 2#usize ∧ Alike s x.2.1 ∧ Sound x.2.1 ∧ (x.1.rest.val.map (·.val)).getLast? = some data.val.length ∧
      ∃ a, (x.1.rest.val.map (·.val)).head? = some a ∧ ∀ xs e base rows t',
        Placing (rules objects s) x.2.2.2.1.val (based x.2.1) (data.val.drop a) xs e base rows → Puts x.2.2.1 (data.val.drop a) xs t' →
          Runs (rules objects s) (stringy objects) data.val (x.1.rest.val.map (·.val)) xs → ∀ tls, Threads (rules objects s) (threaded objects) data.val (x.1.rest.val.map (·.val)) xs (bare x.2.2.2.2) tls →
          ∃ xs' rows', Placing (rules objects s) from_.val (based s) data.val xs' e base rows' ∧ Puts t0 data.val xs' t' ∧
            Runs (rules objects s) (stringy objects) data.val (starts.val.map (·.val)) xs' ∧ Threads (rules objects s) (threaded objects) data.val (starts.val.map (·.val)) xs' none tls) ?step ?start
  case start =>
    exact ⟨begins.2, .rfl', sound, by rw [begins.1]; exact cuts.2, 0, by rw [begins.1]; exact cuts.1,
      fun xs e base rows t' h g w tls v => ⟨xs, rows, by simpa using h, by simpa using g, by simpa only [begins.1] using w, by simpa only [begins.1, bare, Option.map_none] using v⟩⟩
  rintro ⟨⟨rest, width, positive⟩, s1, t1, n, tls⟩ ⟨wide, alike, sound1, last, a, first, later⟩
  simp only at wide alike sound1 last first later
  subst wide
  unfold place.segments_loop.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  unfold core.slice.iter.IteratorWindows.next at next
  dsimp only at next
  split at next
  next long =>
    have long : 2 ≤ rest.val.length := long
    obtain ⟨a', b, more, full⟩ : ∃ a' b more, rest.val = a' :: b :: more := by
      rcases h : rest.val with _ | ⟨x, _ | ⟨y, z⟩⟩
      · rw [h] at long; simp at long
      · rw [h] at long; simp at long
      · exact ⟨x, y, z, rfl⟩
    have := ok_inj next
    cases this
    have : a'.val = a := by rw [full] at first; simpa using first
    subst this
    refine Gives.step fun i h1 => Gives.step fun i1 h2 => Gives.step fun segment h3 => Gives.step fun it2 h4 => Gives.step fun m h5 =>
      Gives.step fun o1 h6 => Gives.step fun al h7 => Gives.step fun r h8 => ?_
    have : i = a' := by
      have := ok_inj (h1.symm.trans (got_slice (x := a') (by simp [full])))
      exact this
    subst this
    have : i1 = b := by
      have := ok_inj (h2.symm.trans (got_slice (x := b) (by simp [full])))
      exact this
    subst this
    obtain ⟨le, fits, part⟩ : i.val ≤ i1.val ∧ i1.val ≤ data.val.length ∧ segment.val = (data.val.drop i.val).take (i1.val-i.val) := by
      change core.slice.index.SliceIndexRangeUsizeSlice.index ⟨i, i1⟩ data = _ at h3
      unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h3
      split at h3
      next h =>
        have := ok_inj h3
        subst this
        exact ⟨h.1, h.2, by simp [List.slice]⟩
      · simp at h3
    have parts : data.val.drop i.val = segment.val ++ data.val.drop i1.val := by
      have := (List.take_append_drop (i1.val-i.val) (data.val.drop i.val)).symm
      rwa [List.drop_drop, ← part, Nat.add_sub_cancel' le] at this
    have known1 : Known objects segment.val := fun k mem => known k (List.mem_of_mem_drop (List.mem_of_mem_take (part ▸ mem)))
    have : it2 = ⟨segment, 0⟩ := (ok_inj h4).symm
    subst this
    have up := align_ok _ _ _ h8
    cases r with
    | Err e =>
      refine Gives.step fun cf hcf => ?_
      have hcf : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) = cf := ok_inj hcf
      subst hcf
      refine Gives.step fun r back => Gives.ret fun p h => ?_
      obtain ⟨_, bad⟩ := failed (r := .Ok p) back (congrArg some h)
      cases bad
    | Ok val =>
      refine Gives.step fun cf hcf => ?_
      have hcf : core.ops.control_flow.ControlFlow.Continue val = cf := ok_inj hcf
      subst hcf
      have gap := (up val rfl).2.1
      have most : ∀ k ∈ segment.val, (rules objects s).align k ≤ al.val := by
        have found := most_ok known1 o1 (by
          have : m = ⟨⟨segment, 0⟩, objects⟩ := (ok_inj h5).symm
          rw [← this]; exact h6)
        have : al = o1.getD 0#u32 := by
          have := ok_inj h7
          rw [← this]; cases o1 <;> rfl
        rw [this]
        exact found
      -- What the loop knows after this segment, however it was placed.
      have joined : ∀ (s2 : bald_wasm_strings.strings.Strings (σ := σ)) (t2 : Table) (e1 : Std.U64) (tls2 : Option (Std.U64 × Std.U64 × Std.U32)),
          bare tls2 = (if segment.val.head?.any (threaded objects) then some (val.val, e1.val, al.val) else bare tls) → Alike s1 s2 → Sound s2 →
          (∃ xs rows, Placing (rules objects s) val.val (based s1) segment.val xs e1.val (based s2) rows ∧ Puts t1 segment.val xs t2 ∧
            ((∀ k ∈ segment.val, stringy objects k = false) →
              ∃ n e, Run n (segment.val.map fun k => (2^(rules objects s).align k, (rules objects s).size k)) xs e)) →
          Alike s s2 ∧ Sound s2 ∧ ((rest.val.drop 1).map (·.val)).getLast? = some data.val.length ∧
          ∃ a, ((rest.val.drop 1).map (·.val)).head? = some a ∧ ∀ xs e base rows t',
            Placing (rules objects s) e1.val (based s2) (data.val.drop a) xs e base rows → Puts t2 (data.val.drop a) xs t' →
              Runs (rules objects s) (stringy objects) data.val ((rest.val.drop 1).map (·.val)) xs →
              ∀ tls, Threads (rules objects s) (threaded objects) data.val ((rest.val.drop 1).map (·.val)) xs (bare tls2) tls →
              ∃ xs' rows', Placing (rules objects s) from_.val (based s) data.val xs' e base rows' ∧ Puts t0 data.val xs' t' ∧
                Runs (rules objects s) (stringy objects) data.val (starts.val.map (·.val)) xs' ∧
                Threads (rules objects s) (threaded objects) data.val (starts.val.map (·.val)) xs' none tls := by
        rintro s2 t2 e1 tls2 now like2 sound2 ⟨xs1, rows1, one, two, three⟩
        refine ⟨alike.trans like2, sound2, by rw [full] at last ⊢; simpa using last, i1.val, by simp [full], fun xs e base rows t' h g w tls3 v => ?_⟩
        have many : i1.val-i.val = xs1.length := by
          rw [← one.length, part, List.length_take, List.length_drop]; omega
        refine later (xs1 ++ xs) e base (rows1 ++ rows) t' (by rw [parts]; exact .gap gap (one.append h)) (by rw [parts]; exact two.append g) ?_ tls3 ?_
        · rw [full] at w ⊢
          simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at w ⊢
          refine ⟨fun free => ?_, ?_⟩
          · rw [← part, many, List.take_left]
            exact three (part ▸ free)
          · rw [many, List.drop_left]; exact w
        · rw [full] at v ⊢
          simp only [List.map_cons, List.drop_succ_cons, List.drop_zero] at v ⊢
          refine ⟨val.val, e1.val, al.val, ?_, ?_⟩
          · rw [← part, many, List.take_left]
            exact one.spot (up val rfl).2.2.1 most
          · rw [← part, many, List.drop_left, ← now]; exact v
      refine Gives.step fun ⟨ordinary, _⟩ h9 => ?_
      cases ordinary with
      | true =>
        have free := all_yes (fun k b p' h => ordinary_keeps h) _ h9 rfl
        change Gives (if (true : Bool) = true then _ else _) _
        rw [ite_eq_left rfl]
        refine Gives.step fun ⟨r1, t2⟩ h10 => ?_
        have ran := run_ok known1 _ _ _ h10
        cases r1 with
        | Err e =>
          refine Gives.step fun cf hcf => ?_
          have hcf : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) = cf := ok_inj hcf
          subst hcf
          refine Gives.step fun r back => Gives.ret fun p h => ?_
          obtain ⟨_, bad⟩ := failed (r := .Ok p) back (congrArg some h)
          cases bad
        | Ok e1 =>
          refine Gives.step fun cf hcf => ?_
          have hcf : core.ops.control_flow.ControlFlow.Continue e1 = cf := ok_inj hcf
          subst hcf
          obtain ⟨xs1, one, two⟩ := ran e1 rfl
          have tight := one
          obtain ⟨rows1, one⟩ := Run.placing (r := rules objects s) (base := based s1) one fun k mem => by
            rw [← alike.rules]; exact ordinary_ok (free k mem)
          have done_ := fun tls2 now => joined s1 t2 e1 tls2 now .rfl' sound1 ⟨xs1, rows1, one, two, fun _ => ⟨_, _, tight⟩⟩
          refine Gives.step fun o2 first => Gives.step fun b which => ?_
          have which := first_ok first b which
          cases b with
          | true => exact Gives.ret ⟨rfl, by simpa only [Slice.from_val] using done_ (some (val, e1, al)) (by rw [← which]; rfl)⟩
          | false => exact Gives.ret ⟨rfl, by simpa only [Slice.from_val] using done_ tls (by rw [← which]; rfl)⟩
      | false =>
        obtain ⟨_, mem, bad⟩ := all_no (fun k b p' h => ordinary_keeps h) _ h9 rfl
        change Gives (if (false : Bool) = true then _ else _) _
        rw [ite_eq_right Bool.false_ne_true]
        refine Gives.step fun ⟨r1, s2, t2⟩ h10 => ?_
        have ran := pooled_ok known1 sound1 _ _ _ h10
        cases r1 with
        | Err e =>
          refine Gives.step fun cf hcf => ?_
          have hcf : core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) = cf := ok_inj hcf
          subst hcf
          refine Gives.step fun r back => Gives.ret fun p h => ?_
          obtain ⟨_, bad⟩ := failed (r := .Ok p) back (congrArg some h)
          cases bad
        | Ok e1 =>
          refine Gives.step fun cf hcf => ?_
          have hcf : core.ops.control_flow.ControlFlow.Continue e1 = cf := ok_inj hcf
          subst hcf
          obtain ⟨like2, sound2, xs1, rows1, one, two⟩ := ran e1 rfl
          have done_ := fun tls2 now => joined s2 t2 e1 tls2 now like2 sound2 ⟨xs1, rows1, alike.rules ▸ one, two, fun free => absurd (free _ mem) (by simp [merged_ok bad])⟩
          refine Gives.step fun o2 first => Gives.step fun b which => ?_
          have which := first_ok first b which
          cases b with
          | true => exact Gives.ret ⟨rfl, by simpa only [Slice.from_val] using done_ (some (val, e1, al)) (by rw [← which]; rfl)⟩
          | false => exact Gives.ret ⟨rfl, by simpa only [Slice.from_val] using done_ tls (by rw [← which]; rfl)⟩
  next short =>
    have := ok_inj next
    cases this
    refine Gives.ret fun p h => ?_
    cases h
    have short : ¬ 2 ≤ rest.val.length := short
    have over : data.val.drop a = [] := by
      rcases h : rest.val with _ | ⟨x, _ | ⟨y, z⟩⟩
      · rw [h] at first; simp at first
      · rw [h] at first last
        simp at first last
        exact List.drop_eq_nil_of_le (by omega)
      · rw [h] at short; simp at short
    obtain ⟨xs, rows, one, two, runs, threads⟩ := later [] _ _ _ _ (by rw [over]; exact .nil) (by rw [over]; exact .nil) (by
      rcases h : rest.val with _ | ⟨x, _ | ⟨y, z⟩⟩
      · trivial
      · trivial
      · rw [h] at short; simp at short) (bare tls) (by
      rcases h : rest.val with _ | ⟨x, _ | ⟨y, z⟩⟩
      · rfl
      · rfl
      · rw [h] at short; simp at short)
    exact ⟨alike, sound1, xs, rows, t0, one, two, empty, runs, threads⟩

#print axioms segments_ok
end WasmPlace
