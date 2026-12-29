import WasmBodyFill
import ParLaws

/-! Several workers write what one would: each gets the next functions and the bytes for them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code LinkBytes bald_par
variable {B : Type} (inst : bodies.Bodies B) (b : B)
namespace WasmBody
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ### Closures that write to their items -/

theorem each_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], _, h => by cases same h; exact .nil
  | x :: xs, _, h => by
    unfold each at h
    unbind h with y, hy
    unbind h with ys, hys
    cases same h
    exact .cons hy (each_all hys)

theorem vec_val {α : Type} {xs : List α} {v} (h : vec xs = ok v) : v.val = xs := by
  unfold vec at h
  split at h
  · cases same h; exact alloc.vec.Vec.from_val _ _
  · simp at h

theorem runs_map {α β : Type} (g : α → β) : ∀ (r : Runs α) (n : Nat) {r' : Runs β},
    r.mapRuns (fun _ xs => ok (xs.map g)) n = ok r' → r'.items = r.items.map g
  | .one xs, _, _, h => by simp only [Runs.mapRuns, bind_ok] at h; cases same h; rfl
  | .two l r, n, _, h => by
    simp only [Runs.mapRuns] at h
    unbind h with a, ha
    unbind h with b, hb
    cases same h
    simp only [Runs.items, List.map_append, runs_map g l _ ha, runs_map g r _ hb]

/-- If `collect` returns, so did each call. The items come back as the calls left them. -/
theorem lent_ok {F R α : Type} {fn : Writes F α (R × α)} {par : Par} {v : alloc.vec.Vec α} {f : F} {out : alloc.vec.Vec R} {i}
    (h : rayon.iter.ParallelIterator.collect.lent ⟨rayon.vec.IntoIter.Insts.RayonIterParallelIterator α, fn⟩
      (alloc.vec.Vec.Insts.RayonIterFromParallelIterator R) ⟨⟨par, v⟩, f⟩ = ok (out, i)) :
    ∃ ys, List.Forall₂ (fun x y => fn.call f x = ok y) v.val ys ∧ out.val = ys.map (·.1) ∧ i.base.vec.val = ys.map (·.2) := by
  obtain ⟨items, drive, all⟩ := ParLaws.gives_vec par v
  unfold rayon.iter.ParallelIterator.collect.lent at h
  rw [show rayon.iter.ParallelIterator.drive _ _ = _ from drive] at h
  simp only [bind_ok] at h
  unbind h with d, hd
  unbind h with o, ho
  unbind h with a, ha
  unbind h with c, hc
  cases same h
  unfold Items.mapRuns at hd ho
  unbind hd with r1, h1
  cases same hd
  unbind ho with r2, h2
  cases same ho
  have one := ParLaws.mapRuns_each _ _ _ h1
  rw [show items.runs.items = v.val from all] at one
  refine ⟨r1.items, each_all one, ?_, ?_⟩
  · rw [vec_val ha]; exact runs_map _ _ _ h2
  · change (if h : _ then _ else _) = _ at hc
    split at hc
    · cases same hc; exact alloc.vec.Vec.from_val _ _
    · simp at hc

/-! ### Where each part starts -/

/-- Parts of `w` functions, from `at_` to `e`. Each has a start and a size. -/
def Starts (w : Nat) : Nat → List Key → List (Std.Usize × Std.Usize) → Nat → Prop
  | at_, ks, [], e => ks = [] ∧ at_ = e
  | at_, ks, p :: ps, e => ks ≠ [] ∧ p.1.val = at_ ∧ Starts w (at_+p.2.val) (ks.drop w) ps e

theorem chunk_ok {α : Type} {it it' : core.slice.iter.Chunks α} {o : Option (Slice α)} (h : core.slice.iter.IteratorChunks.next it = ok (o, it')) :
    (o = none ∧ it.rest.val = []) ∨ ∃ x, o = some x ∧ it.rest.val ≠ [] ∧ x.val = it.rest.val.take it.width.val ∧
      it'.rest.val = it.rest.val.drop it.width.val ∧ it'.width = it.width := by
  unfold core.slice.iter.IteratorChunks.next at h
  split at h
  · next e => cases same h; exact .inl ⟨rfl, by simpa using e⟩
  · next e =>
    cases same h
    exact .inr ⟨_, rfl, by simpa using e, Slice.from_val _ _, Slice.from_val _ _, rfl⟩

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases same h; rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at h

private theorem starts_round {size at_ : Std.Usize} {it : core.slice.iter.Chunks Key} {acc : alloc.vec.Vec (Std.Usize × Std.Usize)} {x}
    (h : bodies.starts_loop.body inst b size it acc at_ = ok x) :
    (x = .done (.Ok acc) ∧ it.rest.val = [] ∧ at_ = size) ∨ (∃ e, x = .done (.Err e)) ∨
      ∃ it' acc' next n, x = .cont (it', acc', next) ∧ it.rest.val ≠ [] ∧ it'.rest.val = it.rest.val.drop it.width.val ∧
        it'.width = it.width ∧ acc'.val = acc.val ++ [(at_, n)] ∧ next.val = at_.val+n.val := by
  unfold bodies.starts_loop.body at h
  unbind h with ⟨o, it'⟩, hn
  rcases chunk_ok hn with ⟨rfl, none_⟩ | ⟨part, rfl, some_, _, rest, width⟩
  · dsimp only at h
    unbind h with c, hc
    cases not_ok hc
    split at h
    · unbind h with a, ha
      simp [anyhow.__private.format_err] at h
      exact .inr (.inl ⟨_, h.symm⟩)
    · next e => exact .inl ⟨(same h).symm, none_, UScalar.eq_of_val_eq (by simpa using e)⟩
  · dsimp only at h
    unbind h with i, hi
    unbind h with p, hp
    unbind h with r, hr
    cases r with
    | Err e =>
      simp [residual] at h
      exact .inr (.inl ⟨_, h.symm⟩)
    | Ok r =>
    simp only [branch_ok, bind_ok] at h
    unbind h with o, ho
    unbind h with r1, h1
    rcases context_ok _ h1 with ⟨n, hn, rfl⟩ | rfl
    rotate_left
    · simp [residual] at h
      exact .inr (.inl ⟨_, h.symm⟩)
    subst hn
    have count := Std.Usize.checked_sub_bv_spec r.end at_
    rw [← lifted ho] at count
    simp only [branch_ok, bind_ok] at h
    unbind h with v, hv
    exact .inr (.inr ⟨it', v, r.end, n, (same h).symm, some_, rest, width, pushed hv, by have := count.1; have := count.2.1; omega⟩)

private theorem starts_loop {size : Std.Usize} (n : Nat) :
    ∀ {it : core.slice.iter.Chunks Key} {acc out : alloc.vec.Vec (Std.Usize × Std.Usize)} {at_ : Std.Usize}, it.rest.val.length < n →
      bodies.starts_loop inst it b size acc at_ = ok (.Ok out) →
      ∃ ps, out.val = acc.val ++ ps ∧ Starts it.width.val at_.val it.rest.val ps size.val := by
  unfold bodies.starts_loop
  induction n with
  | zero => intro _ _ _ _ no; omega
  | succ n ih =>
    intro it acc out at_ few run
    rw [unroll] at run
    unbind run with x, hx
    rcases starts_round inst b hx with ⟨rfl, none_, rfl⟩ | ⟨e, rfl⟩ | ⟨it', acc', next, size_, rfl, some_, rest, width, acc_, next_⟩
    · cases same run
      exact ⟨[], by simp, none_, rfl⟩
    · simp at run
    · have pos := it.positive
      have := List.length_pos_iff.mpr some_
      obtain ⟨ps, out_, starts⟩ := ih (by rw [rest, List.length_drop]; omega) run
      refine ⟨(at_, size_) :: ps, by rw [out_, acc_, List.append_assoc]; rfl, some_, rfl, ?_⟩
      rwa [width, rest, next_] at starts

theorem starts_ok {ks : Slice Key} {count start size : Std.Usize} {out : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (run : bodies.starts inst b ks count start size = ok (.Ok out)) : 0 < count.val ∧ Starts count.val start.val ks.val out.val size.val := by
  unfold bodies.starts at run
  unbind run with i, hi
  unbind run with it, hit
  unfold core.slice.Slice.chunks at hit
  split at hit
  rotate_left
  · simp at hit
  next pos =>
  cases same hit
  obtain ⟨ps, out_, starts⟩ := starts_loop inst b _ (Nat.lt_succ_self _) run
  rw [show out.val = ps by simpa [alloc.vec.Vec.with_capacity] using out_]
  exact ⟨pos, starts⟩

/-! ### Lending the bytes -/

/-- The spans for these parts. -/
def Spans (w : Nat) : List Key → List (Std.Usize × Std.Usize) → List bodies.Span → Prop
  | _, [], [] => True
  | ks, p :: ps, x :: xs => x.functions.val = ks.take w ∧ x.start = p.1 ∧ x.bytes.val.length = p.2.val ∧ Spans w (ks.drop w) ps xs
  | _, _, _ => False

/-- What the spans hold, in order. -/
def held (xs : List bodies.Span) : List Std.U8 := xs.flatMap (·.bytes.val)

/-- Spans of the same sizes. -/
abbrev Alike (xs ys : List bodies.Span) : Prop := List.Forall₂ (fun x y => y.bytes.val.length = x.bytes.val.length) xs ys

theorem Alike.held_length {xs ys} (h : Alike xs ys) : (held ys).length = (held xs).length := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [held, List.flatMap_cons, List.length_append] at ih ⊢; omega

theorem Alike.last {xs vs : List bodies.Span} {y} (h : Alike (xs ++ [y]) vs) :
    ∃ us z, vs = us ++ [z] ∧ Alike xs us ∧ z.bytes.val.length = y.bytes.val.length := by
  induction xs generalizing vs with
  | nil =>
    cases h with | cons a more =>
    cases more
    exact ⟨[], _, rfl, .nil, a⟩
  | cons x xs ih =>
    cases h with | cons a more =>
    obtain ⟨us, z, rfl, front, same_⟩ := ih more
    exact ⟨_ :: us, z, rfl, .cons a front, same_⟩

abbrev Parts := core.iter.adapters.zip.Zip (core.slice.iter.Chunks Key) (core.slice.iter.Iter (Std.Usize × Std.Usize))
abbrev Back := Slice Std.U8 → alloc.vec.Vec bodies.Span → Slice Std.U8 × alloc.vec.Vec bodies.Span

private theorem lend_round {z : Parts} {back : Back} {rest : Slice Std.U8} {spans : alloc.vec.Vec bodies.Span} {x}
    (h : bodies.share_loop0.body z back rest spans = ok x) :
    (x = .done (rest, spans, back) ∧ (z.fst.rest.val = [] ∨ left z.snd = [])) ∨
      ∃ z' back' tail spans' p y, x = .cont (z', back', tail, spans') ∧ z'.fst.rest.val = z.fst.rest.val.drop z.fst.width.val ∧
        z'.fst.width = z.fst.width ∧ left z.snd = p :: left z'.snd ∧ y.functions.val = z.fst.rest.val.take z.fst.width.val ∧ y.start = p.1 ∧
        y.bytes.val.length = p.2.val ∧ rest.val.length = p.2.val+tail.val.length ∧ spans'.val = spans.val ++ [y] ∧
        ∀ (t : Slice Std.U8) (v : alloc.vec.Vec bodies.Span) (vs : List bodies.Span) (y' : bodies.Span), v.val = vs ++ [y'] →
          y'.bytes.val.length = p.2.val → t.val.length = tail.val.length →
          ∃ t' v', back' t v = back t' v' ∧ v'.val = vs ∧ t'.val = y'.bytes.val ++ t.val := by
  unfold bodies.share_loop0.body at h
  unbind h with ⟨o, z'⟩, hn
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hn
  unbind hn with ⟨o1, c⟩, h1
  have h1 : core.slice.iter.IteratorChunks.next z.fst = ok (o1, c) := h1
  rcases chunk_ok h1 with ⟨rfl, none_⟩ | ⟨part, rfl, some_, part_, rest_, width⟩
  · cases same hn
    exact .inl ⟨(same h).symm, .inl none_⟩
  · simp only [uncurry_apply_pair] at hn
    unbind hn with ⟨o2, d⟩, h2
    have h2 : core.slice.iter.IteratorSliceIter.next z.snd = ok (o2, d) := h2
    rcases next_ok h2 with ⟨rfl, none_⟩ | ⟨p, rfl, left_⟩
    · cases same hn
      exact .inl ⟨(same h).symm, .inr none_⟩
    · cases same hn
      obtain ⟨at_, size⟩ := p
      simp only [uncurry_apply_pair] at h
      unbind h with ⟨s, empty, keep⟩, ht
      unfold core.mem.take_borrowed at ht
      unbind ht with e, he
      cases same ht
      simp only [uncurry_apply_pair] at h
      unbind h with ⟨⟨piece, tail⟩, join⟩, hs
      obtain ⟨le, piece_, tail_, join_⟩ := cut hs
      simp only [uncurry_apply_pair] at h
      unbind h with ⟨spans', pop⟩, hp
      unfold alloc.vec.Vec.push_borrowed at hp
      unbind hp with w, hw
      cases same hp
      cases same h
      have piece_len : piece.val.length = size.val := by rw [piece_, List.length_take]; omega
      have tail_len : tail.val.length = rest.val.length-size.val := by rw [tail_, List.length_drop]
      refine .inr ⟨_, _, _, _, (at_, size), ⟨part, at_, piece⟩, rfl, rest_, width, left_, part_, rfl, piece_len, by show _ = size.val+_; omega, pushed hw, ?_⟩
      intro t v vs y' hv hy ht
      refine ⟨join (y'.bytes, t), v.shorter v.val.dropLast (by simp), ?_, ?_, join_ _ _ hy (by omega)⟩
      · simp only [hv, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
      · simp [alloc.vec.Vec.shorter, hv]

/-- What the lent bytes become once each worker is done. -/
def Good (back : Back) (spans : List bodies.Span) (n : Nat) : Prop :=
  ∀ (t : Slice Std.U8) (v : alloc.vec.Vec bodies.Span), Alike spans v.val → t.val.length = n → (back t v).1.val = held v.val ++ t.val

private theorem lend_loop {w : Nat} (ps : List (Std.Usize × Std.Usize)) :
    ∀ {z : Parts} {back back' : Back} {rest rest' : Slice Std.U8} {spans spans' : alloc.vec.Vec bodies.Span} {at_ e : Nat} {ks : List Key},
      left z.snd = ps → z.fst.rest.val = ks → z.fst.width.val = w → Starts w at_ ks ps e → at_+rest.val.length = e →
      Good back spans.val rest.val.length → bodies.share_loop0 z back rest spans = ok (rest', spans', back') →
      ∃ new, spans'.val = spans.val ++ new ∧ Spans w ks ps new ∧ rest'.val = [] ∧ Good back' spans'.val 0 := by
  unfold bodies.share_loop0
  induction ps with
  | nil =>
    intro z back back' rest rest' spans spans' at_ e ks l k _ starts total good run
    rw [unroll] at run
    unbind run with x, hx
    rcases lend_round hx with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad, _⟩
    · cases same run
      have : rest.val.length = 0 := by have := starts.2; omega
      exact ⟨[], by simp, trivial, List.length_eq_zero_iff.mp this, this ▸ good⟩
    · rw [l] at bad; cases bad
  | cons p ps ih =>
    intro z back back' rest rest' spans spans' at_ e ks l k wide starts total good run
    rw [unroll] at run
    unbind run with x, hx
    rcases lend_round hx with ⟨rfl, bad | bad⟩ | ⟨z', back1, tail, spans1, p', y, rfl, rest_, width, left_, fs, st, len, few, spans_, back_⟩
    · exact absurd (k ▸ bad) starts.1
    · rw [l] at bad; cases bad
    · rw [l] at left_
      obtain ⟨rfl, more⟩ := List.cons.inj left_
      obtain ⟨new, spans2, theirs, gone, good'⟩ := ih (ks := ks.drop w) more.symm (by rw [rest_, wide, k]) (by rw [width, wide]) starts.2.2 (by omega) (by
        intro t v alike ht
        rw [spans_] at alike
        obtain ⟨vs, y', hv, front, same_⟩ := alike.last
        obtain ⟨t', v', run', v_, t_⟩ := back_ t v vs y' hv (by rw [same_, len]) ht
        rw [run', good t' v' (by rw [v_]; exact front) (by rw [t_, List.length_append, same_, len, ht, few]), v_, t_, hv]
        simp [held]) run
      exact ⟨y :: new, by rw [spans2, spans_, List.append_assoc]; rfl, ⟨by rw [fs, wide, k], st, len, theirs⟩, gone, good'⟩

/-! ### All workers -/

private theorem all_ok (rs : List (core.result.Result Unit anyhow.Error)) :
    ∀ {it : alloc.vec.into_iter.IntoIter (core.result.Result Unit anyhow.Error)} {o}, alloc.vec.Vec.val it = rs →
      bodies.share_loop1 it = ok o → (o = none ∧ ∀ r ∈ rs, r = .Ok ()) ∨ ∃ e, o = some (.Err e) := by
  unfold bodies.share_loop1
  induction rs with
  | nil =>
    intro it o items run
    rw [unroll] at run
    unbind run with x, hx
    unfold bodies.share_loop1.body at hx
    unbind hx with ⟨o, it'⟩, hn
    unfold alloc.vec.into_iter.IteratorIntoIter.next at hn
    split at hn
    · cases same hn
      cases same hx
      exact .inl ⟨(same run).symm, nofun⟩
    next q qs e =>
    rw [items] at e; cases e
  | cons r rs ih =>
    intro it o items run
    rw [unroll] at run
    unbind run with x, hx
    unfold bodies.share_loop1.body at hx
    unbind hx with ⟨o, it'⟩, hn
    unfold alloc.vec.into_iter.IteratorIntoIter.next at hn
    split at hn
    · next e => rw [items] at e; cases e
    next q qs e =>
    rw [items] at e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    cases same hn
    erw [uncurry_apply_pair] at hx
    cases r with
    | Err e =>
      simp [residual] at hx
      subst hx
      exact .inr ⟨_, (same run).symm⟩
    | Ok u =>
    simp only [branch_ok, bind_ok] at hx
    cases same hx
    rcases ih (alloc.vec.Vec.from_val _ _) run with ⟨rfl, more⟩ | bad
    · refine .inl ⟨rfl, fun r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact more r mem
    · exact .inr bad

/-- The end of a vector, lent. -/
theorem end_lent {v : alloc.vec.Vec Std.U8} {i : Std.Usize} {s : Slice Std.U8} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v ⟨i⟩ = ok (s, back)) :
    i.val ≤ v.val.length ∧ s.val = v.val.drop i.val ∧
      ∀ t : Slice Std.U8, t.val.length = v.val.length-i.val → (back t).val = v.val.take i.val ++ t.val := by
  unfold alloc.vec.Vec.index_mut at h
  unbind h with ⟨s', back'⟩, hs
  cases same h
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut _ _ = _ at hs
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at hs
  split at hs
  rotate_left
  · simp at hs
  next le =>
  cases same hs
  have le : i.val ≤ v.val.length := by
    show i.val ≤ v.slice.val.length
    simpa using le
  refine ⟨le, by show (v.slice.drop i).val = v.slice.val.drop i.val; simp [Slice.drop], fun t len => ?_⟩
  show (Slice.from _ _).val = _
  rw [Slice.from_val]
  show v.val.take i.val ++ t.val.take (min t.val.length (v.val.length-i.val)) ++ v.val.drop (i.val+min t.val.length (v.val.length-i.val)) = _
  rw [show min t.val.length (v.val.length-i.val) = t.val.length by omega, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem text_append (ts us : List (List Std.U8)) : text (ts ++ us) = text ts ++ text us := by
  induction ts with
  | nil => simp [text]
  | cons t ts ih => rw [List.cons_append, text_cons, text_cons, ih]; simp only [ByteArray.append_assoc]

private theorem gathered (keeps : Keeps inst b) {w : Nat} (ps : List (Std.Usize × Std.Usize)) :
    ∀ {ks : List Key} {at_ e : Nat} {xs ys : List bodies.Span}, Starts w at_ ks ps e → Spans w ks ps xs →
      List.Forall₂ (fun x y => bodies.fill inst b x.functions x.start x.bytes = ok (.Ok (), y.bytes)) xs ys →
      ∃ ts, Rows inst b at_ ks ts ∧ bytes (held ys) = text ts := by
  induction ps with
  | nil =>
    intro ks at_ e xs ys starts spans_ run
    obtain ⟨rfl, rfl⟩ := starts
    cases xs with | cons => cases spans_ | nil =>
    cases run
    exact ⟨[], trivial, rfl⟩
  | cons p ps ih =>
    intro ks at_ e xs ys starts spans_ run
    cases xs with | nil => cases spans_ | cons x xs =>
    obtain ⟨fs, st, len, more⟩ := spans_
    cases run with | @cons _ y _ ys one rest =>
    obtain ⟨len', ts, rows, wrote⟩ := fill_ok inst b keeps one
    obtain ⟨us, rows', wrote'⟩ := ih starts.2.2 more rest
    have size_ : (text ts).size = p.2.val := by rw [← wrote, bytes_size, len', len]
    refine ⟨ts ++ us, ?_, ?_⟩
    · have := Rows.append inst b (at_ := at_) (by rw [← starts.2.1, ← st]; exact rows) (by rw [size_]; exact rows')
      rwa [fs, List.take_append_drop] at this
    · show bytes (y.bytes.val ++ held ys) = _
      rw [bytes_append, wrote, wrote', text_append]

private theorem spans_total {w : Nat} (ps : List (Std.Usize × Std.Usize)) :
    ∀ {ks : List Key} {at_ e : Nat} {xs : List bodies.Span}, Starts w at_ ks ps e → Spans w ks ps xs → at_+(held xs).length = e := by
  induction ps with
  | nil =>
    intro ks at_ e xs starts theirs
    cases xs with | cons => cases theirs | nil => exact starts.2
  | cons p ps ih =>
    intro ks at_ e xs starts theirs
    cases xs with | nil => cases theirs | cons x xs =>
    have := ih starts.2.2 theirs.2.2.2
    have := theirs.2.2.1
    simp only [held, List.flatMap_cons, List.length_append] at *
    omega

private theorem called {xs : List bodies.Span} {ys : List (core.result.Result Unit anyhow.Error × bodies.Span)}
    (h : List.Forall₂ (fun x y =>
      (bodies.share.closure_1.Insts.CoreOpsFunctionFnTupleSpanResultTupleError inst).call b x = ok y) xs ys)
    (fine : ∀ y ∈ ys, y.1 = .Ok ()) :
    List.Forall₂ (fun x y => bodies.fill inst b x.functions x.start x.bytes = ok (.Ok (), y.bytes)) xs (ys.map (·.2)) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys one _ ih =>
    refine .cons ?_ (ih fun y m => fine y (List.mem_cons_of_mem _ m))
    have good := fine y List.mem_cons_self
    have one : bodies.share.closure_1.Insts.CoreOpsFunctionFnTupleSpanResultTupleError.call inst b x = ok y := one
    unfold bodies.share.closure_1.Insts.CoreOpsFunctionFnTupleSpanResultTupleError.call at one
    unbind one with ⟨r, s⟩, hr
    cases same one
    rw [hr]
    exact congrArg (fun r => ok (r, s)) good

/-- **All workers** together write what one does. The start of the output stays. -/
theorem share_ok (keeps : Keeps inst b) {par : Par} {ks : Slice Key} {start jobs : Std.Usize} {output out : alloc.vec.Vec Std.U8}
    (run : bodies.share inst par b ks start output jobs = ok (.Ok out)) (low : start.val ≤ output.val.length) :
    out.val.length = output.val.length ∧ ∃ ts, Rows inst b start.val ks.val ts ∧ bytes out.val = bytes (output.val.take start.val) ++ text ts := by
  unfold bodies.share at run
  unbind run with m, hm
  unbind run with count, hc
  unbind run with r, hr
  cases r with
  | Err e => simp [residual] at run
  | Ok ps =>
  obtain ⟨pos, starts⟩ := starts_ok inst b hr
  simp only [branch_ok, bind_ok] at run
  unbind run with ⟨rest, back0⟩, h0
  simp only [uncurry_apply_pair] at run
  unbind run with c, hk
  unbind run with z, hz
  unbind run with ⟨rest1, spans, back⟩, hl
  simp only [uncurry_apply_pair, Par.into_iter.lent, rayon.iter.ParallelIterator.map.lent, bind_ok] at run
  unbind run with ⟨results, m1⟩, hw
  simp only [uncurry_apply_pair] at run
  unbind run with it, hi
  unbind run with o, ho
  rcases all_ok _ rfl ho with ⟨rfl, fine⟩ | ⟨e, rfl⟩
  rotate_left
  · simp at run
  obtain ⟨le, rest_, back0_⟩ := end_lent h0
  have z_ : z = ⟨⟨ks, count, pos⟩, ⟨ps.deref, 0⟩⟩ := by
    unfold core.slice.Slice.chunks at hk
    rw [dite_eq_left pos] at hk
    cases same hk
    unfold core.iter.traits.iterator.Iterator.zip.trait_default at hz
    unbind hz with d, hd
    have d_ : d = ⟨ps.deref, 0⟩ := (same hd).symm
    rw [← same hz, d_]
  subst z_
  have none_yet : (alloc.vec.Vec.new bodies.Span).val = [] := by simp
  obtain ⟨xs, spans_, theirs, gone, good⟩ := lend_loop ps.val (w := count.val) (at_ := start.val) (e := output.val.length) (ks := ks.val)
    (by show List.drop 0 ps.deref.val = _; rw [List.drop_zero]; exact Slice.from_val _ _) rfl rfl (by simpa using starts) (by rw [rest_, List.length_drop]; omega) (by
      intro t v alike _
      rw [none_yet] at alike
      show t.val = held v.val ++ t.val
      rw [List.forall₂_nil_left_iff.mp alike]; rfl) hl
  rw [none_yet, List.nil_append] at spans_
  obtain ⟨ys, calls, results_, back_⟩ := lent_ok hw
  have it_ : it = results := (same hi).symm
  subst it_
  have calls := called inst b calls (by
    intro y mem
    exact fine _ (by rw [results_]; exact List.mem_map_of_mem mem))
  rw [← back_, spans_] at calls
  have alike : Alike xs m1.base.vec.val := calls.imp fun x y h => (fill_ok inst b keeps h).1
  obtain ⟨ts, rows, wrote⟩ := gathered inst b keeps ps.val starts theirs calls
  have held_ := good rest1 m1.base.vec (by rw [spans_]; exact alike) (by rw [gone]; rfl)
  rw [gone, List.append_nil] at held_
  have total : (held xs).length = output.val.length-start.val := by
    have : start.val+(held xs).length = output.val.length := spans_total ps.val starts theirs
    omega
  have made := same run
  have made : back0 (back rest1 m1.base.vec).1 = out := by simpa using made
  have out_ := back0_ (back rest1 m1.base.vec).1 (by rw [held_, alike.held_length, total])
  rw [made, held_] at out_
  refine ⟨by rw [out_, List.length_append, List.length_take, alike.held_length, total]; omega, ts, rows, ?_⟩
  rw [out_, bytes_append, wrote]

#print axioms share_ok

end WasmBody
