import StringTailPlace
import StringTailOrder

/-! The table that `lay_out` makes: after some zeros, every name can be read at its offset, with a NUL behind it. -/
open Aeneas Aeneas.Std Result bald_string_tail PartialLoop StringTailPlace
namespace StringTailPack
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Chunk := core.ops.range.Range Std.Usize

/-- Chunks behind each other, from `a` to `b`. -/
def Covers : Nat → List Chunk → Nat → Prop
  | a, [], b => a = b
  | a, r :: rs, b => r.start.val = a ∧ a ≤ r.end.val ∧ Covers r.end.val rs b

theorem Covers.append {a m b : Nat} {xs ys : List Chunk} (h : Covers a xs m) (k : Covers m ys b) : Covers a (xs ++ ys) b := by
  induction xs generalizing a with
  | nil => cases h; exact k
  | cons x xs ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem Covers.le {a b : Nat} {xs : List Chunk} (h : Covers a xs b) : a ≤ b := by
  induction xs generalizing a with
  | nil => exact Nat.le_of_eq h
  | cons x xs ih => exact Nat.le_trans h.2.1 (ih h.2.2)

theorem Covers.mem {a b : Nat} {xs : List Chunk} (h : Covers a xs b) {r : Chunk} (mem : r ∈ xs) :
    a ≤ r.start.val ∧ r.start.val ≤ r.end.val ∧ r.end.val ≤ b := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨Nat.le_of_eq h.1.symm, h.1 ▸ h.2.1, h.2.2.le⟩
    · have := ih h.2.2 mem
      have := h.2.1
      omega

/-- The chunk at a place, and those before it. -/
theorem Covers.at {a b : Nat} {xs : List Chunk} (h : Covers a xs b) {i : Nat} {r : Chunk} (at_ : xs[i]? = some r) :
    Covers a (xs.take i) r.start.val := by
  induction xs generalizing a i with
  | nil => simp at at_
  | cons x xs ih =>
    cases i with
    | zero => cases (by simpa using at_ : x = r); exact h.1.symm
    | succ i => exact ⟨h.1, h.2.1, ih h.2.2 (by simpa using at_)⟩

theorem Covers.one {a b c : Nat} {xs : List Chunk} (h : Covers a xs b) (k : Covers a xs c) : b = c := by
  induction xs generalizing a with
  | nil => exact h.symm.trans k
  | cons x xs ih => exact ih h.2.2 k.2.2

theorem min_ok (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> scalar_tac

/-- The names are cut into chunks. -/
theorem chunks_ok (n : Std.Usize) (keys : Slice (Std.U64 × Std.U32)) (none_ : alloc.vec.Vec Chunk) (empty : none_.val = []) :
    Gives (pack_loop0 n keys none_ 0#usize) fun cs => Covers 0 cs.val keys.val.length := by
  unfold pack_loop0
  refine Gives.loops (fun x => Covers 0 x.1.val x.2.val ∧ x.2.val ≤ keys.val.length) ?_ ⟨by rw [empty]; simp [Covers], by simp⟩
  rintro ⟨cs, first⟩ ⟨covers, le⟩
  unfold pack_loop0.body
  dsimp only at covers le ⊢
  have size : keys.len.val = keys.val.length := by simp
  split
  · next lt =>
    have lt : first.val < keys.val.length := by rw [← size]; exact lt
    refine Gives.step fun a one => Gives.step fun b two => Gives.step fun c three => Gives.step fun cs' push => .ret ?_
    have a_ := minus (x := keys.len) (y := first) (by first | exact .inl one | exact .inr one) (by omega)
    have b_ : b.val = min a.val n.val := by rw [lifted two, min_ok]
    have c_ := plus (x := first) (y := b) (by first | exact .inl three | exact .inr three) (by have := keys.property; omega)
    refine ⟨?_, by dsimp only; omega⟩
    rw [pushed _ push]
    exact covers.append ⟨rfl, by dsimp only; omega, rfl⟩
  · next ge =>
    have ge : ¬ first.val < keys.val.length := by rw [← size]; exact ge
    have : first.val = keys.val.length := by omega
    exact .ret (this ▸ covers)

/-! ## Work on each chunk -/

theorem each_calls {α β : Type} {g : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each g xs = ok ys →
    List.Forall₂ (fun x y => g x = ok y) xs ys
  | [], ys, h => by cases (same h : [] = ys); exact .nil
  | x :: xs, ys, h => by
    obtain ⟨y, hy, h⟩ := bound h
    obtain ⟨zs, hz, h⟩ := bound h
    cases (same h : y :: zs = ys)
    exact .cons hy (each_calls hz)

theorem into_next {T : Type} (it : alloc.vec.into_iter.IntoIter T) : Gives (alloc.vec.into_iter.IteratorIntoIter.next it) fun o =>
    (o.1 = none ∧ it.val = []) ∨ ∃ x, o.1 = some x ∧ it.val = x :: o.2.val := by
  intro o ran
  unfold alloc.vec.into_iter.IteratorIntoIter.next at ran
  split at ran
  · next h => cases same ran; exact .inl ⟨rfl, h⟩
  · next x xs h => cases same ran; exact .inr ⟨x, rfl, by simpa using h⟩

/-- `map` calls `f` on each item, with threads or without. -/
theorem map_ok {T R F : Type} (inst : core.ops.function.Fn F T R) (par : Option bald_par.Par) (items : alloc.vec.Vec T) (f : F) :
    Gives (map inst par items f) fun out => List.Forall₂ (fun x y => inst.call f x = ok y) items.val out.val := by
  unfold map
  cases par with
  | none =>
    dsimp only
    refine Gives.step fun it start => ?_
    cases same start
    unfold map_loop
    refine Gives.loops (fun x => ∃ past, items.val = past ++ x.1.val ∧ List.Forall₂ (fun x y => inst.call f x = ok y) past x.2.val) ?_
      ⟨[], by simp, by simp [alloc.vec.Vec.with_capacity]⟩
    rintro ⟨it, all⟩ ⟨past, whole, so_far⟩
    unfold map_loop.body
    refine Gives.step fun ⟨o, it'⟩ next => ?_
    rcases into_next _ _ next with ⟨rfl, stop⟩ | ⟨x, rfl, more⟩
    · refine .ret ?_
      dsimp only at whole stop so_far ⊢
      rw [stop, List.append_nil] at whole
      rw [whole]
      exact so_far
    · dsimp only at whole more so_far ⊢
      refine Gives.step fun y call => Gives.step fun all' push => .ret ⟨past ++ [x], by rw [whole, more]; simp, ?_⟩
      dsimp only
      rw [pushed _ push]
      exact List.rel_append so_far (.cons call .nil)
  | some par =>
    intro out ran
    dsimp only at ran
    obtain ⟨i, one, ran⟩ := bound ran
    cases same one
    obtain ⟨m, two, ran⟩ := bound ran
    cases same two
    exact each_calls (ParLaws.collect_map (ParLaws.gives_vec par items) inst f ran)

/-- A chunk with what its names add. -/
def Sized (s : Sorted) (p : Chunk × Std.Usize) : Prop := (build s p.1.start.val).length+p.2.val = (build s p.1.end.val).length

theorem sized_ok (s : Sorted) (par : Option bald_par.Par) (cs : alloc.vec.Vec Chunk) (covers : Covers 0 cs.val s.keys.val.length)
    (fits : ∀ i ≤ s.keys.val.length, (build s i).length ≤ Std.Usize.max) :
    Gives (map pack.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePairRangeUsizeUsize par cs s) fun out =>
      Covers 0 (out.val.map Prod.fst) s.keys.val.length ∧ ∀ p ∈ out.val, Sized s p := by
  refine (map_ok _ par cs s).imp fun out calls => ?_
  have one : ∀ r ∈ cs.val, ∀ p, pack.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePairRangeUsizeUsize.call s r = ok p → p.1 = r ∧ Sized s p := by
    intro r mem p ran
    unfold pack.closure.Insts.CoreOpsFunctionFnTupleRangeUsizePairRangeUsizeUsize.call at ran
    obtain ⟨r', copy, ran⟩ := bound ran
    obtain ⟨z, size, ran⟩ := bound ran
    cases same ran
    have : r' = r := by
      rw [core.ops.range.CloneRange.clone_usize] at copy
      exact (same copy).symm
    subst this
    exact ⟨rfl, size_ok s r' (covers.mem mem).2.1 fits _ size⟩
  have both : cs.val = out.val.map Prod.fst ∧ ∀ p ∈ out.val, Sized s p := by
    clear covers
    generalize cs.val = l at calls one
    generalize out.val = m at calls
    induction calls with
    | nil => simp
    | cons call _ ih =>
      obtain ⟨rfl, sized⟩ := one _ (by simp) _ call
      obtain ⟨h, k⟩ := ih fun r mem => one r (by simp [mem])
      exact ⟨by rw [h]; simp, List.forall_mem_cons.mpr ⟨sized, k⟩⟩
  exact ⟨both.1 ▸ covers, both.2⟩

/-- Where the bytes of each chunk start. -/
theorem bases_ok (s : Sorted) (start : Std.Usize) (l : Slice (Chunk × Std.Usize)) (covers : Covers 0 (l.val.map Prod.fst) s.keys.val.length)
    (sized : ∀ p ∈ l.val, Sized s p) (fits : ∀ i ≤ s.keys.val.length, start.val+(build s i).length ≤ Std.Usize.max)
    (none_ : alloc.vec.Vec (Chunk × Std.Usize)) (empty : none_.val = []) :
    Gives (pack_loop1 ⟨l, 0⟩ none_ start) fun o => o.2.val = start.val+(build s s.keys.val.length).length ∧
      List.Forall₂ (fun x y => y.1 = x.1 ∧ y.2.val = start.val+(build s x.1.start.val).length) l.val o.1.val := by
  unfold pack_loop1
  refine Gives.loops (fun x => x.1.slice = l ∧ (∃ m, Covers 0 ((l.val.take x.1.i).map Prod.fst) m ∧ x.2.2.val = start.val+(build s m).length) ∧
    List.Forall₂ (fun x y => y.1 = x.1 ∧ y.2.val = start.val+(build s x.1.start.val).length) (l.val.take x.1.i) x.2.1.val) ?_
    ⟨rfl, ⟨0, by simp [Covers], by simp [build]⟩, by simp [empty]⟩
  rintro ⟨it, placed, e⟩ ⟨is, ⟨m, before, e_⟩, so_far⟩
  dsimp only at is before e_ so_far
  subst is
  unfold pack_loop1.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨same_, stop, more⟩ := next_element _ next
  dsimp only at same_ stop more
  cases o with
  | none =>
    refine .ret ?_
    rw [List.take_of_length_le (stop rfl).1] at before so_far
    exact ⟨by rw [e_, before.one covers], so_far⟩
  | some p =>
    obtain ⟨at_, step⟩ := more p rfl
    obtain ⟨r, z⟩ := p
    refine Gives.step fun r' copy => Gives.step fun placed' push => Gives.step fun e' add => .ret ?_
    have : r' = r := by
      rw [core.ops.range.CloneRange.clone_usize] at copy
      exact (same copy).symm
    subst this
    have mem := List.mem_of_getElem? at_
    have size : Sized s (r', z) := sized _ mem
    have ends := covers.mem (List.mem_map_of_mem (f := Prod.fst) mem)
    have here : Covers 0 ((it.slice.val.take it.i).map Prod.fst) r'.start.val := by
      rw [List.map_take]
      exact covers.at (by rw [List.getElem?_map, at_]; rfl)
    have m_ := before.one here
    subst m_
    unfold Sized at size
    dsimp only at size ends
    have room := fits _ ends.2.2
    have e'_ := plus (x := e) (y := z) (by first | exact .inl add | exact .inr add) (by omega)
    have next_ : it.slice.val.take (it.i+1) = it.slice.val.take it.i ++ [(r', z)] := by
      rw [List.take_add_one, at_]; rfl
    refine ⟨same_, ⟨r'.end.val, ?_, by dsimp only; omega⟩, ?_⟩
    · dsimp only
      rw [step, next_, List.map_append]
      exact here.append ⟨rfl, ends.2.1, rfl⟩
    · dsimp only
      rw [step, next_, pushed _ push]
      exact List.rel_append so_far (.cons ⟨rfl, e_⟩ .nil)

/-! ## Room for each chunk -/

abbrev Room := Slice (Option Std.U8)

theorem joined_val {a b : Room} (h : (a.val ++ b.val).length ≤ Std.Usize.max) (c : Room) :
    (if h : (a.val ++ b.val).length ≤ Std.Usize.max then Slice.from (a.val ++ b.val) h else c).val = a.val ++ b.val := by
  rw [dite_eq_left h, Slice.from_val]

theorem lent_ok {T : Type} (v : alloc.vec.Vec T) (x : T) : Gives (alloc.vec.Vec.push_borrowed v x) fun o =>
    o.1.val = v.val ++ [x] ∧ ∀ (w : alloc.vec.Vec T) (init : List T) (y : T), w.val = init ++ [y] → (o.2 w).1.val = init ∧ (o.2 w).2 = y := by
  unfold alloc.vec.Vec.push_borrowed
  refine Gives.step fun p push => .ret ⟨pushed _ push, fun w init y h => ?_⟩
  simp [h, alloc.vec.Vec.shorter]

theorem split_last {α β : Type} {R : α → β → Prop} {b : β} : ∀ {u : List β} {v : List α}, List.Forall₂ R v (u ++ [b]) →
    ∃ w y, v = w ++ [y] ∧ List.Forall₂ R w u ∧ R y b
  | [], _, h => by
    cases h with
    | cons one rest => cases rest; exact ⟨[], _, rfl, .nil, one⟩
  | c :: u, _, h => by
    cases h with
    | cons one rest =>
      obtain ⟨w, y, rfl, more, last⟩ := split_last rest
      exact ⟨_ :: w, y, rfl, .cons one more, last⟩

/-- Each chunk gets the room that it needs. When the rooms come back, they are behind each other as they were. -/
theorem rooms_ok (s : Sorted) (l : Slice (Chunk × Std.Usize)) (covers : Covers 0 (l.val.map Prod.fst) s.keys.val.length)
    (sized : ∀ p ∈ l.val, Sized s p) (room : Room) (room_ : room.val.length = (build s s.keys.val.length).length)
    (none_ : alloc.vec.Vec Room) (empty : none_.val = []) :
    Gives (pack_loop2 ⟨l, 0⟩ (fun a b => (a, b)) room none_) fun o => o.1.val = [] ∧
      List.Forall₂ (fun (x : Chunk × Std.Usize) (r : Room) => r.val.length = x.2.val) l.val o.2.1.val ∧
      ∀ v : alloc.vec.Vec Room, List.Forall₂ (fun a b : Room => a.val.length = b.val.length) v.val o.2.1.val →
        (o.2.2 o.1 v).1.val = (v.val.map (·.val)).flatten := by
  unfold pack_loop2
  refine Gives.loops (fun x => x.1.slice = l ∧ (∃ m, m ≤ s.keys.val.length ∧ Covers 0 ((l.val.take x.1.i).map Prod.fst) m ∧
      (build s m).length+x.2.2.1.val.length = (build s s.keys.val.length).length) ∧
    List.Forall₂ (fun (x : Chunk × Std.Usize) (r : Room) => r.val.length = x.2.val) (l.val.take x.1.i) x.2.2.2.val ∧
    ∀ (t : Room) (v : alloc.vec.Vec Room), t.val.length = x.2.2.1.val.length →
      List.Forall₂ (fun a b : Room => a.val.length = b.val.length) v.val x.2.2.2.val →
      (x.2.1 t v).1.val = (v.val.map (·.val)).flatten ++ t.val) ?_
    ⟨rfl, ⟨0, Nat.zero_le _, by simp [Covers], by simp [build, room_]⟩, by simp [empty], fun t v _ h => by
      dsimp only at h ⊢; rw [empty] at h; cases h' : v.val <;> simp_all⟩
  rintro ⟨it, back, room, rooms⟩ ⟨is, ⟨m, m_le, before, left⟩, so_far, returns_⟩
  dsimp only at is before left so_far returns_
  subst is
  unfold pack_loop2.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨same_, stop, more⟩ := next_element _ next
  dsimp only at same_ stop more
  cases o with
  | none =>
    refine .ret ?_
    rw [List.take_of_length_le (stop rfl).1] at before so_far
    have := before.one covers
    subst this
    have nil : room.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨nil, so_far, fun v h => by rw [returns_ room v rfl h, nil, List.append_nil]⟩
  | some p =>
    obtain ⟨at_, step⟩ := more p rfl
    obtain ⟨r, z⟩ := p
    dsimp only
    have mem := List.mem_of_getElem? at_
    have size : Sized s (r, z) := sized _ mem
    have ends := covers.mem (List.mem_map_of_mem (f := Prod.fst) mem)
    have here : Covers 0 ((it.slice.val.take it.i).map Prod.fst) r.start.val := by
      rw [List.map_take]
      exact covers.at (by rw [List.getElem?_map, at_]; rfl)
    have m_ := before.one here
    subst m_
    unfold Sized at size
    dsimp only at size ends
    have rest := (build_mono s ends.2.2).length_le
    have fits : z.val ≤ room.val.length := by omega
    refine Gives.step fun ⟨o1, room1, rejoin⟩ cut => ?_
    simp only [core.slice.Slice.split_off_mut, core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange,
      core.ops.range.RangeTo.Insts.CoreOpsRangeOneSidedRange.bound, uncurry, bind_ok, bind_tc_ok, fits, ite_true] at cut
    cases same cut
    refine Gives.step fun ⟨front, put⟩ expect => ?_
    simp only [core.option.Option.expect_mut] at expect
    cases same expect
    refine Gives.step fun ⟨rooms', init⟩ push => .ret ?_
    obtain ⟨rooms_, init_⟩ := lent_ok _ _ _ push
    dsimp only at rooms_ init_
    have next_ : it.slice.val.take (it.i+1) = it.slice.val.take it.i ++ [(r, z)] := by
      rw [List.take_add_one, at_]; rfl
    refine ⟨same_, ⟨r.end.val, ends.2.2, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [step, next_, List.map_append]
      exact here.append ⟨rfl, ends.2.1, rfl⟩
    · dsimp only
      rw [Slice.from_val, List.length_drop]
      omega
    · dsimp only
      rw [step, next_, rooms_]
      exact List.rel_append so_far (.cons (by dsimp only; rw [Slice.from_val, List.length_take]; omega) .nil)
    · intro t v tl vs
      dsimp only at tl vs ⊢
      rw [rooms_] at vs
      obtain ⟨w, y, v_, rest, y_⟩ := split_last vs
      obtain ⟨w_, last⟩ := init_ v w y v_
      generalize init v = iv at w_ last ⊢
      obtain ⟨v1, s2⟩ := iv
      dsimp only at w_ last ⊢
      subst last
      rw [Slice.from_val, List.length_take] at y_
      rw [Slice.from_val, List.length_drop] at tl
      have whole : (s2.val ++ t.val).length = room.val.length := by rw [List.length_append]; omega
      have most := room.property
      have fine : (s2.val ++ t.val).length ≤ Std.Usize.max := by omega
      simp only [Option.getD_some]
      rw [returns_ _ v1 (by rw [joined_val fine]; exact whole) (by rw [w_]; exact rest), joined_val fine, w_, v_]
      simp

/-! ## The table -/

theorem joins (s : Sorted) : ∀ (xs : List (Chunk × Std.Usize)) (fs : List Room) (a b : Nat), Covers a (xs.map Prod.fst) b →
    List.Forall₂ (fun (x : Chunk × Std.Usize) (f : Room) => (build s x.1.start.val).map some ++ f.val = (build s x.1.end.val).map some) xs fs →
    (build s a).map some ++ (fs.map (·.val)).flatten = (build s b).map some
  | [], _, a, b, c, h => by cases h; cases c; simp
  | x :: xs, _, a, b, c, h => by
    cases h with
    | cons one rest =>
      have := joins s xs _ _ b c.2.2 rest
      rw [List.map_cons, List.flatten_cons, ← List.append_assoc, ← c.1, one]
      exact this

theorem leads (s : Sorted) (offsets : Std.Usize → Std.U64 → Bool) (start : Nat) : ∀ (rs : List Chunk) (a b : Nat), Covers a rs b →
    (∀ r ∈ rs, Led s offsets start r.start.val r.end.val) → Led s offsets start a b
  | [], a, b, c, _ => fun i lo hi => by cases c; omega
  | r :: rs, a, b, c, h => fun i lo hi => by
    by_cases first : i < r.end.val
    · exact h r (by simp) i (by rw [c.1]; exact lo) first
    · exact leads s offsets start rs _ b c.2.2 (fun q mem => h q (by simp [mem])) i (by omega) hi

theorem settled_ok {α : Type} {P : α → Prop} : Gives (bald_par.settled P) P := by
  intro x ran
  unfold bald_par.settled at ran
  split at ran
  · next h => cases same ran; exact h.choose_spec
  · simp at ran

/-- `table` starts with `start` zeros. The offset of each sorted name leads to it. -/
def Laid (s : Sorted) (start : Nat) (table : List Std.U8) (offsets : List Std.U64) : Prop :=
  table = List.replicate start 0#u8 ++ build s s.keys.val.length ∧ offsets.length = s.names.val.length ∧
  ∀ i < s.keys.val.length, ∃ k x, s.keys.val[i]? = some k ∧ offsets[k.2.val]? = some x ∧ x.val+(text s i).length+1 = start+(build s (i+1)).length

theorem fa_get {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {p : Nat} {x}, xs[p]? = some x →
    ∃ y, ys[p]? = some y ∧ R x y
  | _, _, .nil, p, x, h => by simp at h
  | _, _, .cons one rest, 0, x, h => by cases (by simpa using h : _ = x); exact ⟨_, rfl, one⟩
  | _, _, .cons one rest, p+1, x, h => by simpa using fa_get rest (p := p) (by simpa using h)

theorem fa_of {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    (∀ (p : Nat) (x : α), xs[p]? = some x → ∃ y, ys[p]? = some y ∧ R x y) → List.Forall₂ R xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, k => by
    obtain ⟨y', same_, one⟩ := k 0 x rfl
    cases (by simpa using same_ : y = y')
    exact .cons one (fa_of (by simpa using h) fun p x at_ => by simpa using k (p+1) x (by simpa using at_))

theorem init_ok {T : Type} (u : bald_parallel_write.UninitVec T) (l : List T) (is : u.val = l.map some) :
    Gives (bald_parallel_write.UninitVec.assume_init u) fun v => v.val = l := by
  intro v ran
  unfold bald_parallel_write.UninitVec.assume_init at ran
  split at ran
  · cases same ran
    show (Slice.from (u.val.filterMap id) _).val = l
    rw [Slice.from_val, is, List.filterMap_map]
    simp
  · simp at ran

theorem pack_ok (par : Option bald_par.Par) (names : Slice (Slice Std.U8)) (keys : Slice (Std.U64 × Std.U32)) (start : Std.Usize)
    (fits : ∀ i ≤ keys.val.length, start.val+(build ⟨names, keys⟩ i).length ≤ Std.Usize.max) :
    Gives (pack par names keys start) fun r => Laid ⟨names, keys⟩ start.val r.1.val r.2.val := by
  let s : Sorted := ⟨names, keys⟩
  have fits' : ∀ i ≤ s.keys.val.length, (build s i).length ≤ Std.Usize.max := fun i le => by
    have : start.val+(build s i).length ≤ Std.Usize.max := fits i le
    omega
  unfold pack
  refine Gives.step fun n _ => Gives.step fun cap _ => Gives.step fun cs made => Gives.step fun sized work => ?_
  have covers := chunks_ok n keys _ (by simp [alloc.vec.Vec.with_capacity]) _ made
  obtain ⟨covers, sizes⟩ := sized_ok s par cs covers fits' _ work
  refine Gives.step fun it into => ?_
  cases same into
  refine Gives.step fun ⟨placed, e⟩ bases => ?_
  have deref : (alloc.vec.Vec.deref sized : Slice _).val = sized.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨e_, bases⟩ := bases_ok s start sized.deref (by rw [deref]; exact covers) (by rw [deref]; exact sizes) fits _
    (by simp [alloc.vec.Vec.with_capacity]) _ bases
  dsimp only at e_ bases ⊢
  refine Gives.step fun strings fresh => Gives.step fun ⟨all, unslot⟩ slots => ?_
  cases same fresh
  cases same slots
  refine Gives.step fun ⟨⟨zeros, room⟩, unsplit⟩ split_ => ?_
  unfold core.slice.Slice.split_at_mut at split_
  split at split_
  case isFalse => simp at split_
  next le =>
  cases same split_
  refine Gives.step fun mu zero => ?_
  cases same zero
  refine Gives.step fun zeros' fill => ?_
  obtain ⟨z, ran, z_len, z_⟩ := Wasm.Cut.returned (core.slice.Slice.fill.spec (core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone core.marker.CopyU8)
    _ (some 0#u8) (by simp [core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone, core.mem.maybe_uninit.MaybeUninit.Insts.CoreCloneClone.clone]))
  cases same (ran.symm.trans fill)
  refine Gives.step fun it2 into2 => ?_
  cases same into2
  refine Gives.step fun ⟨room1, rooms, back⟩ share => ?_
  obtain ⟨nil, rooms_, back_⟩ := rooms_ok s sized.deref (by rw [deref]; exact covers) (by rw [deref]; exact sizes) _
    (by simp; omega) _ (by simp [alloc.vec.Vec.with_capacity]) _ share
  dsimp only at nil rooms_ back_ ⊢
  refine Gives.step fun ⟨offsets, filled⟩ work2 => ?_
  unfold place at work2
  obtain ⟨o_len, f_len, each⟩ := settled_ok _ work2
  dsimp only at o_len f_len each ⊢
  rw [deref] at bases rooms_
  have chunk : ∀ (p : Nat) (x : Chunk × Std.Usize), sized.val[p]? = some x → ∃ f, filled.val[p]? = some f ∧
      (build s x.1.start.val).map some ++ f.val = (build s x.1.end.val).map some ∧
      Led s (fun slot y => @decide _ (Classical.propDecidable (offsets.val[slot.val]? = some y))) start.val x.1.start.val x.1.end.val := by
    intro p x at_
    obtain ⟨⟨c, b⟩, pb, hc, hb⟩ := fa_get bases at_
    obtain ⟨room, pr, _⟩ := fa_get rooms_ at_
    dsimp only at hc hb
    subst hc
    obtain ⟨f, pf, run⟩ := each p _ b room pb pr
    have mem := covers.mem (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? at_))
    obtain ⟨bytes, led⟩ := place_ok s x.1 mem.2.1 start.val b room _ hb fits _ run
    exact ⟨f, pf, bytes, led⟩
  have as_many := rooms_.length_eq
  have joined := joins s sized.val filled.val 0 _ covers (fa_of (by omega) fun p x h => by
    obtain ⟨f, pf, b, _⟩ := chunk p x h
    exact ⟨f, pf, b⟩)
  have led := leads s _ start.val (sized.val.map Prod.fst) 0 _ covers (by
    intro r mem
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨p, at_⟩ := List.getElem?_of_mem inside
    obtain ⟨_, _, _, led⟩ := chunk p x at_
    exact led)
  have lens : List.Forall₂ (fun a b : Room => a.val.length = b.val.length) filled.val rooms.val := fa_of f_len fun p f pf => by
    have lt : p < sized.val.length := by have := (List.getElem?_eq_some_iff.mp pf).1; omega
    have at_ : sized.val[p]? = some sized.val[p] := List.getElem?_eq_getElem lt
    obtain ⟨f', pf', b, _⟩ := chunk p _ at_
    cases Option.some.inj (pf.symm.trans pf')
    obtain ⟨room, pr, len⟩ := fa_get rooms_ at_
    have size : Sized s sized.val[p] := sizes _ (List.mem_of_getElem? at_)
    have := congrArg List.length b
    rw [List.length_append, List.length_map, List.length_map] at this
    unfold Sized at size
    exact ⟨room, pr, by omega⟩
  have whole := back_ filled lens
  rw [← whole] at joined
  refine Gives.step fun v done_ => .ret ⟨?_, o_len, fun i lt => ?_⟩
  · refine init_ok _ (List.replicate start.val 0#u8 ++ build s s.keys.val.length) ?_ _ done_
    have none_ : build s 0 = [] := rfl
    have body_ : (back room1 filled).1.val = (build s s.keys.val.length).map some := by rw [none_] at joined; simpa using joined
    have most : start.val ≤ e.val := by omega
    have zeros_ : zeros'.val = List.replicate start.val (some 0#u8) := by
      rw [z_]
      congr 1
      simp [List.length_take]
      omega
    simp only [id]
    rw [dite_eq_left ⟨by simp at zeros_ ⊢; rw [zeros_]; simp; omega, by simp at body_ ⊢; rw [body_]; simp; omega⟩, Slice.from_val, zeros_, body_]
    simp
  · obtain ⟨k, slot, x, hk, hs, holds, eq⟩ := led i (Nat.zero_le _) lt
    exact ⟨k, x, hk, by rw [← hs]; simpa using holds, eq⟩

/-! ## All of it -/

/-- Each name with its last bytes and its place among the names. -/
def Listed (names : List (Slice Std.U8)) (keys : List StringTailOrder.Key) : Prop :=
  ∀ (i : Nat) (k : StringTailOrder.Key), keys[i]? = some k → k.2.val = i ∧ ∃ n : Slice Std.U8, names[i]? = some n ∧ last_word n = ok k.1

theorem narrow (x : Std.Usize) (h : x.val < 2^32) : (UScalar.cast .U32 x).val = x.val := TailOrder.narrow x h

/-- One thread lists the names. -/
theorem listed_ok (names : Slice (Slice Std.U8)) (few : names.val.length < 2^32) (none_ : alloc.vec.Vec StringTailOrder.Key) (empty : none_.val = []) :
    Gives (lay_out_loop ⟨names, 0⟩ none_) fun keys => keys.val.length = names.val.length ∧ Listed names.val keys.val := by
  unfold lay_out_loop
  refine Gives.loops (fun x => x.1.slice = names ∧ x.1.i ≤ names.val.length ∧ x.2.val.length = x.1.i ∧ Listed names.val x.2.val) ?_
    ⟨rfl, Nat.zero_le _, by simp [empty], by simp [Listed, empty]⟩
  rintro ⟨it, keys⟩ ⟨is, le, many, list⟩
  dsimp only at is le many list
  subst is
  unfold lay_out_loop.body
  refine Gives.step fun ⟨o, it'⟩ next => ?_
  obtain ⟨same_, stop, more⟩ := next_element _ next
  dsimp only at same_ stop more
  cases o with
  | none => exact .ret ⟨by have := (stop rfl).1; omega, list⟩
  | some n =>
    obtain ⟨at_, step⟩ := more n rfl
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    refine Gives.step fun w word => Gives.step fun j cast => Gives.step fun keys' push => .ret ?_
    have keys_ := pushed _ push
    refine ⟨same_, by dsimp only; omega, by dsimp only; rw [keys_, List.length_append]; simp; omega, fun i k at' => ?_⟩
    dsimp only at at'
    rw [keys_] at at'
    by_cases old : i < keys.val.length
    · rw [List.getElem?_append_left old] at at'
      exact list i k at'
    · rw [List.getElem?_append_right (by omega)] at at'
      have : i-keys.val.length = 0 := by
        by_contra ne
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ne
        rw [hj] at at'
        simp at at'
      rw [this] at at'
      cases (by simpa using at' : (w, j) = k)
      have i_ : i = it.i := by omega
      subst i_
      have len : (alloc.vec.Vec.len keys).val = it.i := by simp [many]
      exact ⟨by dsimp only; rw [lifted cast, narrow _ (by rw [len]; omega), len], n, at_, word⟩

theorem word_valid {names : Slice (Slice Std.U8)} (plain : ∀ n ∈ names.val, TailOrder.Name n.val) {keys : List StringTailOrder.Key}
    (list : Listed names.val keys) : ∀ k ∈ keys, StringTailOrder.Valid names k := by
  intro k mem
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨place, n, hn, word⟩ := list i k at_
  obtain ⟨a, run, bytes⟩ := StringTailOrder.word_run n
  exact ⟨n, a, by rw [place]; exact hn, plain n (List.mem_of_getElem? hn), same (word.symm.trans run), bytes⟩

/-- The names add at most their bytes and a NUL each. -/
theorem build_le (s : Sorted) (i : Nat) (le : i ≤ s.keys.val.length) :
    (build s i).length ≤ ((s.keys.val.take i).map fun k => (StringTailOrder.name_ s.names k).length+1).sum := by
  induction i with
  | zero => simp [build]
  | succ i ih =>
    have lt : i < s.keys.val.length := le
    have here : s.keys.val[i]? = some s.keys.val[i] := List.getElem?_eq_getElem lt
    have t : text s i = StringTailOrder.name_ s.names s.keys.val[i] := by simp [text, StringTailOrder.name_, here]
    have := ih (by omega)
    have grown : (build s (i+1)).length ≤ (build s i).length+((text s i).length+1) := by
      by_cases own : Owns s i
      · exact Nat.le_of_eq ((grows s i).1 own)
      · rw [(grows s i).2 own]; omega
    rw [List.take_add_one, here, List.map_append, List.sum_append]
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← t]
    omega

/-- Every name can be read at its offset, behind the zeros and with a NUL after it. -/
structure Reads (names : List (Slice Std.U8)) (start : Nat) (table : List Std.U8) (offsets : List Std.U64) : Prop where
  many : offsets.length = names.length
  zeros : List.replicate start 0#u8 <+: table
  each : ∀ (i : Nat) (n : Slice Std.U8), names[i]? = some n → ∃ x : Std.U64, offsets[i]? = some x ∧ start ≤ x.val ∧ n.val ++ [0#u8] <+: table.drop x.val

/-- **Whatever order sorting gives,** the names read back. -/
theorem sorted_ok (par : Option bald_par.Par) (names : Slice (Slice Std.U8)) (start : Std.Usize)
    (fits : start.val+(names.val.map (·.val.length+1)).sum ≤ Std.Usize.max) {keys : List StringTailOrder.Key} (many : keys.length = names.val.length)
    (list : Listed names.val keys) (sorted : Slice StringTailOrder.Key) (perm : sorted.val.Perm keys) :
    Gives (pack par names sorted start) fun r => Reads names.val start.val r.1.val r.2.val := by
  let s : Sorted := ⟨names, sorted⟩
  have total : (sorted.val.map fun k => (StringTailOrder.name_ names k).length+1).sum = (names.val.map (·.val.length+1)).sum := by
    rw [(perm.map _).sum_eq]
    congr 1
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases lt : i < keys.length
    · have at_ : keys[i]? = some keys[i] := List.getElem?_eq_getElem lt
      obtain ⟨place, n, hn, _⟩ := list i _ at_
      rw [at_, hn]
      simp [StringTailOrder.name_, place, hn]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rfl
  refine (pack_ok par names sorted start fun i le => ?_).imp fun r laid => ?_
  · have := build_le s i le
    have split_ : ((s.keys.val.take i).map fun k => (StringTailOrder.name_ s.names k).length+1).sum ≤
        (s.keys.val.map fun k => (StringTailOrder.name_ s.names k).length+1).sum := by
      conv_rhs => rw [← List.take_append_drop i s.keys.val]
      rw [List.map_append, List.sum_append]
      omega
    have total : (s.keys.val.map fun k => (StringTailOrder.name_ s.names k).length+1).sum = (names.val.map (·.val.length+1)).sum := total
    show start.val+(build s i).length ≤ _
    omega
  · obtain ⟨table, many', found⟩ := laid
    refine ⟨many', table ▸ List.prefix_append _ _, fun i n hn => ?_⟩
    have lt : i < keys.length := by rw [many]; exact (List.getElem?_eq_some_iff.mp hn).1
    have at_ : keys[i]? = some keys[i] := List.getElem?_eq_getElem lt
    obtain ⟨place, _⟩ := list i _ at_
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (perm.mem_iff.mpr (List.mem_of_getElem? at_))
    obtain ⟨k, x, hk, hx, off⟩ := found j (List.getElem?_eq_some_iff.mp hj).1
    cases Option.some.inj (hk.symm.trans hj)
    rw [place] at hx
    have t : text s j = n.val := by
      have hj : s.keys.val[j]? = some keys[i] := hj
      simp [text, hj, place, s, hn]
    have t' : text ⟨names, sorted⟩ j = n.val := t
    rw [t'] at off
    have room := build_room s j
    rw [t] at room
    refine ⟨x, hx, by show start.val ≤ _; have : (build ⟨names, sorted⟩ (j+1)).length = (build s (j+1)).length := rfl; omega, ?_⟩
    obtain ⟨p, hp⟩ := build_ends s j
    obtain ⟨q, hq⟩ := build_mono s (show j+1 ≤ s.keys.val.length from (List.getElem?_eq_some_iff.mp hj).1)
    rw [t] at hp
    have size : p.length+(n.val.length+1) = (build s (j+1)).length := by rw [← hp]; simp
    have x_ : x.val = (List.replicate start.val 0#u8 ++ p).length := by
      have : (build ⟨names, sorted⟩ (j+1)).length = (build s (j+1)).length := rfl
      rw [List.length_append, List.length_replicate]
      omega
    have table' : r.1.val = (List.replicate start.val 0#u8 ++ p) ++ ((n.val ++ [0#u8]) ++ q) := by
      rw [table]
      show List.replicate _ _ ++ build s s.keys.val.length = _
      rw [← hq, ← hp]
      simp
    rw [table', x_, List.drop_left]
    exact List.prefix_append _ _

theorem few_ok {n : Std.Usize} {r} (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r)
    {b} (fine : core.result.Result.is_ok r = ok b) (yes : b = true) : n.val < 2^32 := by
  obtain ⟨r', run, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  cases same (run.symm.trans h)
  by_contra out
  have := big (by simp [Std.U32.max, Std.U32.numBits] at *; omega)
  rw [this] at fine
  have := same fine
  simp_all

/-- The vector of a sorted slice. -/
theorem lent_all {T : Type} {v : alloc.vec.Vec T} {s : Slice T} {back} (h : lift (alloc.vec.Vec.deref_mut v) = ok (s, back)) :
    s.val = v.val ∧ ∀ t : Slice T, (alloc.vec.Vec.deref (back t)).val = t.val := by
  have h := lifted h
  unfold alloc.vec.Vec.deref_mut at h
  cases h
  exact ⟨rfl, fun t => Slice.from_val _ _⟩

theorem sort_ok (names : Slice (Slice Std.U8)) (plain : ∀ n ∈ names.val, TailOrder.Name n.val) (keys : Slice StringTailOrder.Key)
    (list : Listed names.val keys.val) (cmp : StringTailOrder.Key → StringTailOrder.Key → Result Ordering)
    (is : ∀ a b, cmp a b = lay_out.closure.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b)) :
    Gives (bald_par.sort.unstable cmp keys) fun sorted => sorted.val.Perm keys.val := by
  intro sorted ran
  obtain ⟨out, run, perm, _⟩ := ParLaws.unstable_ok (StringTailOrder.ordered names keys.val (word_valid plain list) cmp is)
  cases same (run.symm.trans ran)
  exact perm

/-- **`lay_out`.** The names hold no NUL, and fit into memory with one each. With threads or without, every name reads back. -/
theorem lay_out_ok (par : Option bald_par.Par) (names : Slice (Slice Std.U8)) (start : Std.Usize) (plain : ∀ n ∈ names.val, TailOrder.Name n.val)
    (fits : start.val+(names.val.map (·.val.length+1)).sum ≤ Std.Usize.max) :
    Gives (lay_out par names start) fun r => Reads names.val start.val r.1.val r.2.val := by
  unfold lay_out
  refine Gives.step fun r one => Gives.step fun b two => Gives.step fun _ yes => ?_
  have few : names.val.length < 2^32 := by
    have := few_ok one two (by unfold massert at yes; split at yes <;> simp_all)
    simpa using this
  cases par with
  | none =>
    dsimp only
    refine Gives.step fun it start_ => ?_
    cases same start_
    refine Gives.step fun keys list => ?_
    obtain ⟨many, list⟩ := listed_ok names few _ (by simp [alloc.vec.Vec.with_capacity]) _ list
    refine Gives.step fun ⟨slice, back⟩ lend => Gives.step fun sorted sort => ?_
    obtain ⟨slice_, back_⟩ := lent_all lend
    have perm := sort_ok names plain slice (by rw [slice_]; exact list) _ (fun a b => by
      simp [lay_out.closure.Insts.CoreOpsFunctionFnMutPairShared5PairU64U32Shared6PairU64U32Ordering,
        lay_out.closure.Insts.CoreOpsFunctionFnMutPairShared5PairU64U32Shared6PairU64U32Ordering.call_mut]) _ sort
    exact sorted_ok none names start fits many list _ (by rw [back_, ← slice_]; exact perm)
  | some par =>
    dsimp only
    refine Gives.step fun i one => ?_
    cases same one
    refine Gives.step fun e two => ?_
    cases same two
    refine Gives.step fun c _ => Gives.step fun m three => ?_
    cases same three
    refine Gives.step fun m' four => ?_
    cases same four
    refine Gives.step fun keys collect => ?_
    obtain ⟨ys, run, ys_, places⟩ := ParLaws.numbered_ok names.val 0 (by have := names.property; omega)
    have calls := each_calls (ParLaws.collect_map (xs := ys) (ParLaws.gives_enumerate (ParLaws.gives_iter par names) run) _ _ collect)
    have many : keys.val.length = names.val.length := by rw [← calls.length_eq, ← ys_, List.length_map]
    have list : Listed names.val keys.val := by
      intro i k at_
      have lt : i < ys.length := by rw [calls.length_eq]; exact (List.getElem?_eq_some_iff.mp at_).1
      have here : ys[i]? = some ys[i] := List.getElem?_eq_getElem lt
      obtain ⟨k', at', call⟩ := fa_get calls here
      cases Option.some.inj (at_.symm.trans at')
      have name_ : names.val[i]? = some ys[i].2 := by rw [← ys_, List.getElem?_map, here]; rfl
      have place_ : ys[i].1.val = i := by
        have := congrArg (·[i]?) places
        simp only [List.getElem?_map, here, Option.map_some] at this
        rw [List.getElem?_range' (by rw [← ys_, List.length_map]; exact lt)] at this
        simpa using this
      generalize ys[i] = y at call name_ place_
      obtain ⟨j, n⟩ := y
      dsimp only at name_ place_
      simp only [lay_out.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Shared4SliceU8PairU64U32,
        lay_out.closure_1.Insts.CoreOpsFunctionFnTuplePairUsizeShared3Shared4SliceU8PairU64U32.call, uncurry] at call
      obtain ⟨w, word, call⟩ := bound call
      obtain ⟨p, cast, call⟩ := bound call
      cases same call
      have := (List.getElem?_eq_some_iff.mp name_).1
      exact ⟨by dsimp only; rw [lifted cast, narrow _ (by omega), place_], n, name_, word⟩
    refine Gives.step fun ⟨slice, back⟩ lend => Gives.step fun sorted sort => ?_
    obtain ⟨slice_, back_⟩ := lent_all lend
    have perm := sort_ok names plain slice (by rw [slice_]; exact list) _ (fun a b => rfl) _ sort
    exact sorted_ok (some par) names start fits many list _ (by rw [back_, ← slice_]; exact perm)

#print axioms pack_ok
#print axioms lay_out_ok
end StringTailPack
