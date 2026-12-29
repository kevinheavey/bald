import WasmImageCode
import WasmBytes

/-! Function bodies behind each other, each with its size in front, as `fill` writes them. What a body is stays open. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code LinkBytes
open CoreLink (Codec putAll)
namespace WasmBody
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem step {α β : Type} {m : Result α} {k : α → Result β} {r : β} (h : (Bind.bind m k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  cases m using Result.cases <;> simp_all

/-- The next step of `h`, which ended. -/
macro "unbind " h:ident " with " x:rcasesPat ", " hx:ident : tactic => `(tactic| (
  have rest := step $h
  clear $h
  obtain ⟨$x, $hx, $h⟩ := rest))

theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem lifted {α : Type} {a b : α} (h : (lift a : Result α) = ok b) : b = a := by simpa [lift, eq_comm] using h

theorem context_ok {α C : Type} (i : core.fmt.Display C) {o : Option α} {c : C} {r}
    (h : core.option.Option.Insts.AnyhowContextTNever.context i o c = ok r) : (∃ x, o = some x ∧ r = .Ok x) ∨ r = .Err () := by
  cases o <;> simp [core.option.Option.Insts.AnyhowContextTNever.context] at h ⊢ <;> simp [← h]

theorem residual {α : Type} (e : anyhow.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

@[simp] theorem branch_ok {α : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (E := anyhow.Error) (.Ok x) = ok (.Continue x) := rfl
@[simp] theorem branch_err {α : Type} (e : anyhow.Error) : core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl

theorem not_ok {b c : Bool} (h : anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b = ok c) : c = !b := by
  simpa [anyhow.__private.not, Bool.Insts.Anyhow__privateNotBool, Bool.Insts.Anyhow__privateNotBool.not, eq_comm] using h

/-- Of these, each overflow mode has one. -/
theorem minus {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.minusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem plus {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (le : x.val+y.val ≤ Std.Usize.max) :
    z.val = x.val+y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.plusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem small {n : Std.Usize} {r} (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r) :
    (∃ x : Std.U32, r = .Ok x ∧ x.val = n.val) ∨ r = .Err () := by
  obtain ⟨r', run, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  cases same (run.symm.trans h)
  by_cases x : n.val ≤ Std.U32.max
  · exact .inl (fits x)
  · exact .inr (big (by omega))

/-- A part of a slice that is lent, and what comes back. -/
theorem window {s : Slice Std.U8} {i j : Std.Usize} {o} {back} (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
    ⟨i, j⟩ = ok (o, back)) : o = none ∨ ∃ t, o = some t ∧ i.val ≤ j.val ∧ j.val ≤ s.val.length ∧ t.val.length = j.val-i.val ∧
      ∀ new : Slice Std.U8, new.val.length = j.val-i.val → (back (some new)).val = s.val.take i.val ++ new.val ++ s.val.drop j.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.get_mut _ _ = _ at h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get_mut at h
  split at h
  rotate_left
  · cases same h; exact .inl rfl
  next inside =>
  cases same h
  simp only [UScalar.le_equiv, Slice.length] at inside
  refine .inr ⟨_, rfl, inside.1, inside.2, ?_, fun new len => ?_⟩
  · simp only [Slice.from_val, List.slice, List.length_drop, List.length_take]; omega
  · have few : min new.val.length (s.val.length-i.val) = j.val-i.val := by omega
    simp only []
    rw [dite_eq_left (show new.length = j.val-i.val from len), Slice.from_val]
    show s.val.take i.val ++ new.val.take (min new.val.length (s.val.length-i.val)) ++
      s.val.drop (i.val+min new.val.length (s.val.length-i.val)) = _
    rw [few, show i.val+(j.val-i.val) = j.val by omega, ← len, List.take_length]

/-- Both parts of a slice, lent. -/
theorem cut {α : Type} {s : Slice α} {n : Std.Usize} {x y : Slice α} {back} (h : core.slice.Slice.split_at_mut s n = ok ((x, y), back)) :
    n.val ≤ s.val.length ∧ x.val = s.val.take n.val ∧ y.val = s.val.drop n.val ∧
      ∀ p q : Slice α, p.val.length = n.val → q.val.length = s.val.length-n.val → (back (p, q)).val = p.val ++ q.val := by
  by_cases le : n ≤ s.length
  · obtain ⟨z, run, _, _, one, two, join⟩ := Straight.result (core.slice.Slice.split_at_mut.spec s n le)
    cases same (run.symm.trans h)
    exact ⟨le, one, two, fun p q a b => (join p q a b).1⟩
  · unfold core.slice.Slice.split_at_mut at h
    simp [le] at h

theorem copied {x y z : Slice Std.U8} (h : core.slice.Slice.copy_from_slice core.marker.CopyU8 x y = ok z) : z = y := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · exact (same h).symm
  · simp at h

theorem prefix_ {N : Std.Usize} {x : Std.Array Std.U8 N} {n : Std.Usize} {y : Slice Std.U8}
    (h : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) x ⟨n⟩ = ok y) :
    n.val ≤ N.val ∧ y.val = x.val.take n.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = _ at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · next le =>
    cases same h
    refine ⟨by simpa using le, by simp [List.slice]⟩
  · simp at h

theorem unroll {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
  rw [loop.eq_def]
  exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)

theorem uint_bytes_same : @bald_wasm_image_code.bald_wasm_binary.binary.uint_bytes = @_root_.bald_wasm_binary.binary.uint_bytes := rfl

abbrev Key := Std.Usize × Std.Usize

variable {B : Type} (inst : bodies.Bodies B) (b : B)

/-- Rust's types say that a function which gets `&mut [u8]` can't change its length. -/
def Keeps : Prop := ∀ k s r t, inst.write b k s = ok (r, t) → t.val.length = s.val.length

/-- `text` is what `write` leaves for function `k`, which layout puts at `at_`. -/
def Body (k : Key) (at_ : Nat) (text : List Std.U8) : Prop :=
  text.length < 2^32 ∧ (∃ r, inst.range b k = ok (.Ok r) ∧ r.start.val = at_ ∧ r.end.val = at_+text.length) ∧
    ∃ s t, s.val.length = text.length ∧ t.val = text ∧ inst.write b k s = ok (.Ok (), t)

/-- The size field of a body. -/
def size (text : List Std.U8) : ByteArray := Codec.u32.put text.length

/-- The functions are behind each other from `at_` on. -/
def Rows : Nat → List Key → List (List Std.U8) → Prop
  | _, [], [] => True
  | at_, k :: ks, t :: ts => Body inst b k (at_+(size t).size) t ∧ Rows (at_+(size t).size+t.length) ks ts
  | _, _, _ => False

/-- What they are in the file. -/
def text (ts : List (List Std.U8)) : ByteArray := putAll (fun t => Codec.blob.put (bytes t)) ts

theorem blob_size (t : List Std.U8) : Codec.blob.put (bytes t) = size t ++ bytes t := by
  show Codec.u32.put (bytes t).size ++ bytes t = _
  rw [bytes_size]; rfl

theorem Rows.append {at_ : Nat} {ks js : List Key} {ts us : List (List Std.U8)} (h : Rows inst b at_ ks ts)
    (g : Rows inst b (at_+(text ts).size) js us) : Rows inst b at_ (ks ++ js) (ts ++ us) := by
  induction ks generalizing at_ ts with
  | nil => cases ts with | nil => simpa [text] using g | cons => cases h
  | cons k ks ih =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      refine ⟨h.1, ih h.2 ?_⟩
      have : at_+(text (t :: ts)).size = at_+(size t).size+t.length+(text ts).size := by
        simp only [text, CoreLink.putAll_cons, blob_size, ByteArray.size_append, bytes_size]; omega
      rwa [this] at g

/-- One function. The bytes before it stay, and what follows does not matter yet. -/
theorem put_ok (keeps : Keeps inst b) {k : Key} {start at_ e : Std.Usize} {s s' : Slice Std.U8} (low : start.val ≤ at_.val)
    (run : bodies.put inst b k start at_ s = ok (.Ok e, s')) :
    ∃ t, Body inst b k (at_.val+(size t).size) t ∧ e.val = at_.val+(size t).size+t.length ∧ e.val-start.val ≤ s.val.length ∧
      s'.val.length = s.val.length ∧ ∃ h : List Std.U8, bytes h = size t ∧
        s'.val = s.val.take (at_.val-start.val) ++ (h ++ t) ++ s.val.drop (e.val-start.val) := by
  unfold bodies.put at run
  unbind run with r, hr
  cases r with
  | Err e => simp [residual] at run
  | Ok r =>
  simp only [branch_ok, bind_ok] at run
  unbind run with o, ho
  unbind run with r1, h1
  rcases context_ok _ h1 with ⟨n, hn, rfl⟩ | rfl
  rotate_left
  · simp [residual] at run
  subst hn
  have count := Std.Usize.checked_sub_bv_spec r.end r.start
  rw [← lifted ho] at count
  obtain ⟨order, len, -⟩ := count
  simp only [branch_ok, bind_ok] at run
  unbind run with r2, h2
  rcases small h2 with ⟨n', rfl, n_⟩ | rfl
  rotate_left
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      anyhow.Error.Insts.CoreConvertFrom, anyhow.Error.Insts.CoreConvertFrom.from] at run
  rw [show core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok n' : core.result.Result Std.U32 core.num.error.TryFromIntError)
    = ok (.Continue n') from rfl] at run
  simp only [bind_ok] at run
  obtain ⟨header, k5, hk, five, header_⟩ := WasmBytes.uint_bytes_put n'
  rw [uint_bytes_same, hk] at run
  simp only [bind_ok] at run
  unbind run with o1, ho1
  unbind run with q, hq
  unbind run with q1, hq1
  cases not_ok hq1
  cases q with
  | false =>
    simp only [Bool.not_false, ite_true] at run
    unbind run with a, ha
    simp [anyhow.__private.format_err] at run
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at run
  have place := Std.Usize.checked_add_bv_spec at_ k5
  rw [← lifted ho1] at place
  obtain ⟨p, rfl, p_⟩ : ∃ p, o1 = some p ∧ p = r.start := by
    cases o1 with
    | none => simp [core.option.PartialEqOption.eq] at hq
    | some p => exact ⟨p, rfl, by simpa [core.option.PartialEqOption.eq] using hq⟩
  subst p_
  obtain ⟨-, start_, -⟩ := place
  unbind run with i, hi
  unbind run with i1, hi1
  have i_ : i.val = at_.val-start.val := minus (by first | exact .inl hi | exact .inr hi) low
  have i1_ : i1.val = r.end.val-start.val := minus (by first | exact .inl hi1 | exact .inr hi1) (by omega)
  unbind run with ⟨o2, back⟩, hg
  rcases window hg with rfl | ⟨sub, rfl, _, inside, len_, back_⟩
  · unbind run with a, ha
    simp [anyhow.__private.format_err] at run
  unbind run with ⟨⟨pre, body⟩, join⟩, hs
  obtain ⟨_, pre_, body_, join_⟩ := cut hs
  unbind run with y, hy
  unbind run with z, hz
  cases copied hz
  unbind run with ⟨r3, body'⟩, hw
  cases r3 with
  | Err e => simp [residual] at run
  | Ok u =>
  simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
  cases same run
  have kept := keeps _ _ _ _ hw
  have y_ := (prefix_ hy).2
  have y_len : y.val.length = k5.val := by
    rw [y_, List.length_take]
    have := header.property
    scalar_tac
  have head_ : bytes y.val = Codec.u32.put n.val := by rw [y_, header_, n_]
  have k5_ : k5.val = (Codec.u32.put n.val).size := by rw [← head_, bytes_size, y_len]
  have body_len : body'.val.length = n.val := by rw [kept, body_, List.length_drop]; omega
  have size_ : size body'.val = Codec.u32.put n.val := by unfold size; rw [body_len]
  have whole := join_ y body' y_len (by omega)
  refine ⟨body'.val, ⟨?_, ⟨r, hr, by rw [size_, ← k5_, start_], by rw [size_, ← k5_]; omega⟩, body, body', by rw [body_len, body_, List.length_drop]; omega, rfl, hw⟩,
    ?_, by omega, ?_, y.val, by rw [head_, size_], ?_⟩
  · rw [body_len, ← n_]; exact n'.hBounds
  · rw [size_, ← k5_]; omega
  · rw [back_ _ (by rw [whole, List.length_append]; omega), whole]
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  · rw [back_ _ (by rw [whole, List.length_append]; omega), whole, i_, i1_]

/-! ### All functions of one worker -/

theorem text_cons (t : List Std.U8) (ts : List (List Std.U8)) : text (t :: ts) = size t ++ bytes t ++ text ts := by
  simp only [text, CoreLink.putAll_cons, blob_size]

/-- What an iterator over a slice still has to give. -/
def left {α : Type} (it : core.slice.iter.Iter α) : List α := it.slice.val.drop it.i

theorem next_ok {α : Type} {it it' : core.slice.iter.Iter α} {o : Option α} (h : core.slice.iter.IteratorSliceIter.next it = ok (o, it')) :
    (o = none ∧ left it = []) ∨ ∃ x, o = some x ∧ left it = x :: left it' := by
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · next lt =>
    cases same h
    have lt : it.i < it.slice.val.length := by simpa using lt
    exact .inr ⟨_, rfl, List.drop_eq_getElem_cons lt⟩
  · next ge =>
    cases same h
    have ge : it.slice.val.length ≤ it.i := by simpa using ge
    exact .inl ⟨rfl, List.drop_eq_nil_of_le ge⟩

private theorem fill_loop (keeps : Keeps inst b) {start : Std.Usize} (ks : List Key) :
    ∀ {it : core.slice.iter.Iter Key} {s out : Slice Std.U8} {at_ : Std.Usize}, left it = ks → start.val ≤ at_.val → at_.val-start.val ≤ s.val.length →
      bodies.fill_loop inst it b start s at_ = ok (.Ok (), out) →
      out.val.length = s.val.length ∧ ∃ ts, Rows inst b at_.val ks ts ∧ bytes out.val = bytes (s.val.take (at_.val-start.val)) ++ text ts := by
  unfold bodies.fill_loop
  induction ks with
  | nil =>
    intro it s out at_ items low inside run
    rw [unroll] at run
    unbind run with x, hx
    unfold bodies.fill_loop.body at hx
    unbind hx with ⟨o, it'⟩, hn
    rcases next_ok hn with ⟨rfl, _⟩ | ⟨k, rfl, e⟩
    rotate_left
    · rw [items] at e; cases e
    dsimp only at hx
    unbind hx with i, hi
    have i_ := minus (by first | exact .inl hi | exact .inr hi) low
    unbind hx with c, hc
    cases not_ok hc
    split at hx
    · unbind hx with a, ha
      simp [anyhow.__private.format_err] at hx
      subst hx
      simp at run
    next full =>
    cases same hx
    cases same run
    have full : at_.val-start.val = s.val.length := by rw [← i_]; simpa using full
    exact ⟨rfl, [], trivial, by rw [full, List.take_length]; simp [text]⟩
  | cons k ks ih =>
    intro it s out at_ items low inside run
    rw [unroll] at run
    unbind run with x, hx
    unfold bodies.fill_loop.body at hx
    unbind hx with ⟨o, it'⟩, hn
    rcases next_ok hn with ⟨_, e⟩ | ⟨k', rfl, e⟩
    · rw [items] at e; cases e
    rw [items] at e
    obtain ⟨rfl, rest⟩ := List.cons.inj e
    dsimp only at hx
    unbind hx with ⟨r, s1⟩, hp
    cases r with
    | Err e =>
      simp [residual] at hx
      subst hx
      simp at run
    | Ok e =>
    simp only [uncurry_apply_pair, branch_ok, bind_ok] at hx
    cases same hx
    obtain ⟨t, body, e_, fits, len, h, h_, s1_⟩ := put_ok inst b keeps low hp
    obtain ⟨len', ts, rows, out_⟩ := ih rest.symm (by omega) (by omega) run
    refine ⟨by omega, t :: ts, ⟨body, by rw [← e_]; exact rows⟩, ?_⟩
    have h_len : h.length = (size t).size := by rw [← h_, bytes_size]
    have : s1.val.take (e.val-start.val) = s.val.take (at_.val-start.val) ++ (h ++ t) := by
      rw [s1_]
      apply List.take_left'
      simp only [List.length_append, List.length_take]; omega
    rw [out_, this, text_cons, bytes_append, bytes_append, h_]
    simp only [ByteArray.append_assoc]

/-- **One worker** writes all of its functions behind each other, and nothing else. -/
theorem fill_ok (keeps : Keeps inst b) {ks : Slice Key} {start : Std.Usize} {s out : Slice Std.U8}
    (run : bodies.fill inst b ks start s = ok (.Ok (), out)) :
    out.val.length = s.val.length ∧ ∃ ts, Rows inst b start.val ks.val ts ∧ bytes out.val = text ts := by
  unfold bodies.fill at run
  unbind run with it, hit
  have : it = ⟨ks, 0⟩ := by
    simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, eq_comm] using hit
  subst this
  obtain ⟨len, ts, rows, out_⟩ := fill_loop inst b keeps ks.val (by simp [left]) (le_refl _) (by omega) run
  exact ⟨len, ts, rows, by simpa using out_⟩

#print axioms fill_ok

end WasmBody
