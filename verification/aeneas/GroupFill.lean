import InputParse
import ParseLoops

/-! `LinkStorage::try_fill` makes a slice from what a closure returns for each
index. If it succeeds, every element is what the closure returned for its
index. The proof reads the translated loop, with a slot of the arena as an
`Option` that is empty until the loop writes it. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
open core.iter.adapters.enumerate core.slice.iter
namespace bald_input_parse
variable {σ : Type} [Foreign σ] {T E F : Type}

/-- What `make` returned for the first indexes. -/
def Made (inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)) (f : F) (xs : List T) : Prop :=
  ∀ (i : Nat) x, xs[i]? = some x → ∃ n : Std.Usize, n.val = i ∧ inst.call_mut f n = ok (.Ok x,f)

/-- The state of the loop after the elements `xs`. -/
structure Filled (inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)) (f : F) (n : Nat)
    (it : Enumerate (IterMut (Option T))) (back : Enumerate (IterMut (Option T)) → Enumerate (IterMut (Option T))) (g : F) (xs : List T) : Prop where
  same : g = f
  made : Made inst f xs
  slots : it.iter.slice.val.length = n
  at_ : it.iter.i = xs.length
  count : it.count.val = xs.length
  inside : xs.length ≤ n
  writes : ∀ e : Enumerate (IterMut (Option T)), e.iter.slice.val.length = n →
    (back e).iter.slice.val = xs.map some ++ e.iter.slice.val.drop xs.length

/-- One step of the iterator that hands out the slots. -/
theorem slot_step {it it' : Enumerate (IterMut (Option T))} {o restore}
    (h : IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut (Option T)) it = ok (o,it',restore)) :
    (o = none ∧ it.iter.slice.val.length ≤ it.iter.i ∧ it'.iter = it.iter ∧ ∀ e, restore e none = e) ∨
      ∃ x, o = some (it.count,x) ∧ it.iter.i < it.iter.slice.val.length ∧ it'.iter.slice = it.iter.slice ∧
        it'.iter.i = it.iter.i + 1 ∧ it'.count.val = it.count.val + 1 ∧
        ∀ e m y, (restore e (some (m,y))).iter.slice.val = e.iter.slice.val.set it.iter.i y := by
  simp only [IteratorEnumerate.next_mut,IteratorIterMut.next] at h
  by_cases lt : it.iter.i < it.iter.slice.val.length
  · simp only [show it.iter.i < it.iter.slice.len.val from lt,_root_.dite_true] at h
    peel h with r first
    cases ParseRun.same first
    peel h with n total
    cases ParseRun.same h
    exact .inr ⟨_,rfl,lt,rfl,rfl,by dsimp only; rw [plus total]; rfl,fun e m y => by simp [Slice.setAtNat]⟩
  · simp only [show ¬it.iter.i < it.iter.slice.len.val from lt,_root_.dite_false] at h
    peel h with r first
    cases ParseRun.same first
    cases ParseRun.same h
    exact .inl ⟨rfl,by omega,rfl,fun e => by simp⟩

/-- Reading the slots after the loop. -/
theorem read_slots {s : Slice (Option T)} {out : Slice T} {xs : List T} (full : s.val = xs.map some)
    (h : core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref s = ok out) : out.val = xs := by
  unfold core.mem.maybe_uninit.SliceMaybeUninit.assume_init_ref at h
  split at h
  · rw [← ParseRun.same h]
    simp [full]
  · simp at h

/-- A step that goes on keeps the state of the loop. -/
theorem fill_step {inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)} {n : Nat} {f : F} {begin_ start_}
    (keeps : ∀ i r g, inst.call_mut f i = ok (r,g) → g = f) :
    ∀ x y : Enumerate (IterMut (Option T)) × (Enumerate (IterMut (Option T)) → Enumerate (IterMut (Option T))) × F, (∃ xs, Filled inst f n x.1 x.2.1 x.2.2 xs) →
    (match x with | (it,back,g) => bald_input_storage.LinkStorage.try_fill_loop.body inst begin_ start_ it back g) = ok (.cont y) →
    (∃ xs, Filled inst f n y.1 y.2.1 y.2.2 xs) ∧ n - y.1.iter.i < n - x.1.iter.i := by
  rintro ⟨it,back,g⟩ y ⟨xs,inv⟩ run
  simp only [bald_input_storage.LinkStorage.try_fill_loop.body] at run
  peel run with r step
  obtain ⟨o,it',restore⟩ := r
  obtain ⟨rfl,_⟩ | ⟨x,rfl,lt,still,next_,count,set_⟩ := slot_step step
  · peel run with s' got_
    simp at run
  peel run with r call
  obtain ⟨r,g'⟩ := r
  cases inv.same
  cases keeps _ _ _ call
  peel run with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => peel run with r1 left; simp at run
  peel run with w wrote
  cases same wrote
  cases same run
  have place : it.iter.i = xs.length := inv.at_
  have slots_ : it.iter.slice.val.length = n := inv.slots
  refine ⟨⟨xs ++ [v],⟨rfl,fun i x get => ?_,by rw [still]; exact slots_,by simp [next_,place],by simp [count,inv.count],by simp; omega,fun e len => ?_⟩⟩,by dsimp only; omega⟩
  · rw [List.getElem?_append] at get
    split at get
    · exact inv.made i x get
    · obtain ⟨rfl⟩ : i = xs.length := by
        have := (List.getElem?_eq_some_iff.mp get).1
        simp at this; omega
      simp at get
      exact ⟨it.count,inv.count,get ▸ call⟩
  · dsimp only
    rw [inv.writes _ (by rw [set_]; simp [len]),set_,place]
    have : xs.length < e.iter.slice.val.length := by omega
    rw [List.drop_eq_getElem_cons (by simpa using this),List.drop_set_of_lt (by omega)]
    simp

/-- Every element is what the closure returned for its index, if the closure leaves what it captured as it was. -/
theorem filled {copy_ : core.marker.Copy T} {inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)}
    {storage : bald_input_storage.LinkStorage (σ := σ)} {n : Std.Usize} {f : F} {s : Slice T}
    (keeps : ∀ i r g, inst.call_mut f i = ok (r,g) → g = f)
    (h : bald_input_storage.LinkStorage.try_fill copy_ inst storage n f = ok (.Ok s)) :
    s.val.length = n.val ∧ Made inst f s.val := by
  unfold bald_input_storage.LinkStorage.try_fill at h
  obtain ⟨zero,h⟩ | ⟨_,h⟩ := tested h
  · peel h with e nothing
    cases same h
    rw [← same nothing]
    exact ⟨by simp [zero],fun i x get => by simp at get⟩
  peel h with slots room
  have size : slots.val.length = n.val := by
    simp [bald_input_storage.LinkStorage.with_arena,
      bald_input_storage.LinkStorage.try_fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut4LinkArenaMut2SliceMaybeUninit.call_once,
      bald_input_storage.LinkArena.slice_uninit] at room
    rw [← room]
    simp
  peel h with pair begun
  cases same begun
  peel h with pair begun
  cases same begun
  unfold bald_input_storage.LinkStorage.try_fill_loop at h
  refine loop_ok (fun a => ∃ xs, Filled inst f n.val a.1 a.2.1 a.2.2 xs) (fun a => n.val - a.1.iter.i)
    (fun r => ∀ s, r = .Ok s → s.val.length = n.val ∧ Made inst f s.val) (fill_step keeps) ?_ _ _ ⟨[],⟨rfl,fun i x get => by simp at get,size,rfl,rfl,Nat.zero_le _,fun e _ => by simp⟩⟩ h s rfl
  · rintro ⟨it,back,g⟩ z ⟨xs,inv⟩ run s rfl
    simp only [bald_input_storage.LinkStorage.try_fill_loop.body] at run
    peel run with r step
    obtain ⟨o,it',restore⟩ := r
    obtain ⟨rfl,over,still,none_⟩ | ⟨x,rfl,_⟩ := slot_step step
    · peel run with s' got_
      cases same run
      have place : it.iter.i = xs.length := inv.at_
      have slots_ : it.iter.slice.val.length = n.val := inv.slots
      have inside : xs.length ≤ n.val := inv.inside
      rw [none_] at got_
      have := read_slots (xs := xs) (by
        rw [inv.writes _ (by rw [still]; exact slots_),still]
        simp; omega) got_
      rw [this]
      exact ⟨by omega,inv.made⟩
    · peel run with r call
      peel run with cf go
      obtain ⟨v,_,rfl⟩ | ⟨e,_,rfl⟩ := branched.mp go
      · peel run with w wrote
        cases same run
      · peel run with r1 left
        cases same run
        exact (residual left).elim

/-- If it fails, the closure returned that error for some index. -/
theorem unfilled {copy_ : core.marker.Copy T} {inst : core.ops.function.FnMut F Std.Usize (core.result.Result T E)}
    {storage : bald_input_storage.LinkStorage (σ := σ)} {n : Std.Usize} {f : F} {e : E}
    (keeps : ∀ i r g, inst.call_mut f i = ok (r,g) → g = f)
    (h : bald_input_storage.LinkStorage.try_fill copy_ inst storage n f = ok (.Err e)) :
    ∃ i r, inst.call_mut f i = ok (.Err r,f) := by
  unfold bald_input_storage.LinkStorage.try_fill at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with s nothing
    cases same h
  peel h with slots room
  peel h with pair begun
  cases same begun
  peel h with pair begun
  cases same begun
  unfold bald_input_storage.LinkStorage.try_fill_loop at h
  refine loop_ok (fun a => a.2.2 = f) (fun a => a.1.iter.slice.val.length - a.1.iter.i)
    (fun r => ∀ e, r = .Err e → ∃ i r, inst.call_mut f i = ok (.Err r,f)) ?_ ?_ _ _ rfl h e rfl
  · rintro ⟨it,back,g⟩ y rfl run
    simp only [bald_input_storage.LinkStorage.try_fill_loop.body] at run
    peel run with r step
    obtain ⟨o,it',restore⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,lt,still,next_,_⟩ := slot_step step
    · peel run with s' got_
      cases same run
    peel run with r call
    obtain ⟨r,g'⟩ := r
    cases keeps _ _ _ call
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · peel run with w wrote
      cases same run
      refine ⟨rfl,?_⟩
      dsimp only
      rw [still,next_]
      omega
    · peel run with r1 left
      cases same run
  · rintro ⟨it,back,g⟩ z rfl run e rfl
    simp only [bald_input_storage.LinkStorage.try_fill_loop.body] at run
    peel run with r step
    obtain ⟨o,it',restore⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,_⟩ := slot_step step
    · peel run with s' got_
      cases same run
    peel run with r call
    obtain ⟨r,g'⟩ := r
    cases keeps _ _ _ call
    peel run with cf go
    obtain ⟨v,rfl,rfl⟩ | ⟨e',rfl,rfl⟩ := branched.mp go
    · peel run with w wrote
      cases same run
    · exact ⟨_,_,call⟩

#print axioms filled
end bald_input_parse
