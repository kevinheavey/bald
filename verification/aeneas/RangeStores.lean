import PeParts
import Straight

/-! What a successful run says about its steps, for loops that store parts into a file and list places. -/
open Aeneas Aeneas.Std Result ControlFlow
open PeBytes (raw)
open PeStore (part store)
namespace RangeStores
universe u v w

theorem bound {A : Type u} {B : Type v} {x : Result A} {f : A → Result B} {y : B} (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ok_inj {α : Type u} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem loop_ok {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | .cont z => loop body z = ok y | .done w => w = y := by
  rw [loop.eq_1] at h
  obtain ⟨c,hc,h⟩ := bound h
  refine ⟨c,hc,?_⟩
  cases c with
  | cont => exact h
  | done => exact ok_inj h

theorem loop_cont {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x z : α} (h : body x = ok (.cont z)) : loop body x = loop body z := by
  rw [loop.eq_def,h,bind_ok]

theorem loop_done {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop.eq_def,h,bind_ok]

theorem pushed {A : Type} {v w : alloc.vec.Vec A} {x : A} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

theorem push_runs {A : Type} (v : alloc.vec.Vec A) (x : A) (room : v.val.length < Std.Usize.max) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  have : ∃ w, alloc.vec.Vec.push v x = ok w := by
    unfold alloc.vec.Vec.push
    dsimp only
    rw [dite_eq_left (by simp; omega)]
    exact ⟨_,rfl⟩
  obtain ⟨w,run⟩ := this
  exact ⟨w,run,pushed run⟩

/-- An addition of a run that did not stop, if its sum fits. -/
theorem sum64 {x y z : Std.U64} (h : x+y = ok z) (fits : x.val+y.val < 2^64) : z.val = x.val+y.val := by
  obtain ⟨w,run,_,is⟩ := Straight.plus64 x y (by scalar_tac)
  cases ok_inj (h.symm.trans run); exact is

theorem wrapped64 {x y : Std.U64} (fits : x.val+y.val < 2^64) : (Std.U64.wrapping_add x y).val = x.val+y.val := by
  obtain ⟨w,_,run,is⟩ := Straight.plus64 x y (by scalar_tac)
  rw [run]; exact is

private theorem same (l : List Std.U8) (k : Nat) (x : List Std.U8) (room : k+x.length ≤ l.length) : l.setSlice! k x = store l k x := by
  have fits : min x.length (l.length-k) = x.length := by omega
  simp only [List.setSlice!,fits,store,List.take_length]

private theorem inner {l y : List UInt8} {k n : Nat} (room : k+n ≤ l.length) (small : y.length ≤ n) :
    store l k (store (part l k n) 0 y) = store l k y := by
  have wide : (part l k n).length = n := PeStore.field_length room
  have all : (store (part l k n) 0 y).length = n := by rw [PeStore.store_length (by omega),wide]
  apply List.ext_getElem?
  intro i
  conv_rhs => rw [PeStore.store_get (by omega)]
  rw [PeStore.store_get (by omega),all]
  by_cases here : k ≤ i ∧ i < k+n
  · rw [ite_eq_left here,PeStore.store_get (by omega),PeStore.field_get]
    have back : k+(i-k) = i := by omega
    simp only [Nat.sub_zero,back]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right here,ite_eq_right (by omega)]

/-- **A range of the file that a function writes from its start.** The rest of the file stays. -/
theorem ranged {file a : Slice Std.U8} {r : core.ops.range.Range Std.Usize} {back : Slice Std.U8 → Slice Std.U8}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file r = ok (a,back)) :
    r.start.val ≤ r.end.val ∧ r.end.val ≤ file.val.length ∧ a.val.length = r.end.val-r.start.val ∧
      ∀ (x : Slice Std.U8) (y : List UInt8), y.length ≤ a.val.length → raw x.val = store (raw a.val) 0 y → raw (back x).val = store (raw file.val) r.start.val y := by
  by_cases fits : r.start.val ≤ r.end.val ∧ r.end.val ≤ file.val.length
  swap
  · exfalso
    change core.slice.index.SliceIndexRangeUsizeSlice.index_mut r file = _ at cut
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at cut
    split at cut
    · rename_i h; exact fits h
    · simp at cut
  obtain ⟨⟨b,back'⟩,cut',is,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r file fits.1 fits.2)
  cases ok_inj (cut.symm.trans cut')
  have len : a.val.length = r.end.val-r.start.val := len
  refine ⟨fits.1,fits.2,len,fun x y small are => ?_⟩
  have size : x.val.length = a.val.length := by
    have := congrArg List.length are
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; omega),PeBytes.raw_length] at this
  have here : a.val = part file.val r.start.val (r.end.val-r.start.val) := by
    change a.val = _ at is
    rw [is]; simp [List.slice,part]
  rw [put,Slice.setSlice!_val,same _ _ _ (by omega),PeStore.raw_store,are,here,
    show raw (part file.val r.start.val (r.end.val-r.start.val)) = part (raw file.val) r.start.val (r.end.val-r.start.val) by simp [raw,part,List.map_take,List.map_drop]]
  exact inner (by rw [PeBytes.raw_length]; omega) (by omega)

/-- What an iterator yields for a list of items, as far as its steps succeed. `ahead` says which items are left. -/
structure Yields {I : Type u} {T : Type v} {X : Type w} (next : I → Result (Option T × I)) (F : X → T → Prop) (ahead : I → List X → Prop) : Prop where
  stop : ∀ {i o j}, ahead i [] → next i = ok (o,j) → o = none
  step : ∀ {i x xs o j}, ahead i (x::xs) → next i = ok (o,j) → ∃ y, o = some y ∧ F x y ∧ ahead j xs

/-- A list of base relocations as numbers. -/
def sites (v : alloc.vec.Vec (Std.U64 × Std.U16)) : List (Nat × Nat) := v.val.map fun e => (e.1.val,e.2.val)

private theorem ended {A : Type} {s : Slice A} {k : Nat} {o j} (h : s.val.length ≤ k)
    (run : core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (o,j)) : o = none := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  rw [dite_eq_right (by simpa using h)] at run
  cases ok_inj run; rfl

private theorem following {A : Type} {s : Slice A} {k : Nat} {o j} (h : k < s.val.length)
    (run : core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (o,j)) : o = some s.val[k] ∧ j = ⟨s,k+1⟩ := by
  unfold core.slice.iter.IteratorSliceIter.next at run
  rw [dite_eq_left (by simpa using h)] at run
  cases ok_inj run; exact ⟨rfl,rfl⟩

private theorem more {A : Type} {l xs : List A} {k : Nat} {x : A} (h : x::xs = l.drop k) : ∃ inside : k < l.length, x = l[k] ∧ xs = l.drop (k+1) := by
  have inside : k < l.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  rw [List.drop_eq_getElem_cons inside] at h
  cases h
  exact ⟨inside,rfl,rfl⟩

/-- A closure over the items of a slice. It must hand back itself. -/
theorem Yields.map {A B : Type} {C : Type u} (fn : core.ops.function.FnMut C A B) (c : C) (same : ∀ {a b d}, fn.call_mut c a = ok (b,d) → d = c) (s : Slice A) :
    Yields (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter A) fn).next (fun a b => fn.call_mut c a = ok (b,c))
      (fun i xs => i.f = c ∧ ∃ k, i.iter = ⟨s,k⟩ ∧ xs = s.val.drop k) where
  stop := by
    rintro ⟨it,f⟩ o j ⟨rfl,k,is_,none_⟩ run
    cases is_
    obtain ⟨⟨x,i⟩,first,run⟩ := bound run
    obtain rfl := ended (by simpa using none_.symm) first
    cases ok_inj run; rfl
  step := by
    rintro ⟨it,f⟩ x xs o j ⟨rfl,k,is_,rest⟩ run
    cases is_
    obtain ⟨inside,rfl,rfl⟩ := more rest
    obtain ⟨⟨x,i⟩,first,run⟩ := bound run
    obtain ⟨rfl,rfl⟩ := following inside first
    obtain ⟨⟨b,d⟩,called,run⟩ := bound run
    cases ok_inj run
    cases same called
    exact ⟨b,rfl,called,rfl,k+1,rfl,rfl⟩

/-- The same for the items with their numbers. -/
theorem Yields.numbered {A B : Type} {C : Type u} (fn : core.ops.function.FnMut C (Std.Usize × A) B) (c : C)
    (same : ∀ {a b d}, fn.call_mut c a = ok (b,d) → d = c) (s : Slice A) :
    Yields (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter A)) fn).next
      (fun (a : A × Nat) b => ∃ n : Std.Usize, n.val = a.2 ∧ fn.call_mut c (n,a.1) = ok (b,c))
      (fun i xs => i.f = c ∧ ∃ k, i.iter.iter = ⟨s,k⟩ ∧ i.iter.count.val = k ∧ xs = s.val.zipIdx.drop k) where
  stop := by
    rintro ⟨⟨it,n⟩,f⟩ o j ⟨rfl,k,is_,_,none_⟩ run
    cases is_
    obtain ⟨⟨x,i⟩,first,run⟩ := bound run
    obtain ⟨⟨y,i'⟩,next,first⟩ := bound first
    obtain rfl := ended (by simpa using none_.symm) next
    cases ok_inj first
    cases ok_inj run; rfl
  step := by
    rintro ⟨⟨it,n⟩,f⟩ x xs o j ⟨rfl,k,is_,isn,rest⟩ run
    cases is_
    obtain ⟨inside,rfl,rfl⟩ := more rest
    have inside : k < s.val.length := by simpa using inside
    obtain ⟨⟨x,i⟩,first,run⟩ := bound run
    obtain ⟨⟨y,i'⟩,next,first⟩ := bound first
    obtain ⟨rfl,rfl⟩ := following inside next
    obtain ⟨m,sum,first⟩ := bound first
    cases ok_inj first
    obtain ⟨⟨b,d⟩,called,run⟩ := bound run
    cases ok_inj run
    cases same called
    have ism : m.val = k+1 := by
      have cap : s.val.length ≤ Std.Usize.max := s.property
      obtain ⟨z,add,_,is⟩ := Straight.plusSize n 1#usize (by have isn : n.val = k := isn; change n.val+1 ≤ _; omega)
      cases ok_inj (sum.symm.trans add)
      rw [is,← isn]; rfl
    exact ⟨b,rfl,⟨n,by simpa using isn,by simpa using called⟩,rfl,k+1,rfl,ism,rfl⟩

/-- And it does yield them if the closure returns. -/
theorem numbered_runs {A B : Type} {C : Type u} (fn : core.ops.function.FnMut C (Std.Usize × A) B) (c : C) (s : Slice A) {i xs}
    (ahead : i.f = c ∧ ∃ k, i.iter.iter = ⟨s,k⟩ ∧ i.iter.count.val = k ∧ xs = s.val.zipIdx.drop k) :
    match xs with
    | [] => ∃ j, (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter A)) fn).next i = ok (none,j)
    | x::xs => ∀ b, (∀ n : Std.Usize, n.val = x.2 → fn.call_mut c (n,x.1) = ok (b,c)) → ∃ j,
        (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter A)) fn).next i = ok (some b,j) ∧
        j.f = c ∧ ∃ k, j.iter.iter = ⟨s,k⟩ ∧ j.iter.count.val = k ∧ xs = s.val.zipIdx.drop k := by
  obtain ⟨⟨it,n⟩,f⟩ := i
  obtain ⟨rfl,k,is_,isn,rest⟩ := ahead
  cases is_
  cases xs with
  | nil =>
    have last : ¬ k < s.val.length := by simpa using rest.symm
    exact ⟨_,by simp [core.iter.adapters.map.Map.next,core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,last]; rfl⟩
  | cons x xs =>
    intro b called
    obtain ⟨inside,rfl,rfl⟩ := more rest
    have inside : k < s.val.length := by simpa using inside
    have cap : s.val.length ≤ Std.Usize.max := s.property
    obtain ⟨z,add,_,is⟩ := Straight.plusSize n 1#usize (by have isn : n.val = k := isn; change n.val+1 ≤ _; omega)
    have called := called n (by simpa using isn)
    simp only [List.getElem_zipIdx] at called
    refine ⟨⟨⟨⟨s,k+1⟩,z⟩,f⟩,?_,rfl,k+1,rfl,by rw [is,← isn]; rfl,rfl⟩
    have first : core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ = ok (some s.val[k],⟨s,k+1⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (by simpa using inside)]
      rfl
    have second : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter A) ⟨⟨s,k⟩,n⟩ =
        ok (some (n,s.val[k]),⟨⟨s,k+1⟩,z⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      simp [first,add]
    change core.iter.adapters.map.Map.next _ _ _ = _
    unfold core.iter.adapters.map.Map.next
    dsimp only
    rw [second]
    refine (bind_ok _ _).trans ?_
    change Std.bind (fn.call_mut f (n,s.val[k])) _ = _
    rw [called]
    exact bind_ok _ _

/-- An iterator over a list, for examples. -/
def over {T : Type} : core.iter.traits.iterator.Iterator (List T) T where
  next l := ok (l.head?,l.tail)

theorem Yields.listed {T : Type} : Yields (over (T := T)).next Eq (fun i xs => i = xs) where
  stop := by rintro _ o j rfl run; cases ok_inj run; rfl
  step := by rintro _ x xs o j rfl run; cases ok_inj run; exact ⟨x,rfl,rfl,rfl⟩

end RangeStores
