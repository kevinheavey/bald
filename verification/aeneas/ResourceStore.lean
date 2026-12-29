import PeStore

/-! A file under construction. Some of its fields wait for a value that is known only later. `Grows` says that a step changes nothing but
such fields, and adds bytes at the end, so everything that is final stays true. -/
open Aeneas Aeneas.Std Result
namespace ResourceStore

/-- The little-endian number in `n` bytes at `k`. -/
def num (l : List Std.U8) (k n : Nat) : Nat := Stub.unsigned ((l.drop k).take n)

/-- What a field that waits is for: the entry of type `i`, of its name `j`, or of its language `k`, or the address of the data. -/
inductive Tag where
  | typ (i : Nat)
  | name (i j : Nat)
  | leaf (i j k : Nat)
  | data (i j k : Nat)
  deriving DecidableEq

/-- The bytes so far, and what each byte waits for. -/
structure State where
  out : List Std.U8
  own : Nat → Option Tag

/-- These bytes are at `p` for good. -/
structure Has (s : State) (p : Nat) (x : List Std.U8) : Prop where
  room : p+x.length ≤ s.out.length
  own : ∀ b, p ≤ b → b < p+x.length → s.own b = none
  same : ∀ i < x.length, s.out[p+i]? = x[i]?

/-- This number is at `p` for good. -/
def Holds (s : State) (p n v : Nat) : Prop := ∃ x, Has s p x ∧ x.length = n ∧ Stub.unsigned x = v

/-- The `n` bytes at `p` wait. -/
structure Waits (s : State) (p n : Nat) (t : Tag) : Prop where
  room : p+n ≤ s.out.length
  own : ∀ b, p ≤ b → b < p+n → s.own b = some t

structure Grows (T : Tag → Prop) (s s' : State) : Prop where
  longer : s.out.length ≤ s'.out.length
  keeps : ∀ b < s.out.length, (∀ t, s.own b = some t → ¬ T t) → s'.out[b]? = s.out[b]? ∧ s'.own b = s.own b

theorem Grows.refl (T : Tag → Prop) (s : State) : Grows T s s := ⟨Nat.le_refl _,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem Grows.trans {T U V : Tag → Prop} {a b c : State} (h : Grows T a b) (g : Grows U b c) (left : ∀ t, T t → V t) (right : ∀ t, U t → V t) :
    Grows V a c := by
  refine ⟨Nat.le_trans h.longer g.longer,fun i lt free => ?_⟩
  obtain ⟨o,w⟩ := h.keeps i lt fun t e m => free t e (left t m)
  obtain ⟨o',w'⟩ := g.keeps i (Nat.lt_of_lt_of_le lt h.longer) fun t e m => free t (w ▸ e) (right t m)
  exact ⟨o'.trans o,w'.trans w⟩

theorem Grows.mono {T U : Tag → Prop} {a b : State} (h : Grows T a b) (sub : ∀ t, T t → U t) : Grows U a b :=
  h.trans (.refl T b) sub sub

theorem Has.grow {T : Tag → Prop} {s s' : State} {p : Nat} {x : List Std.U8} (h : Has s p x) (g : Grows T s s') : Has s' p x := by
  have room := h.room
  refine ⟨Nat.le_trans room g.longer,fun b lo hi => ?_,fun i lt => ?_⟩
  · exact (g.keeps b (by omega) (by rw [h.own b lo hi]; simp)).2.trans (h.own b lo hi)
  · exact (g.keeps (p+i) (by omega) (by rw [h.own _ (by omega) (by omega)]; simp)).1.trans (h.same i lt)

theorem Holds.grow {T : Tag → Prop} {s s' : State} {p n v : Nat} (h : Holds s p n v) (g : Grows T s s') : Holds s' p n v :=
  let ⟨x,has,e⟩ := h
  ⟨x,has.grow g,e⟩

theorem Waits.grow {T : Tag → Prop} {s s' : State} {p n : Nat} {t : Tag} (h : Waits s p n t) (g : Grows T s s') (other : ¬ T t) : Waits s' p n t := by
  have room := h.room
  refine ⟨Nat.le_trans room g.longer,fun b lo hi => ?_⟩
  exact (g.keeps b (by omega) (by rw [h.own b lo hi]; rintro _ ⟨⟩; exact other)).2.trans (h.own b lo hi)

theorem Waits.part {s : State} {p n q m : Nat} {t : Tag} (h : Waits s p n t) (lo : p ≤ q) (hi : q+m ≤ p+n) : Waits s q m t :=
  ⟨Nat.le_trans hi h.room,fun b l r => h.own b (by omega) (by omega)⟩

theorem Has.list {s : State} {p : Nat} {x : List Std.U8} (h : Has s p x) : (s.out.drop p).take x.length = x := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_drop]
  split
  · exact h.same i (by assumption)
  · rw [List.getElem?_eq_none (by omega)]

theorem Holds.num {s : State} {p n v : Nat} (h : Holds s p n v) : num s.out p n = v := by
  obtain ⟨x,has,rfl,rfl⟩ := h
  unfold ResourceStore.num
  rw [has.list]

theorem Holds.room {s : State} {p n v : Nat} (h : Holds s p n v) : p+n ≤ s.out.length := by
  obtain ⟨x,has,rfl,_⟩ := h; exact has.room

/-- These bytes are at `p`, but whoever does `t` will change them. -/
structure Keeps (s : State) (p : Nat) (x : List Std.U8) (t : Tag) : Prop where
  waits : Waits s p x.length t
  same : ∀ i < x.length, s.out[p+i]? = x[i]?

theorem Keeps.grow {T : Tag → Prop} {s s' : State} {p : Nat} {x : List Std.U8} {t : Tag} (h : Keeps s p x t) (g : Grows T s s') (other : ¬ T t) : Keeps s' p x t := by
  have room := h.waits.room
  refine ⟨h.waits.grow g other,fun i lt => ?_⟩
  exact (g.keeps (p+i) (by omega) (by rw [h.waits.own _ (by omega) (by omega)]; rintro _ ⟨⟩; exact other)).1.trans (h.same i lt)

/-! ## Steps -/

/-- Bytes at the end. `own` says which of them wait, by their place in the file. -/
def State.add (s : State) (x : List Std.U8) (own : Nat → Option Tag) : State :=
  ⟨s.out ++ x,fun b => if b < s.out.length then s.own b else own b⟩

theorem add_grows (s : State) (x : List Std.U8) (own : Nat → Option Tag) : Grows (fun _ => False) s (s.add x own) :=
  ⟨by simp [State.add],fun b lt _ => ⟨by simp [State.add,List.getElem?_append_left lt],by simp [State.add,lt]⟩⟩

theorem add_has {s : State} {x y : List Std.U8} {own : Nat → Option Tag} {k : Nat} (room : k+y.length ≤ x.length)
    (same : ∀ i < y.length, x[k+i]? = y[i]?) (free : ∀ b, s.out.length+k ≤ b → b < s.out.length+k+y.length → own b = none) :
    Has (s.add x own) (s.out.length+k) y := by
  refine ⟨by simp [State.add]; omega,fun b lo hi => ?_,fun i lt => ?_⟩
  · simp only [State.add]; rw [ite_eq_right (by omega)]; exact free b lo hi
  · simp only [State.add]
    rw [List.getElem?_append_right (by omega),← same i lt]
    congr 1; omega

theorem add_waits {s : State} {x : List Std.U8} {own : Nat → Option Tag} {k n : Nat} {t : Tag} (room : k+n ≤ x.length)
    (waits : ∀ b, s.out.length+k ≤ b → b < s.out.length+k+n → own b = some t) : Waits (s.add x own) (s.out.length+k) n t := by
  refine ⟨by simp [State.add]; omega,fun b lo hi => ?_⟩
  simp only [State.add]; rw [ite_eq_right (by omega)]; exact waits b lo hi

/-- Bytes for a field, which then waits for `new`. -/
def State.put (s : State) (p : Nat) (x : List Std.U8) (new : Option Tag) : State :=
  ⟨PeStore.store s.out p x,fun b => if p ≤ b ∧ b < p+x.length then new else s.own b⟩

theorem put_grows {s : State} {p : Nat} {x : List Std.U8} {t : Tag} (h : Waits s p x.length t) (new : Option Tag) :
    Grows (· = t) s (s.put p x new) := by
  refine ⟨by simp only [State.put]; rw [PeStore.store_length h.room],fun b lt free => ?_⟩
  have out : ¬ (p ≤ b ∧ b < p+x.length) := fun ⟨lo,hi⟩ => free t (h.own b lo hi) rfl
  exact ⟨by simp only [State.put]; rw [PeStore.store_get h.room,ite_eq_right out],by simp only [State.put]; rw [ite_eq_right out]⟩

theorem put_has {s : State} {p : Nat} {x : List Std.U8} {t : Tag} (h : Waits s p x.length t) : Has (s.put p x none) p x := by
  refine ⟨by simp only [State.put]; rw [PeStore.store_length h.room]; exact h.room,fun b lo hi => ?_,fun i lt => ?_⟩
  · simp only [State.put]; rw [ite_eq_left ⟨lo,hi⟩]
  · simp only [State.put]; rw [PeStore.store_get h.room,ite_eq_left (by omega)]; congr 1; omega

theorem put_waits {s : State} {p : Nat} {x : List Std.U8} {t u : Tag} (h : Waits s p x.length t) : Waits (s.put p x (some u)) p x.length u := by
  refine ⟨by simp only [State.put]; rw [PeStore.store_length h.room]; exact h.room,fun b lo hi => ?_⟩
  simp only [State.put]; rw [ite_eq_left ⟨lo,hi⟩]

theorem put_keeps {s : State} {p : Nat} {x : List Std.U8} {t u : Tag} (h : Waits s p x.length t) : Keeps (s.put p x (some u)) p x u := by
  refine ⟨put_waits h,fun i lt => ?_⟩
  simp only [State.put]; rw [PeStore.store_get h.room,ite_eq_left (by omega)]; congr 1; omega

/-- The rest of a field stays as it was. -/
theorem put_beside {s : State} {p q n : Nat} {x : List Std.U8} {t : Tag} {new : Option Tag} (h : Waits s p x.length t) (w : Waits s q n t)
    (apart : q+n ≤ p ∨ p+x.length ≤ q) : Waits (s.put p x new) q n t := by
  refine ⟨by simp only [State.put]; rw [PeStore.store_length h.room]; exact w.room,fun b lo hi => ?_⟩
  simp only [State.put]; rw [ite_eq_right (by omega)]; exact w.own b lo hi

end ResourceStore
