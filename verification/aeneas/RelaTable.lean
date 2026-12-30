import LoopRounds
import StubBytes

/-! A table of relocations with addends in the bytes of a file, for x86-64, and the loops that write one. Nothing here is about a translation: `file` gives the bytes of whatever a loop
writes to, and the loop gets its items from any iterator. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator)
namespace RelaTable

/-- The number in the eight bytes from `p`. -/
def word (l : List Std.U8) (p : Nat) : Nat := Stub.unsigned (Stub.field l p 8)

theorem word_same {a b : List Std.U8} {p q : Nat} (h : ∀ j < 8, a[p+j]? = b[q+j]?) : word a p = word b q := by
  have : Stub.field a p 8 = Stub.field b q 8 := by
    apply List.ext_getElem?
    intro j
    simp only [Stub.field,List.getElem?_take,List.getElem?_drop]
    split
    · exact h j ‹_›
    · rfl
  rw [word,word,this]

/-- The bytes from `p` to `p+n` are `b`, and no other byte differs. -/
structure Stored (old new : List Std.U8) (p : Nat) (b : List Std.U8) : Prop where
  long : new.length = old.length
  own : ∀ j < b.length, new[p+j]? = b[j]?
  rest : ∀ j, j < p ∨ p+b.length ≤ j → new[j]? = old[j]?

/-- What `LeFields.store` leaves. -/
theorem stored {old new b : List Std.U8} {p : Nat} (is : new = old.setSlice! p b) (room : p+b.length ≤ old.length) : Stored old new p b := by
  have split : new = old.take p ++ b ++ old.drop (p+b.length) := by
    have fits : min b.length (old.length-p) = b.length := by omega
    rw [is]
    simp only [List.setSlice!,fits]
    rw [List.take_of_length_le (l := b) (by omega)]
  have first : (old.take p).length = p := by simp; omega
  refine ⟨by rw [is]; simp,fun j lt => ?_,fun j far => ?_⟩
  · rw [split,List.append_assoc,List.getElem?_append_right (by omega),first,Nat.add_sub_cancel_left,List.getElem?_append_left lt]
  · rw [split]
    rcases far with low | high
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

/-- One relocation: its place, its type, the row of its symbol and its addend. -/
structure Row where
  site : Nat
  kind : Nat
  symbol : Nat
  addend : Nat
  deriving DecidableEq

/-- The three numbers of a relocation from `p` on. -/
def At (l : List Std.U8) (p : Nat) (r : Row) : Prop := word l p = r.site ∧ word l (p+8) = r.symbol*2^32+r.kind ∧ word l (p+16) = r.addend

/-- The bytes from `p` on are the relocations `rs`, and no other byte differs. -/
structure Holds (old new : List Std.U8) (p : Nat) (rs : List Row) : Prop where
  long : new.length = old.length
  rest : ∀ j, j < p ∨ p+24*rs.length ≤ j → new[j]? = old[j]?
  row : ∀ k r, rs[k]? = some r → At new (p+24*k) r

theorem Holds.nil (l : List Std.U8) (p : Nat) : Holds l l p [] := ⟨rfl,fun _ _ => rfl,fun _ _ no => by simp at no⟩

theorem Holds.append {a b c : List Std.U8} {p : Nat} {xs ys : List Row} (h : Holds a b p xs) (h' : Holds b c (p+24*xs.length) ys) : Holds a c p (xs++ys) := by
  refine ⟨h'.long.trans h.long,fun j far => ?_,fun k r at_ => ?_⟩
  · rw [List.length_append] at far
    rw [h'.rest j (by omega),h.rest j (by omega)]
  · by_cases lt : k < xs.length
    · rw [List.getElem?_append_left lt] at at_
      obtain ⟨x,y,z⟩ := h.row k r at_
      have same (q : Nat) (small : q+8 ≤ 24) : word c (p+24*k+q) = word b (p+24*k+q) := word_same fun t lt' => h'.rest _ (by omega)
      exact ⟨(same 0 (by decide)).trans x,(same 8 (by decide)).trans y,(same 16 (by decide)).trans z⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      have := h'.row _ r at_
      rwa [show p+24*xs.length+24*(k-xs.length) = p+24*k by omega] at this

/-- A relocation of 24 bytes. -/
theorem Holds.one {old new b : List Std.U8} {p : Nat} {row : Row} (stored : Stored old new p b) (long : b.length = 24) (site : word b 0 = row.site) (info : word b 8 = row.symbol*2^32+row.kind)
    (addend : word b 16 = row.addend) : Holds old new p [row] := by
  refine ⟨stored.long,fun j far => stored.rest j (by simpa [long] using far),fun k y at_y => ?_⟩
  obtain ⟨rfl,rfl⟩ : k = 0 ∧ y = row := by
    cases k with
    | zero => exact ⟨rfl,by simpa using at_y.symm⟩
    | succ k => simp at at_y
  have own (q : Nat) (small : q+8 ≤ 24) : word new (p+q) = word b q := word_same fun t lt => by
    rw [Nat.add_assoc,stored.own _ (by omega)]
  simp only [Nat.mul_zero,Nat.add_zero]
  exact ⟨by rw [show p = p+0 from rfl,own 0 (by decide),site],by rw [own 8 (by decide),info],by rw [own 16 (by decide),addend]⟩

/-- **A loop that writes for each item at most one relocation**, in order, up to the round without an item. -/
theorem loop_holds {I T β M : Type} {file : M → List Std.U8} {it : Iterator I T} {i : I} {xs : List T} (yields : it.Yields i xs) (row : T → Option Row) {body : I × M × Std.Usize → Result (ControlFlow (I × M × Std.Usize) β)}
    (more : ∀ x ∈ xs, ∀ i j out (at_ : Std.Usize), it.next i = ok (some x,j) → at_.val+24*(row x).toList.length ≤ (file out).length → ∃ mid next, body (i,out,at_) = ok (.cont (j,mid,next)) ∧
      next.val = at_.val+24*(row x).toList.length ∧ Holds (file out) (file mid) at_.val (row x).toList) :
    ∀ out (at_ : Std.Usize), at_.val+24*(xs.filterMap row).length ≤ (file out).length → ∃ k l out' next, it.next k = ok (none,l) ∧ loop body (i,out,at_) = loop body (k,out',next) ∧
      next.val = at_.val+24*(xs.filterMap row).length ∧ Holds (file out) (file out') at_.val (xs.filterMap row) := by
  induction yields with
  | @nil s t stop => exact fun out at_ _ => ⟨s,t,out,at_,stop,rfl,rfl,.nil _ _⟩
  | @cons s t x xs step _ ih =>
    intro out at_ room
    have split : (x :: xs).filterMap row = (row x).toList ++ xs.filterMap row := by cases h : row x <;> simp [h]
    rw [split] at room ⊢
    rw [List.length_append] at room ⊢
    obtain ⟨mid,n,run,vn,one⟩ := more x List.mem_cons_self s t out at_ step (by omega)
    obtain ⟨k,l,out',next,stop,rest,end_,held⟩ := ih (fun y mem => more y (List.mem_cons_of_mem _ mem)) mid n (by rw [one.long]; omega)
    exact ⟨k,l,out',next,stop,(LoopRounds.more run).trans rest,by omega,one.append (vn ▸ held)⟩

/-- A computation that has written the relocations `rs` from `p` on, for a file that was `old`. `finish` is what it returns. -/
def Ends {β M : Type} (file : M → List Std.U8) (m : Result β) (finish : M → Std.Usize → β) (old : List Std.U8) (p : Nat) (rs : List Row) : Prop :=
  ∃ out next, m = ok (finish out next) ∧ next.val = p+24*rs.length ∧ Holds old (file out) p rs

/-- A step after which more is written. -/
theorem Ends.bind {α β M : Type} {file : M → List Std.U8} {m : Result α} {first : M → Std.Usize → α} {old : List Std.U8} {p : Nat} {xs rs : List Row} {f : α → Result β} {finish : M → Std.Usize → β}
    (h : Ends file m first old p xs) (after : ∀ out next, next.val = p+24*xs.length → Holds old (file out) p xs → Ends file (f (first out next)) finish old p rs) : Ends file (Std.bind m f) finish old p rs := by
  obtain ⟨out,next,rfl,end_,held⟩ := h
  rw [bind_ok]
  exact after out next end_ held

/-- `loop_holds` for a loop after the relocations `ds`. What is left is the round without an item, which can go on with other loops. -/
theorem Ends.loop {I T β M : Type} {file : M → List Std.U8} {it : Iterator I T} {i : I} {xs : List T} (yields : it.Yields i xs) (row : T → Option Row) {body : I × M × Std.Usize → Result (ControlFlow (I × M × Std.Usize) β)}
    {finish : M → Std.Usize → β} {old : List Std.U8} {p : Nat} {ds rs : List Row} {out : M} {at_ : Std.Usize} (here : at_.val = p+24*ds.length) (held : Holds old (file out) p ds)
    (room : p+24*(ds++xs.filterMap row).length ≤ old.length)
    (more : ∀ x ∈ xs, ∀ i j out (at_ : Std.Usize), it.next i = ok (some x,j) → at_.val+24*(row x).toList.length ≤ (file out).length → ∃ mid next, body (i,out,at_) = ok (.cont (j,mid,next)) ∧
      next.val = at_.val+24*(row x).toList.length ∧ Holds (file out) (file mid) at_.val (row x).toList)
    (last : ∀ k l out (at_ : Std.Usize), it.next k = ok (none,l) → at_.val = p+24*(ds++xs.filterMap row).length → Holds old (file out) p (ds++xs.filterMap row) →
      Ends file (body (k,out,at_)) (fun out next => .done (finish out next)) old p rs) : Ends file (loop body (i,out,at_)) finish old p rs := by
  rw [List.length_append] at room
  obtain ⟨k,l,out',next,stop,run,end_,rest⟩ := loop_holds yields row more out at_ (by rw [held.long]; omega)
  obtain ⟨o,n,done,ends⟩ := last k l out' next stop (by rw [end_,List.length_append]; omega) (held.append (here ▸ rest))
  exact ⟨o,n,run.trans (LoopRounds.last done),ends⟩

#print axioms Ends.loop
end RelaTable
