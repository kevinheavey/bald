import RelrAuthGather
import RelrAuthBalance

/-! Re-evaluate the same data pair after moving the GOT by one slot.
A stable reservation permits a different bitmap. A smaller packed
count instead forces all three records back into RELA permanently. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth History

def location (moved : Bool) : Std.U64 := if moved then 4112#u64 else 4104#u64

def stream (moved d g : Bool) : List Std.U64 :=
  if d then if g then [4096#u64, if moved then 5#u64 else 3#u64] else [4096#u64]
  else if g then [location moved] else []

def Agrees (s : State) (moved : Bool) (v : Std.I64) (w : Std.U64)
    (u : Std.I64) (d g : Bool) : Prop :=
  planned s.fallback v w (location moved) u ⦃ result =>
    ∃ p, result = .Ok p ∧ p.packed = count d g ∧ p.words.val = stream moved d g ∧
      p.words.val.length * 8 = (bytes d g).val ⦄

private theorem sameWords {xs ys : List Std.U64}
    (eq : xs.map UScalar.val = ys.map UScalar.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons h t ih =>
    cases ys with
    | nil => simp at eq
    | cons h' t' =>
      simp only [List.map_cons, List.cons.injEq] at eq
      rw [UScalar.eq_of_val_eq eq.1, ih eq.2]

private theorem matchesStream (moved d g : Bool) :
    (selected d g (location moved)).length = (count d g).val ∧
    Relr.encode 8 (canonical (selected d g (location moved))) =
      (stream moved d g).map UScalar.val ∧
    (stream moved d g).length * 8 = (bytes d g).val := by
  cases moved <;> cases d <;> cases g <;> decide +kernel

theorem agreement (s : State) (moved : Bool) (v : Std.I64) (w : Std.U64)
    (u : Std.I64) :
    Agrees s moved v w u (!s.fallback && fits v) (!s.fallback && fits u) := by
  have even : (location moved).val % 2 = 0 := by cases moved <;> rfl
  apply WP.spec_mono (evaluated s.fallback v w (location moved) u even)
  rintro _ ⟨p,rfl,n,enc⟩
  obtain ⟨packed, words, size⟩ :=
    matchesStream moved (!s.fallback && fits v) (!s.fallback && fits u)
  have eq := sameWords (enc.trans words)
  exact ⟨p,rfl,UScalar.eq_of_val_eq (n.trans packed),eq,by rw [eq, size]⟩

def EqualLayout (v : Std.I64) (w : Std.U64) (u : Std.I64) (d g : Bool) : Prop :=
  Agrees start false v w u d g ∧
  start.next_hints 0#u64 (bytes d g) (count d g) = ok (hint d g, !(d || g)) ∧
  reserve (hint d g) = ok (pending d g) ∧
  (pending d g).active = ok (d || g) ∧
  (pending d g).fallback = false ∧
  Agrees (pending d g) true v w u d g ∧
  (pending d g).next_hints (bytes d g) (bytes d g) (count d g) = ok (hint d g, true) ∧
  Retained v w (location true) u (d || g) d g ∧
  (count d g).val = 2 * d.toNat + g.toNat ∧
  (bytes d g).val = (d.toNat + g.toNat) * 8

theorem relayout (v : Std.I64) (w : Std.U64) (u : Std.I64) :
    EqualLayout v w u (fits v) (fits u) := by
  obtain ⟨first,reserve',active,next⟩ := settle (fits v) (fits u)
  obtain ⟨_,packed,_,_,size⟩ := partitionSize (fits v) (fits u)
  refine ⟨?_,first,reserve',active,rfl,?_,next,?_,packed,size⟩
  · simpa [start] using agreement start false v w u
  · simpa [pending] using agreement (pending (fits v) (fits u)) true v w u
  · have h := retained v w (location true) u rfl (fits v || fits u)
    cases hd : fits v <;> cases hg : fits u <;> simpa [hd, hg] using h

theorem shrinkForcesRela (v outside : Std.I64) (w : Std.U64)
    (inside : fits v = true) (overflow : fits outside = false) :
    Agrees start false v w 0#i64 true true ∧
    start.next_hints 0#u64 16#u64 3#u64 = ok (hint true true, false) ∧
    reserve (hint true true) = ok (pending true true) ∧
    Agrees (pending true true) false outside w 0#i64 false true ∧
    (pending true true).next_hints 16#u64 8#u64 1#u64 = ok (dropped,false) ∧
    reserve dropped = ok fallback ∧ fallback.active = ok false ∧
    Agrees fallback false v w 0#i64 false false ∧
    fallback.next_hints 0#u64 0#u64 0#u64 = ok (dropped,true) ∧
    Retained v w (location false) 0#i64 false false false := by
  obtain ⟨first,reserve',_,_⟩ := settle true true
  obtain ⟨second,drop,off,last⟩ := shrink
  have zero : fits 0#i64 = true := by decide +kernel
  refine ⟨?_,first,reserve',?_,second,drop,off,?_,last,?_⟩
  · simpa [start, inside, zero] using agreement start false v w 0#i64
  · simpa [pending, overflow, zero] using agreement (pending true true) false outside w 0#i64
  · simpa [fallback] using agreement fallback false v w 0#i64
  · simpa using retained v w (location false) 0#i64 rfl false

#print axioms agreement
#print axioms relayout
#print axioms shrinkForcesRela
end Relr.Extracted.AuthSites
