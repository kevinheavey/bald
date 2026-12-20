import Aeneas
import Aeneas.Std.BTreeMapSpec

/-! A disjoint ordered index of nonempty half-open intervals. The
predecessor at the exclusive end detects every intersecting record. -/
open Aeneas Aeneas.Std Result alloc.collections.btree.map
namespace Wasm.Claim

abbrev Entry := Std.U64 × Std.U64
abbrev Rows := List Entry
abbrev Index := BTreeMap Std.U64 Std.U64 alloc.alloc.Global

def Gap (a b : Entry) := a.2.val ≤ b.1.val
def NonemptyRow (e : Entry) := e.1.val < e.2.val

structure Valid (m : Index) : Prop where
  positive : ∀ e ∈ m.entries, NonemptyRow e
  disjoint : m.entries.Pairwise Gap
  fresh : m.allocated = false → m.entries = []
  size : m.entries.length ≤ Std.Usize.max

def Clear (xs : Rows) (base stop : Nat) := ∀ e ∈ xs, e.2.val ≤ base ∨ stop ≤ e.1.val

def Before (prev : Option Std.U64) (base : Nat) := ∀ p ∈ prev, p.val ≤ base

def key (x : Std.U64) := x.val

theorem compares : Compares core.cmp.OrdU64 key := by
  intro a b
  rfl

theorem Valid.ordered {m : Index} (v : Valid m) : Ordered key m.entries := by
  apply v.disjoint.imp_of_mem
  exact fun {a b} ha _ ab => Nat.lt_of_lt_of_le (v.positive a ha) ab

theorem predecessor {m : Index} (v : Valid m) {stop : Std.U64}
    {l r : Rows} {h : Option Entry} (cut : Cut key stop m.entries l h r) (base : Nat) :
    Before (l.getLast?.map Prod.snd) base ↔ Clear m.entries base stop.val := by
  have inside (e : Entry) (mem : e ∈ l) : e ∈ m.entries := by
    rw [cut.join]
    simp [mem]
  constructor
  · intro ok e mem
    rw [cut.join,List.mem_append,List.mem_append] at mem
    rcases mem with (hl|hh)|hr
    · left
      obtain ⟨last,eq⟩ := Option.ne_none_iff_exists'.mp
        (show l.getLast? ≠ none by simpa using List.ne_nil_of_mem hl)
      have endAt := ok last.2 (by simp [eq])
      have pairs := v.disjoint
      rw [cut.join,List.pairwise_append,List.pairwise_append] at pairs
      have valid := v.positive last (inside last (List.mem_of_getLast? eq))
      obtain ⟨xs,join⟩ := List.getLast?_eq_some_iff.mp eq
      rw [join,List.mem_append,List.mem_singleton] at hl
      rcases hl with inXs|rfl
      · rw [join] at pairs
        have rel := (List.pairwise_append.mp pairs.1.1).2.2 e inXs last (by simp)
        exact Nat.le_trans rel (Nat.le_trans (Nat.le_of_lt valid) endAt)
      · exact endAt
    · right
      exact Nat.le_of_eq (cut.equal e (by simpa using hh)).symm
    · exact Or.inr (Nat.le_of_lt (cut.after e hr))
  · intro clear p hp
    obtain ⟨e,mem,rfl⟩ := Option.map_eq_some_iff.mp (show l.getLast?.map Prod.snd = some p from hp)
    have inL := List.mem_of_getLast? mem
    exact (clear e (inside e inL)).resolve_right (Nat.not_le.mpr (cut.before e inL))

#print axioms predecessor

end Wasm.Claim
