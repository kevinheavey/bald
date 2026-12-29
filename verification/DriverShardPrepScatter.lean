import Std

/-! Projections of the offsets and sorted occurrence array returned by
resolve_phase1. The two pointwise laws are the prefix counts and the
per-write position of bald_resolve_names.scattered. -/
namespace LinkReference.Equivalence.DriverShardPrep

structure Scatter where
  offset : Nat → Nat
  symbol : Nat → Option Nat

def Scatter.slice (out : Scatter) (s : Nat) :=
  (List.range' (out.offset s) (out.offset (s+1) - out.offset s)).map out.symbol

structure Writes (out : Scatter) (first : Nat) (routes : List Nat) : Prop where
  count : ∀ s, s < 16 →
    out.offset (s+1) = out.offset s + (routes.filter (· == s)).length
  put : ∀ i s, routes[i]? = some s →
    out.symbol (out.offset s + ((routes.take i).filter (· == s)).length) = some (first+i)

def bucket (s first : Nat) : List Nat → List (Option Nat)
  | [] => []
  | t::ts => (if t = s then [some first] else []) ++ bucket s (first+1) ts

private theorem interval (sym : Nat → Option Nat) (s first start : Nat) (ts : List Nat)
    (put : ∀ i, ts[i]? = some s →
      sym (start + ((ts.take i).filter (· == s)).length) = some (first+i)) :
    (List.range' start (ts.filter (· == s)).length).map sym = bucket s first ts := by
  induction ts generalizing first start with
  | nil => simp [bucket]
  | cons t ts ih =>
    by_cases eq : t = s
    · subst t
      have head : sym start = some first := by simpa using put 0 rfl
      have tail := ih (first+1) (start+1) (by
        intro i h
        have step := put (i+1) h
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step)
      simp [bucket,List.range'_succ,head,tail]
    · have tail := ih (first+1) start (by
        intro i h
        have step := put (i+1) h
        simpa [eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step)
      simp [bucket,eq,tail]

theorem Writes.exactSlice {out : Scatter} {first : Nat} {routes : List Nat}
    (w : Writes out first routes) (s : Nat) (hs : s < 16) :
    out.slice s = bucket s first routes := by
  rw [Scatter.slice,w.count s hs,Nat.add_sub_cancel_left]
  exact interval _ _ _ _ _ fun i => w.put i s

#print axioms Writes.exactSlice
end LinkReference.Equivalence.DriverShardPrep
