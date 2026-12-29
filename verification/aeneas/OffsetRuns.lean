import RunPacking

/-! Laying things out one after another, each at the next multiple of its alignment, and the same in pieces that don't wait for each other.
After the first thing in a piece with the largest alignment there, distances don't depend on where the piece begins. -/
namespace OffsetRuns
open RunPacking (up up_spec)

/-- Room of `size` bytes at a multiple of `2^log`, and `pad` bytes free before it. -/
structure Piece where
  log : Nat
  pad : Nat
  size : Nat

/-- Where a piece goes if `e` is the end so far. -/
def Piece.at_ (n : Piece) (e : Nat) : Nat := up (2^n.log) (e+n.pad)

/-- The end after it. -/
def after (e : Nat) (n : Piece) : Nat := n.at_ e+n.size

/-- The end after all. -/
def stop (e : Nat) (ns : List Piece) : Nat := ns.foldl after e

/-- The offsets of all. -/
def offsets : Nat → List Piece → List Nat
  | _, [] => []
  | e, n::ns => n.at_ e :: offsets (after e n) ns

/-- At most how much one takes. -/
def Piece.most (n : Piece) : Nat := n.pad+2^n.log+n.size

def most (ns : List Piece) : Nat := (ns.map (·.most)).sum

theorem Piece.spec (n : Piece) (e : Nat) : e+n.pad ≤ n.at_ e ∧ 2^n.log ∣ n.at_ e ∧ n.at_ e < e+n.pad+2^n.log := by
  obtain ⟨a,b,c⟩ := up_spec (Nat.two_pow_pos n.log) (e+n.pad)
  exact ⟨a,Nat.dvd_of_mod_eq_zero b,c⟩

theorem after_most (n : Piece) (e : Nat) : e ≤ after e n ∧ after e n ≤ e+n.most := by
  obtain ⟨a,_,c⟩ := n.spec e
  unfold after Piece.most
  omega

theorem stop_most : ∀ (ns : List Piece) (e : Nat), e ≤ stop e ns ∧ stop e ns ≤ e+most ns
  | [], e => by simp [stop,most]
  | n::ns, e => by
    have a := after_most n e
    have b := stop_most ns (after e n)
    simp only [stop,most,List.foldl_cons,List.map_cons,List.sum_cons] at b ⊢
    omega

theorem most_append (xs ys : List Piece) : most (xs++ys) = most xs+most ys := by simp [most]
theorem stop_append (e : Nat) (xs ys : List Piece) : stop e (xs++ys) = stop (stop e xs) ys := by simp [stop]

theorem offsets_length : ∀ (ns : List Piece) (e : Nat), (offsets e ns).length = ns.length
  | [], _ => rfl
  | _::ns, _ => by simp [offsets,offsets_length ns]

theorem offsets_append : ∀ (xs ys : List Piece) (e : Nat), offsets e (xs++ys) = offsets e xs++offsets (stop e xs) ys
  | [], _, _ => rfl
  | x::xs, ys, e => by simp [offsets,stop,offsets_append xs ys]

/-- From a multiple of the alignment on, distances are the same as from zero. -/
theorem Piece.at_add (n : Piece) {b : Nat} (h : 2^n.log ∣ b) (e : Nat) : n.at_ (b+e) = b+n.at_ e := by
  obtain ⟨k,rfl⟩ := h
  have pos := Nat.two_pow_pos n.log
  unfold Piece.at_ up
  rw [show 2^n.log*k+e+n.pad+(2^n.log-1) = e+n.pad+(2^n.log-1)+2^n.log*k by omega,Nat.add_mul_div_left _ _ pos,Nat.add_mul,Nat.mul_comm k]
  omega

theorem stop_add : ∀ (ns : List Piece) {b : Nat}, (∀ n ∈ ns, 2^n.log ∣ b) → ∀ e, stop (b+e) ns = b+stop e ns
  | [], _, _, _ => rfl
  | n::ns, b, h, e => by
    have one : after (b+e) n = b+after e n := by unfold after; rw [n.at_add (h n (by simp))]; omega
    simp only [stop,List.foldl_cons,one]
    exact stop_add ns (fun m hm => h m (by simp [hm])) _

/-- **The end of a piece of the work,** from its first `i` pieces, the place of the one after them, and a length that was found without knowing where it is. -/
theorem stop_split {ns : List Piece} {i : Nat} (lt : i < ns.length) (strictest : ∀ n ∈ ns, n.log ≤ ns[i].log) (e : Nat) :
    stop e ns = ns[i].at_ (stop e (ns.take i))+stop ns[i].size (ns.drop (i+1)) := by
  have cut : ns = ns.take i++ns[i]::ns.drop (i+1) := by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have whole : stop e ns = stop (after (stop e (ns.take i)) ns[i]) (ns.drop (i+1)) := (congrArg (stop e) cut).trans (stop_append ..)
  rw [whole]
  unfold after
  refine stop_add _ (fun n hn => ?_) _
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (strictest n (List.mem_of_mem_drop hn))) (Piece.spec _ _).2.1

/-- What each piece of the work has to begin with. -/
def starts : Nat → List (List Piece) → List Nat
  | _, [] => []
  | e, ns::rest => e :: starts (stop e ns) rest

theorem starts_length : ∀ (l : List (List Piece)) (e : Nat), (starts e l).length = l.length
  | [], _ => rfl
  | _::l, _ => by simp [starts,starts_length l]

/-- **In pieces it is the same as in one go.** -/
theorem offsets_flatten : ∀ (l : List (List Piece)) (e : Nat),
    offsets e l.flatten = (List.zipWith offsets (starts e l) l).flatten
  | [], _ => rfl
  | ns::l, e => by simp [starts,offsets_append,offsets_flatten l (stop e ns)]

/-- The offsets are in order, apart and aligned. -/
theorem offsets_apart : ∀ (ns : List Piece) (e i : Nat) (h : i < ns.length), ∃ p, (offsets e ns)[i]? = some p ∧ e ≤ p ∧ 2^ns[i].log ∣ p ∧
    p+ns[i].size ≤ stop e ns ∧ ∀ j q, i < j → (offsets e ns)[j]? = some q → p+ns[i].size ≤ q
  | n::ns, e, 0, _ => by
    obtain ⟨a,b,_⟩ := n.spec e
    refine ⟨n.at_ e,rfl,by omega,b,(stop_most ns (after e n)).1,fun j q lt hq => ?_⟩
    obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    have hj : j < ns.length := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      simpa [offsets,offsets_length] using this
    obtain ⟨p,hp,le,_⟩ := offsets_apart ns (after e n) j hj
    simp only [offsets,List.getElem?_cons_succ] at hq
    cases hp.symm.trans hq
    exact le
  | n::ns, e, i+1, h => by
    obtain ⟨p,hp,le,d,s,rest⟩ := offsets_apart ns (after e n) i (by simpa using h)
    have := (after_most n e).1
    refine ⟨p,by simpa [offsets] using hp,by omega,by simpa using d,by simpa [stop] using s,fun j q lt hq => ?_⟩
    obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    simpa using rest j q (by omega) (by simpa [offsets] using hq)

/-- Neighbors are as close as the alignment of the second one allows. -/
theorem offsets_next : ∀ (ns : List Piece) (e i : Nat) (h : i+1 < ns.length) (p : Nat), (offsets e ns)[i]? = some p →
    (offsets e ns)[i+1]? = some (ns[i+1].at_ (p+ns[i].size))
  | n::m::ns, e, 0, _, p, hp => by
    simp only [offsets,List.getElem?_cons_zero,Option.some.injEq] at hp
    subst hp
    rfl
  | n::ns, e, i+1, h, p, hp => by
    simp only [offsets,List.getElem?_cons_succ] at hp ⊢
    simpa using offsets_next ns _ i (by simpa using h) p hp

#print axioms offsets_next
#print axioms stop_split
#print axioms offsets_flatten
#print axioms offsets_apart
end OffsetRuns
