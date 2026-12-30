import PeQueueNames
import ParLaws

/-! A table that is cut into pieces for several workers, and put together again. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_extract_queue
namespace PeLevelRust
open PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]

theorem flat_get {α : Type} {B : Nat} : ∀ (k : Nat) (ls : List (List α)) (l : List α), ls[k]? = some l → (∀ j, j < k → ∀ m, ls[j]? = some m → m.length = B) →
    ∀ i, i < l.length → ls.flatten[k*B+i]? = l[i]?
  | 0, m::ls, l, at_, _, i, lt => by
    simp at at_; subst at_
    rw [Nat.zero_mul,Nat.zero_add,List.flatten_cons,List.getElem?_append_left lt]
  | k+1, m::ls, l, at_, len, i, lt => by
    have size := len 0 (by omega) m rfl
    rw [List.flatten_cons,List.getElem?_append_right (by rw [size,Nat.succ_mul]; omega),size,show (k+1)*B+i-B = k*B+i by rw [Nat.succ_mul]; omega]
    exact flat_get k ls l (by simpa using at_) (fun j lt m at_ => len (j+1) (by omega) m (by simpa using at_)) i lt
  | 0, [], l, at_, _, _, _ => by simp at at_
  | k+1, [], l, at_, _, _, _ => by simp at at_

theorem chunks_put {α : Type} {i j : rayon.slice.chunks.ChunksMut α} {out : List (Slice α)} (put : bald_par.Lends.put i out = ok j) :
    out.map (·.val.length) = (bald_par.pieces i.size.val i.slice).map (·.val.length) ∧ j.slice.val = (out.map (·.val)).flatten := by
  simp only [bald_par.Lends.put] at put
  split at put
  · rename_i h
    cases same put
    exact ⟨h.1,Slice.from_val _ _⟩
  · simp at put

/-- A table in pieces, each with what a worker left in it. -/
structure Pieces {α : Type} (B : Nat) (before after : List α) (count : Nat) (out : Nat → List α) : Prop where
  same : after.length = before.length
  each : ∀ k, k < count → (out k).length = ((before.drop (k*B)).take B).length
  value : ∀ k i, k < count → i < (out k).length → after[k*B+i]? = (out k)[i]?

theorem pieces_back {α β : Type} {s s' : Slice α} {out : List β} {f : β → Slice α} {n : Std.Usize} {B : Nat} (n_ : n.val = B) {par}
    {j : rayon.slice.chunks.ChunksMut α} (put : bald_par.Lends.put (⟨par,s,n⟩ : rayon.slice.chunks.ChunksMut α) (out.map f) = ok j) (is : j.slice = s') :
    out.length = (s.val.length + B - 1) / B ∧ Pieces B s.val s'.val out.length fun k => (out[k]?.map fun x => (f x).val).getD [] := by
  subst is
  have same_ := ParLaws.chunks_mut_put put
  obtain ⟨lens,value⟩ := chunks_put put
  dsimp only at lens value same_
  rw [n_] at lens
  have len : out.length = (s.val.length + B - 1) / B := by
    have := congrArg List.length lens
    simpa [ParLaws.pieces_length] using this
  have one : ∀ k (lt : k < out.length), (f out[k]).val.length = ((s.val.drop (k*B)).take B).length := by
    intro k lt
    have lt' : k < (bald_par.pieces B s).length := by rw [ParLaws.pieces_length,← len]; exact lt
    have := congrArg (·[k]?) lens
    simp only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt',Option.map_some,Option.some.injEq] at this
    rw [this,ParLaws.pieces_get]
  refine ⟨len,same_,fun k lt => ?_,fun k i lt small => ?_⟩
  · rw [List.getElem?_eq_getElem lt]; exact one k lt
  · rw [value]
    rw [List.getElem?_eq_getElem lt] at small ⊢
    refine flat_get k _ _ (by simp [List.getElem?_eq_getElem lt]) (fun j less m at_ => ?_) i small
    have jl : j < out.length := by omega
    simp [List.getElem?_eq_getElem jl] at at_
    have : 0 < (f out[k]).val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) small
    rw [one k lt] at this
    rw [← at_,one j jl]
    simp only [List.length_take,List.length_drop] at this ⊢
    have : (j+1)*B ≤ k*B := Nat.mul_le_mul_right _ less
    rw [Nat.succ_mul] at this
    omega

end PeLevelRust
