import IdentPair

open Aeneas Aeneas.Std Result ident
namespace Wasm.Identifier

abbrev Octets := List Std.U8

/-- One or two hex digits per output byte, paired from the left. -/
inductive Literal : Octets → Octets → Prop
  | empty : Literal [] []
  | last {x a} : nibble x = some a → Literal [x] [byteOf a]
  | cons {x y a b xs bs} :
      nibble x = some a → nibble y = some b → Literal xs bs →
      Literal (x::y::xs) (byteOf (16*a+b)::bs)

theorem width {xs bs : Octets} (h : Literal xs bs) :
    bs.length = (xs.length+1)/2 := by
  induction h with
  | empty => rfl
  | last => simp
  | cons _ _ _ ih => simp; omega

theorem atDigit {xs bs : Octets} (h : Literal xs bs) (i : Nat) (lt : i < xs.length) :
    ∃ n b, nibble xs[i] = some n ∧ bs[i/2]? = some b ∧
      (if i%2 = 0 then (if i+1 < xs.length then b.val/16 else b.val) else b.val%16) = n := by
  induction h generalizing i with
  | empty => simp at lt
  | @last x a hx =>
    simp at lt
    subst i
    refine ⟨a,byteOf a,hx,rfl,?_⟩
    simpa using byteVal a (lt_trans (valid hx) (by decide))
  | @cons x y a b xs bs hx hy rest ih =>
    have := valid hx
    have := valid hy
    have v := byteVal (16*a+b) (by omega)
    match i with
    | 0 =>
      refine ⟨a,_,hx,rfl,?_⟩
      simp [v]
      omega
    | 1 =>
      refine ⟨b,_,hy,rfl,?_⟩
      simp [v]
      omega
    | j+2 =>
      obtain ⟨n,c,d,atByte,out⟩ := ih j (by simpa using lt)
      refine ⟨n,c,d,?_,?_⟩
      · rw [show (j+2)/2 = j/2+1 by omega,List.getElem?_cons_succ,atByte]
      · simp only [List.length_cons,show (j+2)%2 = j%2 by omega,
          show j+2+1 < xs.length+1+1 ↔ j+1 < xs.length by omega]
        exact out

/-- The borrowed error slice contains the first invalid character and
starts at the preceding even position. It may be a singleton at EOF. -/
def FirstBad (xs pairBytes : Octets) :=
  ∃ i, i < xs.length ∧ (xs[i]?.bind nibble) = none ∧
    (∀ j, j < i → (xs[j]?.bind nibble).isSome) ∧
    pairBytes = (xs.drop (i/2*2)).take 2

theorem badHead (x : Std.U8) (xs : Octets) (bad : nibble x = none) :
    FirstBad (x::xs) ((x::xs).take 2) := by
  refine ⟨0,by simp,by simp [bad],by simp,rfl⟩

theorem badSecond (x y : Std.U8) (xs : Octets) (a : Nat) (hx : nibble x = some a)
    (bad : nibble y = none) : FirstBad (x::y::xs) [x,y] := by
  refine ⟨1,by simp,by simp [bad],?_,rfl⟩
  intro j h
  have : j = 0 := by omega
  simp [this,hx]

theorem later {x y a b xs bs} (hx : nibble x = some a) (hy : nibble y = some b)
    (bad : FirstBad xs bs) : FirstBad (x::y::xs) bs := by
  obtain ⟨i,lt,err,before,whereAt⟩ := bad
  refine ⟨i+2,by simpa,err,?_,?_⟩
  · intro j bound
    match j with
    | 0 => simp [hx]
    | 1 => simp [hy]
    | k+2 => exact before k (by omega)
  · rw [show (i+2)/2*2 = i/2*2+2 by omega]
    exact whereAt

#print axioms width
#print axioms atDigit
#print axioms later

end Wasm.Identifier
