import MachoLinkBaldPieces
import MachoLinkBaldStrings
import MachoLinkInPiece

/-! Which fields of a section are in a piece of the claim's. -/
namespace MachoLink.Bald
open CoreLink Read

/-- The field starts in the piece from `a` to `b`. -/
def starts (a b : Nat) (y : Fixup) : Bool := decide (a ≤ y.offset) && decide (y.offset < b)

/-- The field, counted from the start `a` of a piece. -/
def from_ (a : Nat) (y : Fixup) : Fixup := { y with offset := y.offset-a }

private def share (parts : Array (Nat × Nat)) (out : Array (Array Fixup)) (x : Fixup) : Result (Array (Array Fixup)) := do
  let k := lastBefore (parts[·]!.1) parts.size x.offset
  let (start,size) := parts[k]!
  require (start ≤ x.offset && x.offset+x.kind.width ≤ start+size) s!"relocated field at {x.offset} crosses atoms"
  return out.modify k (·.push { x with offset := x.offset-start })

private theorem shared {parts : Array (Nat × Nat)} {size : Nat} (tiles : Tiles size 0 parts.toList) : ∀ {l : List Fixup} {out out' : Array (Array Fixup)}, out.size = parts.size →
    (∀ y ∈ l, 0 < y.kind.width) → l.foldlM (share parts) out = .ok out' → out'.size = parts.size ∧ ∀ (k : Nat) (p : Nat × Nat), parts[k]? = some p →
      (out'[k]!).toList = (out[k]!).toList++(l.filter (starts p.1 (p.1+p.2))).map (from_ p.1) ∧ ∀ y ∈ l, starts p.1 (p.1+p.2) y = true → y.offset+y.kind.width ≤ p.1+p.2
  | [], out, out', size_, _, ok => by cases ok; exact ⟨size_,fun k p _ => ⟨by simp,by simp⟩⟩
  | x :: l, out, out', size_, wide, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    unfold share at one
    dsimp only at one
    obtain ⟨_,test,one⟩ := bind_ok.mp one
    have one := Except.ok.inj one
    subst one
    have test := require_ok.mp test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    have w := wide x (.head _)
    generalize lastBefore (parts[·]!.1) parts.size x.offset = n at more test
    have inside : n < parts.size := by
      apply Decidable.byContradiction
      intro out_
      have : parts[n]! = (0,0) := by rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_lt out_)]; rfl
      rw [this] at test
      simp only at test
      omega
    have here := Array.getElem?_eq_getElem inside
    have get : parts[n]! = parts[n] := by simp [getElem!_def,here]
    rw [get] at test more
    obtain ⟨sizes,all⟩ := shared tiles (by rw [Array.size_modify]; exact size_) (fun y mem => wide y (.tail _ mem)) more
    refine ⟨sizes,fun k p at_ => ?_⟩
    obtain ⟨is,fits⟩ := all k p at_
    have k_in : k < parts.size := (Array.getElem?_eq_some_iff.mp at_).1
    have which : starts p.1 (p.1+p.2) x = decide (n = k) := by
      unfold starts
      by_cases e : n = k
      · subst e
        cases Option.some.inj (here.symm.trans at_)
        simp only [decide_true,Bool.and_eq_true,decide_eq_true_eq]
        omega
      · have apart : p.1+p.2 ≤ parts[n].1 ∨ parts[n].1+parts[n].2 ≤ p.1 := by
          rcases Nat.lt_or_gt_of_ne e with lt | lt
          · exact .inr (tiles_order tiles lt (by simp) (by simpa using at_))
          · exact .inl (tiles_order tiles lt (by simpa using at_) (by simp))
        simp only [e,decide_false,Bool.and_eq_false_iff,decide_eq_false_iff_not]
        omega
    have made : (out.modify n (·.push { x with offset := x.offset-parts[n].1 }))[k]! = if n = k then (out[k]!).push (from_ p.1 x) else out[k]! := by
      simp only [getElem!_def,Array.getElem?_modify]
      by_cases e : n = k
      · subst e
        cases Option.some.inj (here.symm.trans at_)
        simp [Array.getElem?_eq_getElem (size_ ▸ inside),from_]
      · simp [e]
    rw [made] at is
    constructor
    · rw [is,List.filter_cons,which]
      by_cases e : n = k <;> simp [e]
    · intro y mem on
      cases mem with
      | head =>
        rw [which] at on
        have e : n = k := by simpa using on
        subst e
        cases Option.some.inj (here.symm.trans at_)
        exact test.2
      | tail _ mem => exact fits y mem on

/-- **The fields of an atom** are those of the section that start in it, and they end in it. -/
theorem atom_fixups {f : ObjectFile} {index : Nat} {s : Section} {rows : Array Nat} {atoms : Array Atom} (h : divide f index s rows = .ok atoms)
    (wide : ∀ y ∈ s.fixups.toList, 0 < y.kind.width) {k : Nat} {a : Atom} (at_ : atoms[k]? = some a) :
    a.fixups.toList = (s.fixups.toList.filter (starts a.start (a.start+a.size))).map (from_ a.start) ∧
      ∀ y ∈ s.fixups.toList, starts a.start (a.start+a.size) y = true → y.offset+y.kind.width ≤ a.start+a.size := by
  obtain ⟨cuts,_,h⟩ := bind_ok.mp h
  obtain ⟨fixups,share_,h⟩ := bind_ok.mp h
  cases h
  have tiles : Tiles s.size 0 ((pieces s.size 0 cuts).toArray).toList := pieces_tile _ (Nat.zero_le _)
  generalize (pieces s.size 0 cuts).toArray = parts at *
  have run : s.fixups.toList.foldlM (share parts) (.replicate parts.size #[]) = .ok fixups := by
    unfold shareFixups at share_
    rw [← Array.foldlM_toList] at share_
    exact share_
  obtain ⟨_,all⟩ := shared tiles (by simp) wide run
  rw [Array.getElem?_mapIdx] at at_
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨is,fits⟩ := all k p hp
  have k_in : k < parts.size := (Array.getElem?_eq_some_iff.mp hp).1
  refine ⟨is.trans ?_,fits⟩
  simp [k_in]

open MachoLink.InPlace (Want Shares piece moved)

/-- What puts the field `w` of a section into a piece as `v`. -/
structure Keeps (data : ByteArray) (k n : Nat) (w v : Want) : Prop where
  fits : ∀ o, v.out (piece data k n) = .ok o → match o with
    | .store ps => ∀ p ∈ ps, p.offset+p.width ≤ n
    | .pointer p => p.offset+8 ≤ n
  same : ∀ o, w.out data = .ok o → ∃ o', v.out (piece data k n) = .ok o' ∧ o = moved k o'

/-- **The fields of a section and of one piece**: `ws` are what a linker fills in for the fixups `ys` of the section, and `V` is what the claim wants of a piece's. -/
theorem shares_piece {data : ByteArray} {k n a b : Nat} {P : Want → Fixup → Prop} {V : Fixup × Nat → Want} : ∀ {ws : List Want} {ys : List Fixup}, Pairs P ws ys → ∀ (m : Nat),
    (∀ w y, y ∈ ys → P w y → starts a b y = false → ∀ j, w.touches j → ¬(k ≤ j ∧ j < k+n)) →
    (∀ (i : Nat) (y : Fixup), (ys.filter (starts a b))[i]? = some y → ∀ w, P w y → Keeps data k n w (V (from_ a y,m+i))) →
    Shares data k n ws ((((ys.filter (starts a b)).map (from_ a)).zipIdx m).map V)
  | [], _, .nil, _, _, _ => .nil
  | w :: ws, y :: ys, .cons here more, m, out, keeps => by
    cases on : starts a b y with
    | false =>
      rw [List.filter_cons,on]
      refine .skip (out w y (.head _) here on) (shares_piece more m (fun w y mem => out w y (.tail _ mem)) fun i y' at_ => keeps i y' ?_)
      rw [List.filter_cons,on]; exact at_
    | true =>
      rw [List.filter_cons,on] at keeps ⊢
      simp only [ite_true,List.map_cons,List.zipIdx_cons] at keeps ⊢
      obtain ⟨fits,same⟩ := keeps 0 y rfl w here
      refine .keep fits same (shares_piece more (m+1) (fun w y mem => out w y (.tail _ mem)) fun i y' at_ w' p => ?_)
      rw [show m+1+i = m+(i+1) by omega]
      exact keeps (i+1) y' at_ w' p

#print axioms atom_fixups
#print axioms shares_piece

end MachoLink.Bald
