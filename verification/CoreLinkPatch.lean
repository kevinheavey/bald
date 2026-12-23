import CoreLink

/-! Write into contents that already have their size, and say which bytes
that leaves alone. -/
namespace CoreLink.Patch

/-- How a relocated value has to fit into its field. -/
inductive Fit where
  /-- Only the low bits count. -/
  | wrap
  | signed
  | unsigned
  /-- Either reading will do. -/
  | either
  deriving DecidableEq, Repr, Inhabited

/-- Whether a field of `bits` bits can hold the value. -/
def Fit.within (f : Fit) (bits : Nat) (v : Int) : Bool :=
  let n : Int := 2^bits
  match f with
  | .wrap => true
  | .signed => decide (-n ≤ 2*v ∧ 2*v < n)
  | .unsigned => decide (0 ≤ v ∧ v < n)
  | .either => decide (-n ≤ 2*v ∧ v < n)

/-- The same for `width` bytes. -/
def Fit.holds (f : Fit) (width : Nat) (v : Int) : Bool := f.within (8*width) v

/-- The unsigned contents of a field of `width` bytes. -/
def word (width : Nat) (v : Int) : Nat := (v % ((2^(8*width) : Nat) : Int)).toNat

/-- Sign extending the stored word gives back the value, whenever the range
check passed. -/
theorem signed_exact {width : Nat} {v : Int} (fits : Fit.signed.holds width v = true) :
    (if 2 * (word width v : Int) < (2^(8*width) : Nat) then (word width v : Int)
      else (word width v : Int) - (2^(8*width) : Nat)) = v := by
  simp only [Fit.holds,Fit.within,decide_eq_true_eq] at fits
  unfold word
  have cast : ((2:Int)^(8*width)) = ((2^(8*width) : Nat) : Int) := by simp
  rw [cast] at fits
  have pos : (0:Int) < ((2^(8*width) : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  generalize ((2^(8*width) : Nat) : Int) = n at *
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  by_cases h : 0 ≤ v
  · rw [Int.emod_eq_of_lt h (by omega)]
    split <;> omega
  · have e : v % n = v+n := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e]
    split <;> omega

/-- Replace the bytes from `p` on. They must all exist. -/
def put (b : ByteArray) (p : Nat) (data : ByteArray) : Result ByteArray :=
  if p+data.size ≤ b.size then .ok (data.copySlice 0 b p data.size)
  else .error s!"write past the end at {p}"

private theorem get_outside {a d z : ByteArray} {p j : Nat} (le : a.size = p) (out : j < p ∨ p+d.size ≤ j) :
    (a++d++z).data[j]? = if j < p then a.data[j]? else z.data[j-(p+d.size)]? := by
  have sa : a.data.size = p := le
  have sd : d.data.size = d.size := rfl
  simp only [ByteArray.data_append,Array.getElem?_append,Array.size_append,sa,sd]
  rcases out with h | h
  · rw [ite_eq_left (by omega),ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- The data is where it was put, and every other byte is as before. -/
theorem put_exact {b c data : ByteArray} {p : Nat} (ok : put b p data = .ok c) :
    c.size = b.size ∧ p+data.size ≤ b.size ∧ c.extract p (p+data.size) = data ∧
      ∀ j, j < p ∨ p+data.size ≤ j → c.data[j]? = b.data[j]? := by
  unfold put at ok
  split at ok
  · rename_i fits
    have head : (b.extract 0 p).size = p := by simp only [ByteArray.size_extract]; omega
    have eq : c = b.extract 0 p ++ data ++ b.extract (p+data.size) b.size := by
      cases ok
      rw [ByteArray.copySlice_eq_append]
      have : min data.size (data.data.size-0) = data.size := by show min data.size (data.size-0) = _; omega
      rw [this,Nat.zero_add,ByteArray.extract_zero_size]
      rfl
    subst eq
    refine ⟨by simp only [ByteArray.size_append,ByteArray.size_extract]; omega,fits,?_,fun j out => ?_⟩
    · apply ByteArray.ext
      apply Array.ext_getElem?
      intro i
      have sa : (b.data.extract 0 p).size = p := by rw [← ByteArray.data_extract]; exact head
      have sd : data.data.size = data.size := rfl
      simp only [ByteArray.data_extract,Array.getElem?_extract,ByteArray.data_append,Array.getElem?_append,
        Array.size_append,sd,sa]
      by_cases h : i < data.size
      · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
        congr 1; omega
      · rw [ite_eq_right (by omega)]
        exact (Array.getElem?_eq_none (by omega)).symm
    · rw [get_outside head out]
      have sb : b.data.size = b.size := rfl
      split <;> simp only [ByteArray.data_extract,Array.getElem?_extract,sb]
      · rw [ite_eq_left (by omega)]; congr 1; omega
      · by_cases h : j < b.size
        · rw [ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right (by omega)]
          exact (Array.getElem?_eq_none (by omega)).symm
  · cases ok

/-- Put several pieces in their places. -/
def puts (b : ByteArray) (pieces : List (Nat × ByteArray)) : Result ByteArray :=
  pieces.foldlM (fun b (p,data) => put b p data) b

/-- Pieces that do not overlap all arrive, and the bytes between them stay. -/
theorem puts_exact {b c : ByteArray} {pieces : List (Nat × ByteArray)} (ok : puts b pieces = .ok c)
    (apart : pieces.Pairwise fun x y => x.1+x.2.size ≤ y.1 ∨ y.1+y.2.size ≤ x.1) :
    c.size = b.size ∧ (∀ x ∈ pieces, x.1+x.2.size ≤ b.size ∧ c.extract x.1 (x.1+x.2.size) = x.2) ∧
      ∀ j, (∀ x ∈ pieces, j < x.1 ∨ x.1+x.2.size ≤ j) → c.data[j]? = b.data[j]? := by
  induction pieces generalizing b with
  | nil => cases ok; exact ⟨rfl,by simp,fun _ _ => rfl⟩
  | cons x rest ih =>
    simp only [puts,List.foldlM_cons,bind_ok] at ok
    obtain ⟨d,one,ok⟩ := ok
    obtain ⟨far,apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨size,fits,here,out⟩ := put_exact one
    obtain ⟨size',all,out'⟩ := ih ok apart
    refine ⟨size'.trans size,fun y hy => ?_,fun j h => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨fits,?_⟩
        suffices same : c.extract y.1 (y.1+y.2.size) = d.extract y.1 (y.1+y.2.size) from same.trans here
        apply ByteArray.ext
        apply Array.ext_getElem?
        intro i
        have sc : c.data.size = b.size := size'.trans size
        have sd : d.data.size = b.size := size
        simp only [ByteArray.data_extract,Array.getElem?_extract,sc,sd]
        split
        · exact out' _ fun z hz => by have := far z hz; omega
        · rfl
      · exact ⟨size ▸ (all y hy).1,(all y hy).2⟩
    · rw [out' j fun y hy => h y (List.mem_cons_of_mem _ hy)]
      exact out j (h x List.mem_cons_self)

/-- Clear the given spans, to compare what lies between them. -/
def wipe (b : ByteArray) (spans : List (Nat × Nat)) : ByteArray :=
  spans.foldl (fun b (p,n) => (List.range n).foldl (fun b i => b.set! (p+i) 0) b) b

private theorem get_set (d : ByteArray) (i j : Nat) (v : UInt8) (ne : i ≠ j) :
    (d.set! i v).data[j]? = d.data[j]? := by
  change (d.data.set! i v)[j]? = d.data[j]?
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]

private theorem wipe_one (is : List Nat) (d : ByteArray) (p j : Nat) (out : ∀ i ∈ is, p+i ≠ j) :
    (is.foldl (fun d i => d.set! (p+i) 0) d).data[j]? = d.data[j]? := by
  induction is generalizing d with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,ih _ fun n hn => out n (List.mem_cons_of_mem _ hn)]
    exact get_set _ _ _ _ (out i List.mem_cons_self)

theorem wipe_outside (spans : List (Nat × Nat)) (d : ByteArray) (j : Nat)
    (out : ∀ s ∈ spans, j < s.1 ∨ s.1+s.2 ≤ j) : (wipe d spans).data[j]? = d.data[j]? := by
  induction spans generalizing d with
  | nil => rfl
  | cons s rest ih =>
    unfold wipe at ih ⊢
    rw [List.foldl_cons,ih _ fun t ht => out t (List.mem_cons_of_mem _ ht)]
    apply wipe_one
    intro i hi e
    have := List.mem_range.mp hi
    have := out s List.mem_cons_self
    omega

end CoreLink.Patch
