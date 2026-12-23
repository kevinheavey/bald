import DynMerge
import DynPlace
import DynShardMir

/-! File-local parallel packing followed by ordered output chunk placement.
The base of a chunk is aligned for all its members, so a file starts another
chunk at each section stricter than the one that began the last. The result is
the same as placing one section after another. -/
namespace Relr.Dynamic.Shard
open Merge

abbrev Chunk := List Claim

def base (p : Nat) (xs : Chunk) := Place.Mir.up p (alignment xs)

def stop (inc : Bool) (p : Nat) (xs : Chunk) :=
  base p xs + size inc 0 xs

def lift (p : Nat) (s : Slot) : Slot := ⟨s.claim,p+s.start⟩

def chunkSlots (inc : Bool) (p : Nat) (xs : Chunk) :=
  (Merge.pack inc 0 xs).map (lift (base p xs))

def fits (inc : Bool) : Nat → List Chunk → Bool
  | p,[] => p < 2^64
  | p,x::xs =>
    valid inc 0 x && (Merge.pack inc 0 x).all (fun r => r.start < 2^32) &&
      stop inc p x < 2^64 && fits inc (stop inc p x) xs

def place (inc : Bool) : Nat → List Chunk → List Slot
  | _,[] => []
  | p,x::xs => chunkSlots inc p x ++ place inc (stop inc p x) xs

def last (inc : Bool) (p : Nat) (xs : List Chunk) := xs.foldl (stop inc) p

theorem boundary (p : Nat) (x : Chunk) :
    p ≤ base p x ∧ base p x % alignment x = 0 ∧
      ∀ q, p ≤ q → q % alignment x = 0 → base p x ≤ q :=
  Place.aligned p _ (((maximum x _).mp (Nat.le_refl _)).1)

theorem file {inc : Bool} {x : Chunk} (ok : valid inc 0 x) (p : Nat)
    (r : Slot) (hr : r ∈ chunkSlots inc p x) :
    p ≤ r.start ∧ r.start % r.claim.input.align = 0 ∧ r.start+r.claim.len ≤ stop inc p x := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have h := ((extent ok).2.2 _ hs).2.2
  have b := boundary p x
  refine ⟨Nat.le_trans b.1 (Nat.le_add_right _ _),rebasing ok b.2.1 hs,?_⟩
  simp only [lift,stop,Nat.add_assoc]
  exact Nat.add_le_add_left h _

def ordered (a b : Slot) := a.start+a.claim.len ≤ b.start

theorem file_order {inc : Bool} {x : Chunk} (ok : valid inc 0 x) (p : Nat) :
    (chunkSlots inc p x).Pairwise ordered := by
  apply List.pairwise_map.mpr
  apply (Merge.disjoint ok).imp
  intro a b h
  simp only [ordered,lift,Nat.add_assoc]
  exact Nat.add_le_add_left h _

theorem exact_order (inc : Bool) (p : Nat) (xs : List Chunk) :
    (place inc p xs).map Slot.claim = xs.flatten := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [place,List.map_append,ih]
    have h : (chunkSlots inc p x).map Slot.claim = x := by
      rw [chunkSlots,List.map_map]
      exact origins _ _ _
    rw [h]; rfl

theorem bounded {inc : Bool} {p : Nat} {xs : List Chunk} (ok : fits inc p xs) :
    p ≤ last inc p xs ∧ last inc p xs < 2^64 ∧
    (∀ r ∈ place inc p xs, p ≤ r.start ∧ r.start % r.claim.input.align = 0 ∧
      r.start+r.claim.len ≤ last inc p xs) ∧ (place inc p xs).Pairwise ordered := by
  induction xs generalizing p with
  | nil => simpa [place,last,fits] using ok
  | cons x xs ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hx,_⟩,_⟩,rest⟩ := ok
    obtain ⟨bound,top,each,ord⟩ := ih rest
    have le : p ≤ stop inc p x := Nat.le_trans (boundary p x).1 (Nat.le_add_right _ _)
    rw [place]
    refine ⟨Nat.le_trans le bound,top,?_,List.pairwise_append.mpr ⟨file_order hx p,ord,?_⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with a|a
      · obtain ⟨l,m,h⟩ := file hx _ _ a
        exact ⟨l,m,Nat.le_trans h bound⟩
      · exact ⟨Nat.le_trans le (each r a).1,(each r a).2⟩
    · intro a ha b hb
      exact Nat.le_trans (file hx _ _ ha).2.2 (each _ hb).1

theorem schedule {inc : Bool} {p : Nat} {xs : List Chunk} (ok : fits inc p xs)
    {writes : List Slot} (schedule : writes.Perm (place inc p xs)) :
    (writes.map Slot.claim).Perm xs.flatten ∧
    ∀ a ∈ writes, ∀ b ∈ writes, a ≠ b → ordered a b ∨ ordered b a := by
  refine ⟨by rw [← exact_order inc p xs]; exact schedule.map _,?_⟩
  intro a ha b hb ne
  have h := (bounded ok).2.2.2
  have helper (ys : List Slot) (hh : ys.Pairwise ordered) (aa : a ∈ ys) (bb : b ∈ ys) :
      ordered a b ∨ ordered b a := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      obtain ⟨hd,tl⟩ := List.pairwise_cons.mp hh
      rcases List.mem_cons.mp aa with ea|ha1 <;> rcases List.mem_cons.mp bb with eb|hb1
      · exact False.elim (ne (ea.trans eb.symm))
      · exact .inl (ea.symm ▸ hd _ hb1)
      · exact .inr (eb.symm ▸ hd _ ha1)
      · exact ih tl ha1 hb1
  exact helper _ h (schedule.mem_iff.mp ha) (schedule.mem_iff.mp hb)

/-- The rest of a run that began with alignment `a`, and the runs after it. -/
def split (a : Nat) : List Claim → Chunk × List Chunk
  | [] => ([],[])
  | x::xs =>
    if a < x.input.align then
      let r := split x.input.align xs
      ([],(x::r.1)::r.2)
    else
      let r := split a xs
      (x::r.1,r.2)

/-- One file's sections of a name, with a new run at each stricter section. -/
def runs : List Claim → List Chunk
  | [] => []
  | x::xs => let r := split x.input.align xs; (x::r.1)::r.2

private theorem split_exact (a : Nat) (xs : List Claim) :
    (split a xs).1 ++ (split a xs).2.flatten = xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [split]
    split <;> simp [ih]

theorem runs_exact (xs : List Claim) : (runs xs).flatten = xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [runs,split_exact]

private theorem least {p : Nat} {x : Claim} (pow : x.input.align = 2^x.input.align.log2)
    (width : p+(x.input.align-1) < 2^64) :
    p ≤ start p x ∧ start p x % x.input.align = 0 ∧
      ∀ q, p ≤ q → q % x.input.align = 0 → start p x ≤ q := by
  have h := TlsLayout.placement ⟨p,0,0,0,0,x.input.align⟩ (n := x.input.align.log2) pow width
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

private theorem head {inc : Bool} {p : Nat} {x : Claim} {xs : List Claim} (ok : valid inc p (x::xs)) :
    x.input.align = 2^x.input.align.log2 ∧ p+(x.input.align-1) < 2^64 ∧ valid inc (next inc p x) xs := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.2,ok.2⟩

private theorem start_shift {b q : Nat} {x : Claim} (pow : x.input.align = 2^x.input.align.log2)
    (width : b+q+(x.input.align-1) < 2^64) (al : x.input.align ∣ b) :
    start (b+q) x = b+start q x := by
  obtain ⟨l,m,f⟩ := least pow width
  obtain ⟨l',m',f'⟩ := least (p := q) pow (by omega)
  apply Nat.le_antisymm
  · exact f _ (by omega) (Nat.mod_eq_zero_of_dvd (Nat.dvd_add al (Nat.dvd_of_mod_eq_zero m')))
  · have h := f' (start (b+q) x-b) (by omega)
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero m) al))
    omega

/-- Packing from an aligned base is packing from zero and then moving. -/
private theorem shift {inc : Bool} {b : Nat} (xs : List Claim) {q : Nat} (ok : valid inc (b+q) xs)
    (al : ∀ x ∈ xs, x.input.align ∣ b) :
    (Merge.pack inc q xs).map (lift b) = Merge.pack inc (b+q) xs ∧
      b+size inc q xs = size inc (b+q) xs := by
  induction xs generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨pow,width,rest⟩ := head ok
    have s := start_shift pow width (al x (by simp))
    have n : next inc (b+q) x = b+next inc q x := by simp only [next,s,Rust.advance,Nat.add_assoc]
    rw [n] at rest
    obtain ⟨h,k⟩ := ih rest fun y m => al y (List.mem_cons_of_mem _ m)
    constructor
    · simp only [Merge.pack,List.map_cons,h,n,lift,s]
    · change b+size inc (next inc q x) xs = size inc (next inc (b+q) x) xs
      rw [k,n]

private theorem powers {inc : Bool} {p : Nat} {xs : List Claim} (ok : valid inc p xs) :
    ∀ x ∈ xs, x.input.align = 2^x.input.align.log2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨pow,_,rest⟩ := head ok
    exact List.forall_mem_cons.mpr ⟨pow,ih rest⟩

private theorem valid_append {inc : Bool} {p : Nat} {xs ys : List Claim} (ok : valid inc p (xs++ys)) :
    valid inc p xs ∧ valid inc (size inc p xs) ys := by
  induction xs generalizing p with
  | nil =>
    refine ⟨?_,ok⟩
    cases ys with
    | nil => exact ok
    | cons y ys => have h := (head ok).2.1; simp only [valid,decide_eq_true_eq]; omega
  | cons x xs ih =>
    simp only [List.cons_append,valid,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1,(ih ok.2).1⟩,(ih ok.2).2⟩

private theorem pack_append (inc : Bool) (p : Nat) (xs ys : List Claim) :
    Merge.pack inc p (xs++ys) = Merge.pack inc p xs ++ Merge.pack inc (size inc p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,Merge.pack,ih]; rfl

/-- A run whose first section is the strictest leaves no gap before it. -/
private theorem one {inc : Bool} {p : Nat} {x : Claim} {xs : List Claim} (ok : valid inc p (x::xs))
    (weaker : ∀ y ∈ xs, y.input.align ≤ x.input.align) :
    chunkSlots inc p (x::xs) = Merge.pack inc p (x::xs) ∧ stop inc p (x::xs) = size inc p (x::xs) := by
  obtain ⟨pow,width,rest⟩ := head ok
  have pos : 0 < x.input.align := by rw [pow]; exact Nat.two_pow_pos _
  have top : alignment (x::xs) = x.input.align := Nat.le_antisymm
    ((maximum _ _).mpr ⟨pos,List.forall_mem_cons.mpr ⟨Nat.le_refl _,weaker⟩⟩) (Nat.le_max_left _ _)
  obtain ⟨l,m,f⟩ := least pow width
  have at_ : base p (x::xs) = start p x := by
    have b := boundary p (x::xs)
    rw [top] at b
    exact Nat.le_antisymm (b.2.2 _ l m) (f _ b.1 b.2.1)
  have zero : start 0 x = 0 := Nat.le_zero.mp ((least (p := 0) pow (by omega)).2.2 0 (Nat.le_refl _) (Nat.zero_mod _))
  have all := powers ok
  have same : next inc p x = start p x+next inc 0 x := by
    simp only [next,zero,Rust.advance,Nat.zero_add]
  rw [same] at rest
  have h := shift xs rest fun y my => by
    have le := weaker y my
    rw [pow,all y (List.mem_cons_of_mem _ my)] at le
    refine Nat.dvd_trans ?_ (Nat.dvd_of_mod_eq_zero m)
    rw [pow,all y (List.mem_cons_of_mem _ my)]
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  constructor
  · simp only [chunkSlots,at_,Merge.pack,List.map_cons,lift,zero,h.1,same,Nat.add_zero]
  · change base p (x::xs)+size inc (next inc 0 x) xs = size inc (next inc p x) xs
    rw [at_,h.2,same]

private theorem flat_split {inc : Bool} (xs : List Claim) {p : Nat} {x : Claim} {ys : List Claim}
    (ok : valid inc p (x::ys++xs)) (weaker : ∀ y ∈ ys, y.input.align ≤ x.input.align) :
    let r := split x.input.align xs
    place inc p ((x::ys++r.1)::r.2) = Merge.pack inc p (x::ys++xs) ∧
      last inc p ((x::ys++r.1)::r.2) = size inc p (x::ys++xs) := by
  induction xs generalizing p x ys with
  | nil =>
    simp only [List.append_nil] at ok
    have h := one ok weaker
    simpa [split,place,last] using h
  | cons z xs ih =>
    rw [split]
    split
    · obtain ⟨front,back⟩ := valid_append ok
      have h := one front weaker
      have k := ih (x := z) (ys := []) back (by simp)
      simp only [List.append_nil,List.cons_append,List.nil_append] at h k ⊢
      constructor
      · rw [place,h.1,h.2,k.1]
        exact (pack_append inc p (x::ys) (z::xs)).symm
      · change last inc (stop inc p (x::ys)) _ = _
        rw [h.2,k.2]
        simp only [size,← List.cons_append,List.foldl_append]
    · rename_i h
      have k := ih (p := p) (x := x) (ys := ys++[z]) (by simpa using ok) (by
        intro y m
        rcases List.mem_append.mp m with m|m
        · exact weaker y m
        · rw [List.mem_singleton.mp m]; exact Nat.le_of_not_lt h)
      simpa using k

/-- After a file that ends at 5, a byte stays there although a section aligned to 4 follows.
As one chunk, both would move up to 8 and leave a gap. -/
example :
    let claim := fun a => (⟨⟨0,0,[],3,1,a,1,0,0⟩,[],0,.keep⟩ : Claim)
    (place false 5 (runs [claim 1,claim 4])).map Slot.start = [5,8] ∧
      (place false 5 [[claim 1,claim 4]]).map Slot.start = [8,12] := by decide

private theorem place_append (inc : Bool) (p : Nat) (xs ys : List Chunk) :
    place inc p (xs++ys) = place inc p xs ++ place inc (last inc p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,place,ih,List.append_assoc]; rfl

/-- Large links place the sections of all files where small links do, with no
gap that an alignment does not need. -/
theorem flat {inc : Bool} {p : Nat} {files : List (List Claim)} (ok : valid inc p files.flatten) :
    place inc p (files.flatMap runs) = Merge.pack inc p files.flatten ∧
      last inc p (files.flatMap runs) = size inc p files.flatten := by
  induction files generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons f files ih =>
    obtain ⟨front,back⟩ := valid_append (List.flatten_cons ▸ ok)
    have h : place inc p (runs f) = Merge.pack inc p f ∧ last inc p (runs f) = size inc p f := by
      cases f with
      | nil => exact ⟨rfl,rfl⟩
      | cons x xs => exact flat_split xs (ys := []) front (by simp)
    have k := ih back
    rw [List.flatMap_cons,List.flatten_cons]
    constructor
    · rw [place_append,h.1,h.2,k.1,pack_append]
    · rw [last,List.foldl_append]
      change last inc (last inc p (runs f)) _ = _
      rw [h.2,k.2,size,size,size,List.foldl_append]

end Relr.Dynamic.Shard
