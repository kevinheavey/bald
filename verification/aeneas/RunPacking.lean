/-! Input sections packed into an output section in two steps, as Bald's
parallel binning does it. A file first packs its sections of one output name
into runs, relative to the start of the run. The runs of all files then follow
each other. A run is aligned to its first member, and no other member needs
more, so the final offsets are the ones that a single pass would find. -/
namespace RunPacking

/-- The next multiple of `a`. -/
def up (a n : Nat) : Nat := (n + (a-1)) / a * a

theorem up_spec {a : Nat} (pos : 0 < a) (n : Nat) : n ≤ up a n ∧ up a n % a = 0 ∧ up a n < n + a := by
  have h := Nat.div_add_mod (n+(a-1)) a
  have r := Nat.mod_lt (n+(a-1)) pos
  unfold up
  rw [Nat.mul_comm a] at h
  exact ⟨by omega,Nat.mul_mod_left ..,by omega⟩

theorem up_least {a n m : Nat} (pos : 0 < a) (le : n ≤ m) (mul : m % a = 0) : up a n ≤ m := by
  obtain ⟨_,_,lt⟩ := up_spec pos n
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero mul
  obtain ⟨j,eq⟩ : a ∣ up a n := ⟨_,Nat.mul_comm ..⟩
  rw [eq] at lt ⊢
  refine Nat.mul_le_mul_left a ?_
  have : a * j < a * (k+1) := by rw [Nat.mul_succ]; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

/-- A start that is a multiple of `a` does not change the padding. -/
theorem up_add {a b n : Nat} (pos : 0 < a) (mul : b % a = 0) : up a (b+n) = b + up a n := by
  obtain ⟨le,m,lt⟩ := up_spec pos n
  obtain ⟨le',m',_⟩ := up_spec pos (b+n)
  apply Nat.le_antisymm
  · exact up_least pos (by omega) (by rw [Nat.add_mod,mul,m]; simp)
  · have : up a n ≤ up a (b+n) - b := by
      refine up_least pos (by omega) ?_
      obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero mul
      obtain ⟨j,eq⟩ := Nat.dvd_of_mod_eq_zero m'
      rw [eq,← Nat.mul_sub]
      exact Nat.mul_mod_right ..
    omega

/-- What a section asks for. `room` can exceed its size, for example in the
slots of an incremental link. -/
structure Item where
  align : Nat
  room : Nat

/-- One after the other from `n`: the offsets and the end. -/
def pack : Nat → List Item → List Nat × Nat
  | n, [] => ([],n)
  | n, x :: xs =>
    let start := up x.align n
    let (os,stop) := pack (start + x.room) xs
    (start :: os,stop)

/-- Each input ends below 2^64, and so does the padding before it. -/
def Fits : Nat → List Item → Prop
  | _, [] => True
  | n, x :: xs => n + (x.align - 1) < 2^64 ∧ up x.align n + x.room < 2^64 ∧ Fits (up x.align n + x.room) xs

theorem pack_length (n : Nat) (xs : List Item) : (pack n xs).1.length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [pack,ih]

theorem pack_append (n : Nat) (xs ys : List Item) :
    pack n (xs ++ ys) = ((pack n xs).1 ++ (pack (pack n xs).2 ys).1,(pack (pack n xs).2 ys).2) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp [pack,ih]

theorem pack_le (n : Nat) (xs : List Item) (pos : ∀ x ∈ xs, 0 < x.align) : n ≤ (pack n xs).2 := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl n
  | cons x xs ih =>
    have := (up_spec (pos x (by simp)) n).1
    have := ih (up x.align n + x.room) fun y m => pos y (by simp [m])
    simp only [pack]
    omega

/-- Every section is aligned and inside. -/
theorem pack_fits (n : Nat) (xs : List Item) (pos : ∀ x ∈ xs, 0 < x.align) :
    ∀ e ∈ xs.zip (pack n xs).1, n ≤ e.2 ∧ e.2 % e.1.align = 0 ∧ e.2 + e.1.room ≤ (pack n xs).2 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    have pos' : ∀ y ∈ xs, 0 < y.align := fun y m => pos y (by simp [m])
    obtain ⟨le,mul,_⟩ := up_spec (pos x (by simp)) n
    have stop := pack_le (up x.align n + x.room) xs pos'
    intro e m
    simp only [pack,List.zip_cons_cons,List.mem_cons] at m ⊢
    rcases m with rfl | m
    · exact ⟨le,mul,stop⟩
    · have := ih (up x.align n + x.room) pos' e m
      exact ⟨by omega,this.2.1,this.2.2⟩

/-- A section ends before the next one starts. -/
theorem pack_ordered (n : Nat) (xs : List Item) (pos : ∀ x ∈ xs, 0 < x.align) :
    (xs.zip (pack n xs).1).Pairwise fun a b => a.2 + a.1.room ≤ b.2 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    have pos' : ∀ y ∈ xs, 0 < y.align := fun y m => pos y (by simp [m])
    simp only [pack,List.zip_cons_cons,List.pairwise_cons]
    exact ⟨fun e m => (pack_fits _ xs pos' e m).1,ih _ pos'⟩

/-- Packing at a multiple of every alignment moves all offsets by the start. -/
theorem pack_shift {b : Nat} (n : Nat) (xs : List Item) (pos : ∀ x ∈ xs, 0 < x.align)
    (mul : ∀ x ∈ xs, b % x.align = 0) : pack (b+n) xs = ((pack n xs).1.map (b + ·),b + (pack n xs).2) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have := ih (up x.align n + x.room) (fun y m => pos y (by simp [m])) fun y m => mul y (by simp [m])
    simp only [pack,up_add (pos x (by simp)) (mul x (by simp)),Nat.add_assoc,this,List.map_cons]

/-- A run starts with its strictest member. -/
def Run (xs : List Item) : Prop := ∃ x ys, xs = x :: ys ∧ ∀ y ∈ xs, 0 < y.align ∧ y.align ∣ x.align

/-- Where a run goes when it is packed on its own first. -/
def place (n : Nat) (xs : List Item) : List Nat × Nat :=
  let b := up (xs.head?.elim 1 Item.align) n
  ((pack 0 xs).1.map (b + ·),b + (pack 0 xs).2)

/-- Packing a run on its own first makes no difference. -/
theorem place_run (n : Nat) {xs : List Item} (run : Run xs) : place n xs = pack n xs := by
  obtain ⟨x,ys,rfl,all⟩ := run
  have pos := (all x (by simp)).1
  obtain ⟨_,mul,_⟩ := up_spec pos n
  have shift := pack_shift (b := up x.align n) 0 (x :: ys) (fun y m => (all y m).1) fun y m =>
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (all y m).2 (Nat.dvd_of_mod_eq_zero mul))
  simp only [place,List.head?_cons,Option.elim_some]
  rw [← shift]
  have fixed : up x.align (up x.align n) = up x.align n :=
    Nat.le_antisymm (up_least pos (Nat.le_refl _) mul) (up_spec pos _).1
  simp only [Nat.add_zero,pack,fixed]

def placeAll : Nat → List (List Item) → List Nat × Nat
  | n, [] => ([],n)
  | n, r :: rs => let a := place n r; let b := placeAll a.2 rs; (a.1 ++ b.1,b.2)

/-- The runs of all files give the offsets of one pass over all sections. -/
theorem placeAll_exact (n : Nat) (rs : List (List Item)) (runs : ∀ r ∈ rs, Run r) :
    placeAll n rs = pack n rs.flatten := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatten_cons,pack_append,placeAll,place_run n (runs r (by simp)),
      ih _ fun q m => runs q (by simp [m])]

#print axioms placeAll_exact

end RunPacking
