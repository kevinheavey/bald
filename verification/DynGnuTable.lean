import DynHash

/-! What the numbers in a `.gnu.hash` table have to be, and that a loader then finds every symbol through it.
`aeneas/GnuTable.lean` proves that Bald writes such numbers. -/
namespace GnuTable

/-- The first symbol of a bucket starts it, and an empty one has 0. -/
def Starts (buckets first : Nat) (hashes : List Nat) (at_ : Nat → Nat) : Prop := ∀ b < buckets,
  (at_ b = 0 ∧ ∀ h ∈ hashes, h % buckets ≠ b) ∨
    ∃ m h, at_ b = first+m ∧ hashes[m]? = some h ∧ h % buckets = b ∧ ∀ k < m, ∀ g, hashes[k]? = some g → g % buckets ≠ b

/-- The next symbol is in another bucket. -/
def Ends (buckets : Nat) (hashes : List Nat) (n : Nat) : Prop := ∃ here next, hashes[n]? = some here ∧ hashes[n+1]? = some next ∧
  next % buckets ≠ here % buckets

/-- Each symbol has its hash. The lowest bit says instead whether the bucket ends here. `closed` is for the last symbol. -/
def Chained (buckets : Nat) (hashes : List Nat) (closed : Prop) (at_ : Nat → Nat) : Prop := ∀ n h, hashes[n]? = some h →
  at_ n / 2 = h/2 ∧ (at_ n % 2 = 1 ↔ Ends buckets hashes n ∨ closed ∧ n+1 = hashes.length)

/-- Symbols are in the order of their buckets. -/
def Ordered (buckets : Nat) (hashes : List Nat) : Prop := hashes.Pairwise fun a b => a % buckets ≤ b % buckets

/-- So many symbols are in the buckets before this one. -/
def below (buckets : Nat) (hashes : List Nat) (j : Nat) : Nat := (hashes.takeWhile fun h => h % buckets < j).length

variable {buckets first : Nat} {hashes : List Nat}

theorem below_iff (order : Ordered buckets hashes) {n h j : Nat} (is : hashes[n]? = some h) : h % buckets < j ↔ n < below buckets hashes j := by
  induction hashes generalizing n with
  | nil => simp at is
  | cons x xs ih =>
    obtain ⟨least,rest⟩ := List.pairwise_cons.mp order
    unfold below
    by_cases small : x % buckets < j
    · simp only [List.takeWhile_cons,small,decide_true,ite_true,List.length_cons]
      cases n with
      | zero => obtain rfl : x = h := by simpa using is
                simp [small]
      | succ n =>
        have := ih rest (n := n) (by simpa using is)
        unfold below at this
        omega
    · simp only [List.takeWhile_cons,small,decide_false,Bool.false_eq_true,ite_false,List.length_nil,Nat.not_lt_zero,iff_false]
      cases n with
      | zero => obtain rfl : x = h := by simpa using is
                exact small
      | succ n =>
        have := least h (List.mem_of_getElem? (by simpa using is))
        omega

theorem below_le (j : Nat) : below buckets hashes j ≤ hashes.length := (List.takeWhile_sublist _).length_le

theorem below_zero : below buckets hashes 0 = 0 := by cases hashes <;> simp [below]

theorem below_all (some_ : 0 < buckets) : below buckets hashes buckets = hashes.length := by
  unfold below
  apply congrArg List.length
  induction hashes with
  | nil => rfl
  | cons x xs ih => simp only [List.takeWhile_cons,Nat.mod_lt x some_,decide_true,ite_true,ih]

theorem below_mono (order : Ordered buckets hashes) (j : Nat) : below buckets hashes j ≤ below buckets hashes (j+1) := by
  by_cases h : below buckets hashes (j+1) < below buckets hashes j
  · have lt : below buckets hashes (j+1) < hashes.length := Nat.lt_of_lt_of_le h (below_le j)
    have is := List.getElem?_eq_getElem lt
    have one := (below_iff order (j := j) is).mpr h
    have two := (below_iff order (j := j+1) is).mp (by omega)
    omega
  · omega

/-- A table that holds these numbers. -/
structure Holds (t : Relr.Dynamic.HashIndex.Table) (buckets first : Nat) (hashes : List Nat) : Prop where
  some_ : 0 < buckets
  first_ : t.first = first
  positive : 0 < first
  heads : t.heads.size = buckets
  chains : t.chains.size = hashes.length
  ordered : Ordered buckets hashes
  starts : Starts buckets first hashes fun b => t.heads.getD b 0
  chained : Chained buckets hashes True fun n => t.chains.getD n 0
  filter : ∃ bloom, t.format = .gnu bloom 26 ∧ ∀ h ∈ hashes,
    (bloom.getD (h/64 % bloom.size) 0).testBit (h%64) ∧ (bloom.getD (h/64 % bloom.size) 0).testBit (h/2^26 % 64)

open Relr.Dynamic (NameBytes)
open Relr.Dynamic.HashIndex

/-- From a symbol of a bucket, the walk visits the rest of that bucket. -/
theorem walks {t : Table} (h : Holds t buckets first hashes) {j : Nat} : ∀ (k n fuel : Nat), 0 < k → k ≤ fuel →
    below buckets hashes j ≤ n → n+k = below buckets hashes (j+1) → t.walk fuel (first+n) = some (List.range' (first+n) k) := by
  intro k
  induction k with
  | zero => intro n fuel no; omega
  | succ k ih =>
    intro n fuel _ enough lo hi
    obtain ⟨fuel,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by omega⟩
    have pos := h.positive
    obtain ⟨i,i_⟩ : ∃ i, first+n = i+1 := ⟨first+n-1,by omega⟩
    have lt : n < hashes.length := by have := below_le (buckets := buckets) (hashes := hashes) (j+1); omega
    obtain ⟨g,is⟩ : ∃ g, hashes[n]? = some g := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨bloom,format,_⟩ := h.filter
    have entry : t.chains[n]? = some (t.chains.getD n 0) := by
      have : n < t.chains.size := by rw [h.chains]; exact lt
      simp [Array.getD,this]
    have here : g % buckets = j := by
      have a := below_iff h.ordered (j := j) is
      have b := below_iff h.ordered (j := j+1) is
      omega
    have mark := (h.chained n g is).2
    simp only [true_and] at mark
    generalize t.chains.getD n 0 = e at entry mark
    rw [i_,Table.walk]
    simp only [h.first_,show ¬ i+1 < first by omega,ite_false,show i+1-first = n by omega,entry,format]
    rw [show List.range' (i+1) (k+1) = (i+1) :: List.range' (i+2) k by simp [List.range'_succ]]
    by_cases last : k = 0
    · subst last
      have ends : e % 2 = 1 := by
        rw [mark]
        by_cases stop : n+1 = hashes.length
        · exact .inr stop
        · obtain ⟨g',is'⟩ : ∃ g, hashes[n+1]? = some g := ⟨_,List.getElem?_eq_getElem (by omega)⟩
          have := below_iff h.ordered (j := j+1) is'
          exact .inl ⟨g,g',is,is',by omega⟩
      simp [ends,Table.walk]
    · have goes : ¬ e % 2 = 1 := by
        rw [mark]
        rintro (⟨a,b,is₁,is₂,ne⟩ | e)
        · rw [is] at is₁; cases is₁
          have a := below_iff h.ordered (j := j) is₂
          have b := below_iff h.ordered (j := j+1) is₂
          omega
        · have := below_le (buckets := buckets) (hashes := hashes) (j+1); omega
      have := ih (n+1) fuel (by omega) (by omega) (by omega) (by omega)
      rw [show first+(n+1) = i+2 by omega] at this
      simp [goes,this]

/-- The rows of a bucket. -/
theorem paths {t : Table} (h : Holds t buckets first hashes) {j : Nat} (lt : j < buckets) :
    t.path j = some (List.range' (first+below buckets hashes j) (below buckets hashes (j+1) - below buckets hashes j)) := by
  have mono := below_mono h.ordered j
  have entry : t.heads[j]? = some (t.heads.getD j 0) := by
    have : j < t.heads.size := by rw [h.heads]; exact lt
    simp [Array.getD,this]
  unfold Table.path
  rw [entry,h.chains]
  change t.walk hashes.length (t.heads.getD j 0) = _
  rcases h.starts j lt with ⟨zero,none_⟩ | ⟨m,g,at_,is,here,least⟩
  · dsimp only at zero
    have : below buckets hashes (j+1) = below buckets hashes j := by
      by_cases e : below buckets hashes j < below buckets hashes (j+1)
      · have lt : below buckets hashes j < hashes.length := Nat.lt_of_lt_of_le e (below_le _)
        have is := List.getElem?_eq_getElem lt
        have a := below_iff h.ordered (j := j) is
        have b := below_iff h.ordered (j := j+1) is
        exact absurd (show _ % buckets = j by omega) (none_ _ (List.getElem_mem lt))
      · omega
    rw [zero,this,Nat.sub_self]
    cases hashes.length <;> simp [Table.walk]
  · dsimp only at at_
    have a := below_iff h.ordered (j := j) is
    have b := below_iff h.ordered (j := j+1) is
    have : m = below buckets hashes j := by
      by_cases e : below buckets hashes j < m
      · have lt : below buckets hashes j < hashes.length := Nat.lt_trans e (List.getElem?_eq_some_iff.mp is).1
        have is' := List.getElem?_eq_getElem lt
        have c := below_iff h.ordered (j := j) is'
        have d := below_iff h.ordered (j := j+1) is'
        exact absurd (show _ % buckets = j by omega) (least _ e _ is')
      · omega
    subst this
    have := below_le (buckets := buckets) (hashes := hashes) (j+1)
    rw [at_]
    exact walks h _ _ _ (by omega) (by omega) (Nat.le_refl _) (by omega)

private theorem joined (f : Nat → Nat) (mono : ∀ j, f j ≤ f (j+1)) (a : Nat) : ∀ n,
    (List.range n).flatMap (fun j => List.range' (a+f j) (f (j+1)-f j)) = List.range' (a+f 0) (f n-f 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have base : f 0 ≤ f n := by clear ih; induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.le_trans ih (mono n)
    have := mono n
    rw [List.range_succ,List.flatMap_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [show a+f n = a+f 0+1*(f n-f 0) by omega,List.range'_append,show f n-f 0+(f (n+1)-f n) = f (n+1)-f 0 by omega]

/-- The table leads from the name of each defined symbol to that symbol. No other row is in it. -/
theorem valid {t : Table} (h : Holds t buckets first hashes) (names : List NameBytes) (defined : List Nat)
    (named : ∀ n g, hashes[n]? = some g → ∃ name, names[first+n]? = some name ∧ gnuHash name = g)
    (inside : ∀ i ∈ defined, first ≤ i ∧ i < first+hashes.length) : t.valid names defined = true := by
  obtain ⟨bloom,format,bits⟩ := h.filter
  unfold Table.valid
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,h.heads,List.mem_range]
  refine ⟨⟨fun j lt => ?_,?_⟩,fun i mem => ?_⟩
  · change (match t.path j with
      | none => false
      | some rows => rows.all fun i => match names[i]? with
        | none => false
        | some n => t.bucket n == j && t.bloomOK n && t.fingerprint n i) = true
    rw [paths h lt]
    simp only [List.all_eq_true]
    intro i mem
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mem
    have mono := below_mono h.ordered j
    have most := below_le (buckets := buckets) (hashes := hashes) (j+1)
    obtain ⟨n,rfl⟩ : ∃ n, i = first+n := ⟨i-first,by omega⟩
    have small : n < hashes.length := by omega
    obtain ⟨g,is⟩ : ∃ g, hashes[n]? = some g := ⟨_,List.getElem?_eq_getElem small⟩
    obtain ⟨name,at_,rfl⟩ := named n g is
    have a := below_iff h.ordered (j := j) is
    have b := below_iff h.ordered (j := j+1) is
    have pass := bits _ (List.mem_of_getElem? is)
    have same := (h.chained n _ is).1
    simp only [at_,Table.bucket,Table.bloomOK,Table.fingerprint,format,h.heads,h.first_,Nat.add_sub_cancel_left,Bool.and_eq_true,beq_iff_eq,
      Nat.shiftRight_eq_div_pow]
    exact ⟨⟨by omega,pass⟩,same⟩
  · have : ((List.range buckets).flatMap fun j => (t.path j).getD []) = List.range' t.first t.chains.size := by
      have same : ∀ j ∈ List.range buckets, (t.path j).getD [] =
          List.range' (first+below buckets hashes j) (below buckets hashes (j+1) - below buckets hashes j) := fun j mem => by
        rw [paths h (List.mem_range.mp mem)]; rfl
      rw [List.flatMap_def,List.map_congr_left same,← List.flatMap_def,joined _ (below_mono h.ordered),below_zero,below_all h.some_,h.first_,h.chains]; rfl
    rw [this]
    refine List.mergeSort_of_pairwise ?_
    have := List.pairwise_le_range' (s := t.first) (n := t.chains.size)
    exact this.imp (by simp)
  · simp only [Table.limit,h.first_,h.chains]; exact inside i mem

/-! # Reading the table from a file -/

/-- The words of a whole table, by their place in its section. `word` reads four bytes, and `long` reads eight. -/
structure Written (word long : Nat → Nat) (buckets first filters : Nat) (hashes : List Nat) : Prop where
  buckets_ : word 0 = buckets
  first_ : word 4 = first
  filters_ : word 8 = filters
  shift : word 12 = 26
  ordered : Ordered buckets hashes
  starts : Starts buckets first hashes fun b => word (16+8*filters+4*b)
  chained : Chained buckets hashes True fun n => word (16+8*filters+4*buckets+4*n)
  bits : ∀ h ∈ hashes, (long (16+8*(h/64 % filters))).testBit (h%64) ∧ (long (16+8*(h/64 % filters))).testBit (h/2^26 % 64)

open Relr Relr.Mapping

private theorem shorter {ss : List Segment} {size p m n off : Nat} (h : mapRange ss size p n = some off) (le : m ≤ n) :
    mapRange ss size p m = some off := by
  unfold mapRange at h ⊢
  cases found : ss.find? (hit p) with
  | none => simp [found] at h
  | some s =>
    simp only [found,Option.bind_eq_bind,Option.bind_some] at h ⊢
    split at h
    · rename_i fits
      rw [ite_eq_left ⟨fits.1,by omega⟩]; exact h
    · cases h

private theorem entry (f : Nat → Nat) (n i : Nat) (lt : i < n) : (((List.range n).map f).toArray).getD i 0 = f i := by
  simp [Array.getD,lt]

/-- `readGnu`, with its helper functions spelled out. -/
private theorem unfolded (b : ByteArray) (ss : List Segment) (p count : Nat) : readGnu b ss p count = (do
    let at_ := fun (n : Nat) => (do let some off := mapRange ss b.size p n | throw "unmapped hash table"
                                    return off : Except String Nat)
    let words := fun (off n width : Nat) => ((List.range n).map fun i => Elf.number b (off+width*i) width).toArray
    let h ← at_ 16
    let buckets := Elf.number b h 4
    let first := Elf.number b (h+4) 4
    let size := Elf.number b (h+8) 4
    let shift := Elf.number b (h+12) 4
    Relr.Elf.need (buckets > 0 && first > 0 && first ≤ count && size > 0 && size &&& (size-1) == 0 && shift < 32) "invalid GNU hash dimensions"
    let off ← at_ (gnuPrefixSize size buckets)
    let bloom := words (off+16) size 8
    let heads := words (off+16+8*size) buckets 4
    if heads.all (· == 0) then
      return ⟨.gnu bloom shift, heads, count, #[]⟩
    let length := count-first
    let base ← at_ (gnuPrefixSize size buckets+4*length)
    return ⟨.gnu bloom shift, heads, first, words (base+gnuPrefixSize size buckets) length 4⟩) := rfl

/-- The reader of the claim accepts the table and gets these numbers. -/
theorem read {b : ByteArray} {ss : List Segment} {p off buckets first filters : Nat} {hashes : List Nat} {k : Nat} (some_ : 0 < buckets) (positive : 0 < first)
    (pow : filters = 2^k) (mapped : mapRange ss b.size p (16+8*filters+4*buckets+4*hashes.length) = some off)
    (written : Written (fun i => Elf.number b (off+i) 4) (fun i => Elf.number b (off+i) 8) buckets first filters hashes) :
    ∃ t, readGnu b ss p (first+hashes.length) = .ok t ∧ Holds t buckets first hashes := by
  obtain ⟨w0,w4,w8,w12,ordered,starts,chained,bits⟩ := written
  dsimp only [Nat.add_zero] at w0 w4 w8 w12 starts chained bits
  have wide : 0 < 2^k := Nat.two_pow_pos k
  have mask : filters &&& (filters-1) = 0 := by rw [pow,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  have m16 := shorter (m := 16) mapped (by omega)
  have mhead := shorter (m := 16+8*filters+4*buckets) mapped (by omega)
  have same (n : Nat) : Elf.number b (off+16+8*filters+4*n) 4 = Elf.number b (off+(16+8*filters+4*n)) 4 := by simp only [Nat.add_assoc]
  let heads := ((List.range buckets).map fun i => Elf.number b (off+16+8*filters+4*i) 4).toArray
  let bloom := ((List.range filters).map fun i => Elf.number b (off+16+8*i) 8).toArray
  have heads_ (i : Nat) (lt : i < buckets) : heads.getD i 0 = Elf.number b (off+(16+8*filters+4*i)) 4 := by rw [← same]; exact entry _ _ _ lt
  have bloom_ : bloom.size = filters := by simp [bloom]
  have filter : ∃ m, (Format.gnu bloom 26) = .gnu m 26 ∧ ∀ h ∈ hashes,
      (m.getD (h/64 % m.size) 0).testBit (h%64) ∧ (m.getD (h/64 % m.size) 0).testBit (h/2^26 % 64) := by
    refine ⟨bloom,rfl,fun h mem => ?_⟩
    have := bits h mem
    rw [bloom_]
    have at_ : bloom.getD (h/64 % filters) 0 = Elf.number b (off+(16+8*(h/64 % filters))) 8 := by
      rw [← Nat.add_assoc]; exact entry (fun i => Elf.number b (off+16+8*i) 8) _ _ (Nat.mod_lt _ (by omega))
    rw [at_]; exact this
  have starts' : Starts buckets first hashes fun i => heads.getD i 0 := by
    intro j lt
    have := starts j lt
    dsimp only at this ⊢
    rw [heads_ j lt]; exact this
  have checked : (decide (buckets > 0) && decide (first > 0) && decide (first ≤ first+hashes.length) && decide (filters > 0) &&
      filters &&& (filters-1) == 0 && decide ((26:Nat) < 32)) = true := by
    simp [some_,positive,mask]; omega
  rw [unfolded]
  simp only [m16,w0,w4,w8,w12,checked,gnuPrefixSize,mhead,Relr.Elf.need,ite_true,bind,Except.bind,pure,Except.pure]
  split
  · rename_i none_
    have empty : hashes = [] := by
      cases hashes with
      | nil => rfl
      | cons g gs =>
        exfalso
        have lt := Nat.mod_lt g some_
        rcases starts' _ lt with ⟨_,no⟩ | ⟨m,_,at_,_⟩
        · exact no g (by simp) rfl
        · dsimp only at at_
          have : heads.getD (g % buckets) 0 = 0 := by
            have zero : ∀ x ∈ heads, x = 0 := by simpa [heads] using none_
            have in_ : g % buckets < heads.size := by simpa [heads] using lt
            simp only [Array.getD,in_,dite_true]
            exact zero _ (Array.getElem_mem in_)
          omega
    subst empty
    exact ⟨_,rfl,⟨some_,rfl,positive,by simp,rfl,ordered,starts',fun n h is => by simp at is,filter⟩⟩
  · rw [show first+hashes.length-first = hashes.length by omega,mapped]
    refine ⟨_,rfl,⟨some_,rfl,positive,by simp,by simp,ordered,starts',fun n h is => ?_,filter⟩⟩
    have lt := (List.getElem?_eq_some_iff.mp is).1
    have := chained n h is
    dsimp only at this ⊢
    rw [entry _ _ _ lt,Nat.add_assoc]; exact this

#print axioms valid
#print axioms read
end GnuTable
