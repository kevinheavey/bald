import DynHash

/-! What the numbers in a `.hash` table have to be, and that a loader then finds every symbol through it. `aeneas/SysvTable.lean` proves that Bald
writes such numbers. Symbol 0 is the null symbol, so the first hash is that of symbol 1. -/
namespace SysvTable
open Relr Relr.Dynamic Relr.Dynamic.HashIndex Relr.Mapping

/-- Whether symbol `n+1` is in bucket `b`. -/
def inside (buckets : Nat) (hashes : List Nat) (b n : Nat) : Bool := (hashes[n]?).any (· % buckets == b)

/-- The last of the first `n` symbols that is in bucket `b`, or 0. -/
def latest (buckets : Nat) (hashes : List Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if inside buckets hashes b n then n+1 else latest buckets hashes b n

/-- The symbols of bucket `b` among the first `n`, the last one first. -/
def members (buckets : Nat) (hashes : List Nat) (b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if inside buckets hashes b n then (n+1) :: members buckets hashes b n else members buckets hashes b n

variable {buckets : Nat} {hashes : List Nat}

/-- Another symbol changes nothing for those before it. -/
theorem latest_more (g : Nat) {b : Nat} : ∀ {n}, n ≤ hashes.length → latest buckets (hashes ++ [g]) b n = latest buckets hashes b n
  | 0, _ => rfl
  | n+1, le => by
    have : (hashes ++ [g])[n]? = hashes[n]? := List.getElem?_append_left (by omega)
    unfold latest inside
    rw [this,latest_more g (by omega)]

theorem member {b i : Nat} : ∀ {n}, i ∈ members buckets hashes b n → 1 ≤ i ∧ i ≤ n ∧ ∃ h, hashes[i-1]? = some h ∧ h % buckets = b
  | 0, mem => by cases mem
  | n+1, mem => by
    unfold members at mem
    have rest (m : i ∈ members buckets hashes b n) := member m
    split at mem
    · rename_i yes
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨by omega,by omega,?_⟩
        unfold inside at yes
        cases h : hashes[n]? with
        | none => simp [h] at yes
        | some g => exact ⟨g,by simpa using h,by simpa [h] using yes⟩
      · have := rest mem; exact ⟨this.1,by omega,this.2.2⟩
    · have := rest mem; exact ⟨this.1,by omega,this.2.2⟩

/-- A table that holds these numbers. -/
structure Holds (t : Table) (buckets : Nat) (hashes : List Nat) : Prop where
  some_ : 0 < buckets
  format : t.format = .sysv
  first_ : t.first = 1
  heads : t.heads.size = buckets
  chains : t.chains.size = hashes.length
  starts : ∀ b < buckets, t.heads.getD b 0 = latest buckets hashes b hashes.length
  /-- Each symbol leads to the one before it in its bucket. -/
  chained : ∀ n h, hashes[n]? = some h → t.chains.getD n 0 = latest buckets hashes (h % buckets) n

theorem walks {t : Table} (h : Holds t buckets hashes) {b : Nat} : ∀ n fuel, n ≤ fuel → n ≤ hashes.length →
    t.walk fuel (latest buckets hashes b n) = some (members buckets hashes b n)
  | 0, fuel, _, _ => by cases fuel <;> simp [latest,members,Table.walk]
  | n+1, fuel, enough, le => by
    unfold latest members
    split
    case isFalse => exact walks h n fuel (by omega) (by omega)
    rename_i yes
    obtain ⟨fuel,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by omega⟩
    have here := List.getElem?_eq_getElem (show n < hashes.length by omega)
    have same : hashes[n] % buckets = b := by simpa [inside,here] using yes
    have entry : t.chains[n]? = some (latest buckets hashes b n) := by
      have lt : n < t.chains.size := by rw [h.chains]; omega
      have := h.chained n _ here
      rw [same] at this
      simpa [Array.getD,lt] using this
    unfold Table.walk
    simp only [h.first_,h.format,Nat.add_sub_cancel,entry]
    simp [walks h n fuel (by omega) (by omega)]

theorem paths {t : Table} (h : Holds t buckets hashes) {b : Nat} (lt : b < buckets) : t.path b = some (members buckets hashes b hashes.length) := by
  have entry : t.heads[b]? = some (latest buckets hashes b hashes.length) := by
    have size : b < t.heads.size := by rw [h.heads]; exact lt
    simpa [Array.getD,size] using h.starts b lt
  unfold Table.path
  rw [entry,h.chains]
  exact walks h _ _ (Nat.le_refl _) (Nat.le_refl _)

private theorem one_more {x at_ : Nat} (f : Nat → List Nat) : ∀ {l : List Nat}, l.Nodup → at_ ∈ l →
    (l.flatMap fun b => if at_ = b then x :: f b else f b).Perm (x :: l.flatMap f)
  | [], _, mem => by cases mem
  | b :: l, once, mem => by
    obtain ⟨no,once⟩ := List.nodup_cons.mp once
    simp only [List.flatMap_cons]
    by_cases e : at_ = b
    · subst e
      have : (l.flatMap fun b => if at_ = b then x :: f b else f b) = l.flatMap f := by
        rw [List.flatMap_def,List.flatMap_def]
        congr 1
        refine List.map_congr_left fun b mem' => ?_
        rw [ite_eq_right (by rintro rfl; exact no mem')]
      rw [this,ite_eq_left rfl]; exact List.Perm.refl _
    · rw [ite_eq_right e]
      have mem : at_ ∈ l := by simpa [e] using mem
      exact (List.Perm.append_left _ (one_more f once mem)).trans List.perm_middle

/-- The buckets together have every symbol once. -/
theorem all_ (some_ : 0 < buckets) : ∀ n, n ≤ hashes.length →
    ((List.range buckets).flatMap fun b => members buckets hashes b n).Perm (List.range' 1 n)
  | 0, _ => by simp [members]
  | n+1, le => by
    have here := List.getElem?_eq_getElem (show n < hashes.length by omega)
    have : (fun b => members buckets hashes b (n+1)) = fun b => if hashes[n] % buckets = b then (n+1) :: members buckets hashes b n else members buckets hashes b n := by
      funext b
      simp [members,inside,here]
    rw [this]
    refine (one_more _ List.nodup_range (List.mem_range.mpr (Nat.mod_lt _ some_))).trans ?_
    rw [List.range'_concat,show 1+1*n = n+1 by omega]
    exact ((all_ some_ n (by omega)).cons _).trans (List.perm_append_singleton _ _).symm

/-- A loader finds every symbol through the table. -/
theorem valid {t : Table} (h : Holds t buckets hashes) (names : List NameBytes) (defined : List Nat)
    (named : ∀ n g, hashes[n]? = some g → ∃ name, names[n+1]? = some name ∧ sysvHash name = g)
    (inside : ∀ i ∈ defined, 1 ≤ i ∧ i < 1+hashes.length) : t.valid names defined = true := by
  unfold Table.valid
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,h.heads,List.mem_range]
  refine ⟨⟨fun b lt => ?_,?_⟩,fun i mem => ?_⟩
  · change (match t.path b with
      | none => false
      | some rows => rows.all fun i => match names[i]? with
        | none => false
        | some n => t.bucket n == b && t.bloomOK n && t.fingerprint n i) = true
    rw [paths h lt]
    simp only [List.all_eq_true]
    intro i mem
    obtain ⟨pos,_,g,g_,same⟩ := member mem
    obtain ⟨name,name_,hash⟩ := named _ _ g_
    rw [show i-1+1 = i by omega] at name_
    simp [name_,Table.bucket,Table.bloomOK,Table.fingerprint,h.format,hash,h.heads,same]
  · have seen : ((List.range buckets).flatMap fun b => (t.path b).getD []) = (List.range buckets).flatMap fun b => members buckets hashes b hashes.length := by
      rw [List.flatMap_def,List.flatMap_def]
      congr 1
      refine List.map_congr_left fun b mem => ?_
      rw [paths h (List.mem_range.mp mem)]; rfl
    rw [seen,h.first_,h.chains]
    have perm := (List.mergeSort_perm _ (fun i j => decide (i ≤ j))).trans (all_ (hashes := hashes) h.some_ _ (Nat.le_refl _))
    refine perm.eq_of_pairwise (le := fun a b => a ≤ b) (fun a b _ _ => Nat.le_antisymm) ?_ ?_
    · have := List.pairwise_mergeSort (le := fun i j : Nat => decide (i ≤ j)) (fun a b c => by simpa using Nat.le_trans) (fun a b => by simpa using Nat.le_total a b)
        ((List.range buckets).flatMap fun b => members buckets hashes b hashes.length)
      exact this.imp (by simp)
    · exact (List.pairwise_lt_range' (s := 1) (n := hashes.length) (step := 1)).imp Nat.le_of_lt
  · have := inside i mem
    unfold Table.limit
    rw [h.first_,h.chains]; simpa using this

/-- What the words of the section are. `word k` is the number in the four bytes from byte `k`. -/
structure Written (word : Nat → Nat) (buckets : Nat) (hashes : List Nat) : Prop where
  buckets_ : word 0 = buckets
  count : word 4 = hashes.length+1
  starts : ∀ b < buckets, word (8+4*b) = latest buckets hashes b hashes.length
  null : word (8+4*buckets) = 0
  chained : ∀ n h, hashes[n]? = some h → word (8+4*buckets+4*(n+1)) = latest buckets hashes (h % buckets) n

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

/-- `readSysv`, with its helper functions spelled out. -/
private theorem unfolded (b : ByteArray) (ss : List Segment) (p : Nat) : readSysv b ss p = (do
    let at_ := fun (n : Nat) => (do let some off := mapRange ss b.size p n | throw "unmapped hash table"
                                    return off : Except String Nat)
    let words := fun (off n width : Nat) => ((List.range n).map fun i => Elf.number b (off+width*i) width).toArray
    let h ← at_ 8
    let buckets := Elf.number b h 4
    let count := Elf.number b (h+4) 4
    Relr.Elf.need (buckets > 0 && count > 0) "invalid SysV hash dimensions"
    let off ← at_ (8+4*(buckets+count))
    let base := off+8+4*buckets
    Relr.Elf.need (Elf.number b base 4 == 0) "invalid SysV hash null chain"
    return ⟨.sysv,words (off+8) buckets 4,1,words (base+4) (count-1) 4⟩) := rfl

/-- The reader of the claim accepts the table and gets these numbers. -/
theorem read {b : ByteArray} {ss : List Segment} {p off : Nat} (some_ : 0 < buckets)
    (mapped : mapRange ss b.size p (8+4*buckets+4*(hashes.length+1)) = some off)
    (written : Written (fun i => Elf.number b (off+i) 4) buckets hashes) :
    ∃ t, readSysv b ss p = .ok t ∧ t.limit = hashes.length+1 ∧ Holds t buckets hashes := by
  obtain ⟨w0,w4,starts,null,chained⟩ := written
  dsimp only [Nat.add_zero] at w0 w4 starts null chained
  have m8 := shorter (m := 8) mapped (by omega)
  have whole : mapRange ss b.size p (8+4*(buckets+(hashes.length+1))) = some off := by
    rw [show 8+4*(buckets+(hashes.length+1)) = 8+4*buckets+4*(hashes.length+1) by omega]; exact mapped
  have null : Elf.number b (off+8+4*buckets) 4 = 0 := by rw [← null]; congr 1; omega
  rw [unfolded]
  simp only [m8,w0,w4,whole,null,Relr.Elf.need,some_,Nat.succ_pos,decide_true,Bool.and_self,beq_self_eq_true,ite_true,bind,Except.bind,pure,Except.pure,
    gt_iff_lt,Nat.add_sub_cancel]
  refine ⟨_,rfl,?_,some_,rfl,rfl,by simp,by simp,fun i lt => ?_,fun n h is => ?_⟩
  · simp [Table.limit]; omega
  · rw [← starts i lt]
    exact (entry (fun i => Elf.number b (off+8+4*i) 4) _ _ lt).trans (by congr 1; omega)
  · rw [← chained n h is]
    exact (entry (fun i => Elf.number b (off+8+4*buckets+4+4*i) 4) _ _ (List.getElem?_eq_some_iff.mp is).1).trans (by congr 1; omega)

#print axioms valid
#print axioms read
end SysvTable
