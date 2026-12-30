import MachoLinkRuntimePadding
import MachoLinkGrown

/-! An unwind record of an object, after a linker has moved it and filled in its pointers. The unwinder reads there what the Lean linker read in the
object: `common_moved` is about CIEs and `frame_moved` about the records of functions. -/
namespace MachoLink.Runtime.Frames
open CoreLink Relr.Elf

/-- A number reads the same wherever its bytes stand. -/
def Movable (g : Get α) : Prop := ∀ b p v q, g b p = .ok (v,q) → p < q ∧ ∀ (c : ByteArray) (r : Nat), r+(q-p) ≤ c.size →
  (∀ i, i < q-p → bytes c (r+i) = bytes b (p+i)) → g c r = .ok (v,r+(q-p))

theorem byte_moved {b c : ByteArray} {r : Nat} (h : Get.byte b p = .ok (v,q)) (room : r < c.size) (same : bytes c r = bytes b p) : Get.byte c r = .ok (v,r+1) := by
  obtain ⟨_,_,is⟩ := byte_ok h
  unfold Get.byte
  simp only [room,dite_true]
  congr 2
  exact UInt8.toNat_inj.mp (by rw [getElem_bytes,same,is])

theorem movable_unsigned (bits : Nat) : Movable (getUnsigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro b p v q h
    unfold getUnsigned at h
    rw [get_bind] at h
    obtain ⟨d,_,first,rest⟩ := h
    obtain ⟨_,rfl,_⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨test,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      refine ⟨by omega,fun c r room same => ?_⟩
      unfold getUnsigned
      rw [get_bind]
      refine ⟨d,r+1,byte_moved first (by omega) (same 0 (by omega)),?_⟩
      simp only [small,ite_true]
      exact get_bind.mpr ⟨(),r+1,check_ok.mpr ⟨test,rfl⟩,pure_get.mpr (by congr 1; omega)⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,_,more,e⟩ := rest
        cases pure_get.mp e
        obtain ⟨lt,again⟩ := ih (bits-7) (by omega) b (p+1) w q more
        refine ⟨by omega,fun c r room same => ?_⟩
        unfold getUnsigned
        rw [get_bind]
        refine ⟨d,r+1,byte_moved first (by omega) (same 0 (by omega)),?_⟩
        simp only [large,wide,ite_false,dite_false]
        refine get_bind.mpr ⟨w,r+1+(q-(p+1)),again c (r+1) (by omega) fun i l => ?_,pure_get.mpr (by congr 1; omega)⟩
        have := same (i+1) (by omega)
        rwa [show r+1+i = r+(i+1) by omega,show p+1+i = p+(i+1) by omega]

theorem movable_signed (bits : Nat) : Movable (getSigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro b p v q h
    unfold getSigned at h
    rw [get_bind] at h
    obtain ⟨d,_,first,rest⟩ := h
    obtain ⟨_,rfl,_⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨test,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      refine ⟨by omega,fun c r room same => ?_⟩
      unfold getSigned
      rw [get_bind]
      refine ⟨d,r+1,byte_moved first (by omega) (same 0 (by omega)),?_⟩
      simp only [small,ite_true]
      exact get_bind.mpr ⟨(),r+1,check_ok.mpr ⟨test,rfl⟩,pure_get.mpr (by congr 1; omega)⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,_,more,e⟩ := rest
        cases pure_get.mp e
        obtain ⟨lt,again⟩ := ih (bits-7) (by omega) b (p+1) w q more
        refine ⟨by omega,fun c r room same => ?_⟩
        unfold getSigned
        rw [get_bind]
        refine ⟨d,r+1,byte_moved first (by omega) (same 0 (by omega)),?_⟩
        simp only [large,wide,ite_false,dite_false]
        refine get_bind.mpr ⟨w,r+1+(q-(p+1)),again c (r+1) (by omega) fun i l => ?_,pure_get.mpr (by congr 1; omega)⟩
        have := same (i+1) (by omega)
        rwa [show r+1+i = r+(i+1) by omega,show p+1+i = p+(i+1) by omega]

/-- **A record from `p` to `stop` in `b`, and the same record from `r` in `c`.** A linker filled in the bytes of `hole`. -/
structure Moved (b c : ByteArray) (p stop r : Nat) (hole : Nat → Prop) : Prop where
  inside : stop ≤ b.size
  room : r+(stop-p) ≤ c.size
  same : ∀ i, p ≤ i → i < stop → ¬ hole i → bytes c (r+(i-p)) = bytes b i

theorem number_moved {b c : ByteArray} : ∀ (n p r : Nat), (∀ i, i < n → bytes c (r+i) = bytes b (p+i)) → number c r n = number b p n
  | 0, _, _, _ => rfl
  | n+1, p, r, h => by
    have first : bytes c r = bytes b p := h 0 (by omega)
    rw [MachoLink.Tables.number_succ,MachoLink.Tables.number_succ,first,number_moved n (p+1) (r+1) fun i l => by
      have := h (i+1) (by omega)
      rwa [show r+1+i = r+(i+1) by omega,show p+1+i = p+(i+1) by omega]]

variable {b c : ByteArray} {p stop r : Nat} {hole : Nat → Prop}

theorem Moved.get (w : Moved b c p stop r hole) {i : Nat} (low : p ≤ i) (high : i < stop) (out : ¬ hole i) : c.get! (r+(i-p)) = b.get! i :=
  UInt8.toNat_inj.mp (by rw [get_bytes,get_bytes,w.same i low high out])

theorem Moved.within {g : Get α} (movable : Movable g) (w : Moved b c p stop r hole) {q : Nat} (low : p ≤ q) {v : α} {z : Nat}
    (ok : g.within stop b q = .ok (v,z)) (out : ∀ i, q ≤ i → i < z → ¬ hole i) : g.within (r+(stop-p)) c (r+(q-p)) = .ok (v,r+(z-p)) ∧ q < z ∧ z ≤ stop := by
  simp only [Get.within,bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨v',z'⟩,run,_,fit,e⟩ := ok
  cases e
  obtain ⟨lt,again⟩ := movable b q _ _ run
  have := w.room
  refine ⟨⟨(v',r+(z'-p)),?_,(),by simp only; omega,rfl⟩,lt,fit⟩
  rw [again c (r+(q-p)) (by omega) fun i l => by
    rw [show r+(q-p)+i = r+(q+i-p) by omega]; exact w.same (q+i) (by omega) (by omega) (out _ (by omega) (by omega))]
  congr 2; omega

theorem within_fits {b : ByteArray} {stop q : Nat} {g : Get α} {v : α × Nat} (ok : g.within stop b q = .ok v) : v.2 ≤ stop := by
  simp only [Get.within,bind_ok,require_ok,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,fit,e⟩ := ok
  cases e; exact fit

theorem Moved.leb (w : Moved b c p stop r hole) {q v z : Nat} (low : p ≤ q) (ok : Frames.leb b stop q = .ok (v,z)) (out : ∀ i, q ≤ i → i < z → ¬ hole i) :
    Frames.leb c (r+(stop-p)) (r+(q-p)) = .ok (v,r+(z-p)) ∧ q < z ∧ z ≤ stop :=
  w.within (movable_unsigned 64) low ok out

theorem Moved.extract (w : Moved b c p stop r hole) {x y : Nat} (low : p ≤ x) (high : y ≤ stop) (out : ∀ i, x ≤ i → i < y → ¬ hole i) :
    c.extract (r+(x-p)) (r+(y-p)) = b.extract x y := by
  have := w.inside; have := w.room
  by_cases some_ : x ≤ y
  · apply ext_bytes
    · simp only [ByteArray.size_extract]; omega
    · intro i k
      simp only [ByteArray.size_extract] at k
      rw [bytes_extract c (by omega) (by omega),bytes_extract b (by omega) (by omega),show r+(x-p)+i = r+(x+i-p) by omega,
        w.same _ (by omega) (by omega) (out _ (by omega) (by omega))]
  · apply ext_bytes
    · simp only [ByteArray.size_extract]; omega
    · intro i k
      simp only [ByteArray.size_extract] at k; omega

theorem findZero_moved {b c : ByteArray} : ∀ {p s z r s' : Nat}, findZero b p s = z → z < s → r+(z-p) < s' →
    (∀ i, p ≤ i → i ≤ z → bytes c (r+(i-p)) = bytes b i) → findZero c r s' = r+(z-p) := by
  intro p s
  fun_induction findZero b p s with
  | case1 p lt zero =>
    intro z r s' e l l' same
    subst e
    have here := same p (Nat.le_refl _) (Nat.le_refl _)
    have here : c.get! r = b.get! p := UInt8.toNat_inj.mp (by rw [get_bytes,get_bytes]; simpa using here)
    unfold findZero
    rw [here]
    have : r < s' := by omega
    simp only [this,zero,ite_true]; omega
  | case2 p lt other ih =>
    intro z r s' e l l' same
    have low : p+1 ≤ z := by rw [← e]; exact (findZero_exact b lt).1
    have here := same p (Nat.le_refl _) (by omega)
    have here : c.get! r = b.get! p := UInt8.toNat_inj.mp (by rw [get_bytes,get_bytes]; simpa using here)
    unfold findZero
    rw [here]
    have : r < s' := by omega
    simp only [this,other,ite_true]
    refine (ih (r := r+1) (s' := s') e l (by omega) fun i k m => ?_).trans (by omega)
    have := same i (by omega) m
    rwa [show r+1+(i-(p+1)) = r+(i-p) by omega]
  | case3 => intro z r s' e l; omega

/-- A name that ends in its record. -/
theorem Moved.text (w : Moved b c p stop r hole) {q : Nat} (low : p ≤ q) (high : q ≤ stop) (ends : q+(CoreLink.text b q (stop-q)).toList.length+1 ≤ stop)
    (out : ∀ i, q ≤ i → i < q+(CoreLink.text b q (stop-q)).toList.length+1 → ¬ hole i) : CoreLink.text c (r+(q-p)) (r+(stop-p)-(r+(q-p))) = CoreLink.text b q (stop-q) := by
  have := w.inside; have := w.room
  unfold CoreLink.text at ends out ⊢
  rw [show min b.size (q+(stop-q)) = stop by omega] at ends out ⊢
  rw [show min c.size (r+(q-p)+(r+(stop-p)-(r+(q-p)))) = r+(stop-p) by omega]
  have low' := findZero_exact b high
  rw [spell_length] at ends out
  simp only [ByteArray.size_extract] at ends out
  have found : findZero c (r+(q-p)) (r+(stop-p)) = r+(q-p)+(findZero b q stop-q) :=
    findZero_moved rfl (by omega) (by omega) fun i k m => by
      rw [show r+(q-p)+(i-q) = r+(i-p) by omega]; exact w.same i (by omega) (by omega) (out i k (by omega))
  rw [found,show r+(q-p)+(findZero b q stop-q) = r+(findZero b q stop-p) by omega,w.extract low low'.2.1 fun i k m => out i k (by omega)]

/-! ## CIEs -/

/-- Where the pointer to the personality function is, by the letters from there on. None if there isn't one pointer. -/
def pointerAt : List Char → Nat → Option Nat
  | 'P' :: l, q => if l.contains 'P' then none else some (q+1)
  | 'R' :: l, q | 'L' :: l, q => pointerAt l (q+1)
  | _ :: l, q => pointerAt l q
  | [], _ => none

/-- The bytes of a pointer. -/
def Spans (b : ByteArray) (y i : Nat) : Prop := ∃ n, width ((b.get! (y-1)).toNat%16) = .ok n ∧ y ≤ i ∧ i < y+n

theorem value_fits {e q a s v z : Nat} (ok : value b e q a s = .ok (v,z)) : ∃ n, width (e%16) = .ok n ∧ z = q+n ∧ z ≤ s ∧ 0 < n := by
  unfold value at ok
  simp only [bind_ok,require_ok,decide_eq_true_eq] at ok
  obtain ⟨n,size,_,fit,ok⟩ := ok
  refine ⟨n,size,?_⟩
  have := width_pos size
  split at ok <;> cases ok <;> exact ⟨rfl,fit,this⟩

/-- Where the record ends doesn't matter if the pointer lies in it. -/
theorem value_within {e q a s s' v z : Nat} (ok : value b e q a s = .ok (v,z)) (fit : z ≤ s') : value b e q a s' = .ok (v,z) := by
  obtain ⟨n,size,is,_,_⟩ := value_fits ok
  unfold value at ok ⊢
  simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
  obtain ⟨m,size',_,_,ok⟩ := ok
  rw [size] at size'; cases size'
  exact ⟨n,size,(),by omega,ok⟩

/-- The letters after the pointer to the personality function, or all of them if there is none. -/
theorem letters_moved {t t' : Table} (w : Moved b c p stop r hole) {x : Nat} (inside : x ≤ stop) : ∀ {l : List Char} {m m' out : Common} {q z : Nat}, p ≤ q → 'P' ∉ l →
    (∀ i, q ≤ i → i < x → ¬ hole i) → m' = {m with personality := m'.personality} → l.foldlM (letter b t x) (m,q) = .ok (out,z) →
    l.foldlM (letter c t' (r+(x-p))) (m',r+(q-p)) = .ok ({out with personality := m'.personality},r+(z-p)) ∧ out.personality = m.personality
  | [], m, m', out, q, z, _, _, _, same, ok => by cases ok; exact ⟨by rw [← same]; rfl,rfl⟩
  | a :: l, m, m', out, q, z, low, plain, clear, same, ok => by
    simp only [List.foldlM_cons,bind_ok] at ok ⊢
    obtain ⟨⟨m₁,q₁⟩,one,rest⟩ := ok
    have none' : 'P' ∉ l := fun h => plain (List.mem_cons_of_mem _ h)
    have notP : a ≠ 'P' := fun h => plain (h ▸ List.mem_cons_self)
    unfold letter at one ⊢
    simp only at one ⊢
    split at one
    · simp only [bind_ok,require_ok,decide_eq_true_eq] at one ⊢
      obtain ⟨_,lt,e⟩ := one
      cases e
      obtain ⟨again,is⟩ := letters_moved (t' := t') w inside (m := {m with pointer := (b.get! q).toNat}) (m' := {m' with pointer := (b.get! q).toNat}) (q := q+1) (by omega) none'
        (fun i l => clear i (by omega)) (by rw [same]) rest
      refine ⟨⟨_,⟨(),by omega,rfl⟩,?_⟩,is⟩
      rw [w.get low (by omega) (clear q (Nat.le_refl _) lt),show r+(q-p)+1 = r+(q+1-p) by omega]; exact again
    · simp only [bind_ok,require_ok,decide_eq_true_eq] at one ⊢
      obtain ⟨_,lt,e⟩ := one
      cases e
      obtain ⟨again,is⟩ := letters_moved (t' := t') w inside (m := {m with lsda := (b.get! q).toNat}) (m' := {m' with lsda := (b.get! q).toNat}) (q := q+1) (by omega) none'
        (fun i l => clear i (by omega)) (by rw [same]) rest
      refine ⟨⟨_,⟨(),by omega,rfl⟩,?_⟩,is⟩
      rw [w.get low (by omega) (clear q (Nat.le_refl _) lt),show r+(q-p)+1 = r+(q+1-p) by omega]; exact again
    · exact absurd rfl notP
    · cases one; obtain ⟨again,is⟩ := letters_moved (t' := t') w inside low none' clear same rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one; obtain ⟨again,is⟩ := letters_moved (t' := t') w inside low none' clear same rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one; obtain ⟨again,is⟩ := letters_moved (t' := t') w inside low none' clear same rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one

theorem pointer_after : ∀ {l : List Char} {q y : Nat}, pointerAt l q = some y → q < y := by
  intro l q
  fun_induction pointerAt l q with
  | case1 => intro y h; cases h
  | case2 => intro y h; cases h; omega
  | case3 _ _ ih => intro y h; have := ih h; omega
  | case4 _ _ ih => intro y h; have := ih h; omega
  | case5 _ _ _ _ _ _ ih => intro y h; exact ih h
  | case6 => intro y h; cases h

/-- All letters. The linker wrote only the pointer, and `a` is what it reads as now. -/
theorem person_moved {t t' : Table} (w : Moved b c p stop r hole) {x y a z' : Nat} (inside : x ≤ stop) : ∀ {l : List Char} {m out : Common} {q z : Nat}, p ≤ q → pointerAt l q = some y →
    (∀ i, q ≤ i → i < x → hole i → Spans b y i) → value c (b.get! (y-1)).toNat (r+(y-p)) (t'.address+(r+(y-p)-t'.offset)) c.size = .ok (a,z') →
    l.foldlM (letter b t x) (m,q) = .ok (out,z) → l.foldlM (letter c t' (r+(x-p))) (m,r+(q-p)) = .ok ({out with personality := some a},r+(z-p)) ∧ out.personality.isSome = true
  | [], m, out, q, z, _, at_, _, _, _ => by cases at_
  | d :: l, m, out, q, z, low, at_, only, reads, ok => by
    simp only [List.foldlM_cons,bind_ok] at ok ⊢
    obtain ⟨⟨m₁,q₁⟩,one,rest⟩ := ok
    unfold letter at one ⊢
    simp only at one ⊢
    split at one
    · simp only [bind_ok,require_ok,decide_eq_true_eq] at one ⊢
      obtain ⟨_,lt,e⟩ := one
      cases e
      have at' : pointerAt l (q+1) = some y := at_
      obtain ⟨again,is⟩ := person_moved (t' := t') w inside (m := {m with pointer := (b.get! q).toNat}) (q := q+1) (by omega) at' (fun i l => only i (by omega)) reads rest
      refine ⟨⟨_,⟨(),by omega,rfl⟩,?_⟩,is⟩
      rw [w.get low (by omega) fun h => by obtain ⟨_,_,_,_⟩ := only q (Nat.le_refl _) lt h; have := pointer_after at'; omega,show r+(q-p)+1 = r+(q+1-p) by omega]; exact again
    · simp only [bind_ok,require_ok,decide_eq_true_eq] at one ⊢
      obtain ⟨_,lt,e⟩ := one
      cases e
      have at' : pointerAt l (q+1) = some y := at_
      obtain ⟨again,is⟩ := person_moved (t' := t') w inside (m := {m with lsda := (b.get! q).toNat}) (q := q+1) (by omega) at' (fun i l => only i (by omega)) reads rest
      refine ⟨⟨_,⟨(),by omega,rfl⟩,?_⟩,is⟩
      rw [w.get low (by omega) fun h => by obtain ⟨_,_,_,_⟩ := only q (Nat.le_refl _) lt h; have := pointer_after at'; omega,show r+(q-p)+1 = r+(q+1-p) by omega]; exact again
    · simp only [bind_ok,require_ok,decide_eq_true_eq] at one ⊢
      obtain ⟨_,lt,_,ptr,⟨v,n⟩,val,e⟩ := one
      cases e
      simp only [pointerAt] at at_
      split at at_
      · cases at_
      next none =>
      cases at_
      rw [w.get low (by omega) fun h => by obtain ⟨_,_,_,_⟩ := only q (Nat.le_refl _) lt h; omega]
      obtain ⟨k,wide,rfl,fits,_⟩ := value_fits val
      simp only [Nat.add_sub_cancel] at reads only
      obtain ⟨k',wide',rfl,fits',_⟩ := value_fits reads
      rw [wide] at wide'; cases wide'
      obtain ⟨again,is⟩ := letters_moved (t' := t') w inside (m := {m with personality := some v}) (m' := {m with personality := some a}) (q := q+1+k) (by omega) (by simpa using none)
        (fun i l u h => by
          obtain ⟨n,wide',_,_⟩ := only i (by omega) u h
          simp only [Nat.add_sub_cancel] at wide'
          rw [wide] at wide'; cases wide'; omega) rfl rest
      refine ⟨⟨_,⟨(),by omega,(),ptr,(a,r+(q+1-p)+k),?_,rfl⟩,?_⟩,by rw [is]; rfl⟩
      · rw [show r+(q-p)+1 = r+(q+1-p) by omega]; exact value_within reads (by omega)
      · rw [show r+(q+1-p)+k = r+(q+1+k-p) by omega]; exact again
    · cases one
      obtain ⟨again,is⟩ := person_moved (t' := t') w inside low (l := l) (by simpa [pointerAt] using at_) only reads rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one
      obtain ⟨again,is⟩ := person_moved (t' := t') w inside low (l := l) (by simpa [pointerAt] using at_) only reads rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one
      obtain ⟨again,is⟩ := person_moved (t' := t') w inside low (l := l) (by simpa [pointerAt] using at_) only reads rest; exact ⟨⟨_,rfl,again⟩,is⟩
    · cases one

/-- The letter for a personality function names one. -/
theorem letters_name {t : Table} {x : Nat} : ∀ {l : List Char} {m out : Common} {q z : Nat}, l.foldlM (letter b t x) (m,q) = .ok (out,z) →
    'P' ∈ l ∨ m.personality.isSome = true → out.personality.isSome = true
  | [], m, out, q, z, ok, h => by cases ok; simpa using h
  | d :: l, m, out, q, z, ok, h => by
    simp only [List.foldlM_cons,bind_ok] at ok
    obtain ⟨⟨m₁,q₁⟩,one,rest⟩ := ok
    refine letters_name rest ?_
    by_cases inside : 'P' ∈ l
    · exact .inl inside
    refine .inr ?_
    unfold letter at one
    simp only at one
    split at one
    · simp only [bind_ok] at one; obtain ⟨_,_,e⟩ := one; cases e; simpa [inside] using h
    · simp only [bind_ok] at one; obtain ⟨_,_,e⟩ := one; cases e; simpa [inside] using h
    · simp only [bind_ok] at one; obtain ⟨_,_,_,_,_,_,e⟩ := one; cases e; rfl
    · cases one; simpa [inside] using h
    · cases one; simpa [inside] using h
    · cases one; simpa [inside] using h
    · cases one

/-- The pointer lies in the letters' data. -/
theorem person_fits {t : Table} {x y : Nat} : ∀ {l : List Char} {m out : Common} {q z : Nat}, l.foldlM (letter b t x) (m,q) = .ok (out,z) → pointerAt l q = some y →
    ∃ n, width ((b.get! (y-1)).toNat%16) = .ok n ∧ y+n ≤ x
  | [], _, _, _, _, _, at_ => by cases at_
  | d :: l, m, out, q, z, ok, at_ => by
    simp only [List.foldlM_cons,bind_ok] at ok
    obtain ⟨⟨m₁,q₁⟩,one,rest⟩ := ok
    unfold letter at one
    simp only at one
    split at one
    · simp only [bind_ok] at one; obtain ⟨_,_,e⟩ := one; cases e; exact person_fits rest at_
    · simp only [bind_ok] at one; obtain ⟨_,_,e⟩ := one; cases e; exact person_fits rest at_
    · simp only [bind_ok] at one; obtain ⟨_,_,_,_,⟨v,n⟩,val,e⟩ := one; cases e
      simp only [pointerAt] at at_
      split at at_ <;> cases at_
      obtain ⟨n,wide,rfl,fits,_⟩ := value_fits val
      exact ⟨n,by simpa using wide,fits⟩
    · cases one; exact person_fits rest (by simpa [pointerAt] using at_)
    · cases one; exact person_fits rest (by simpa [pointerAt] using at_)
    · cases one; exact person_fits rest (by simpa [pointerAt] using at_)
    · cases one

theorem Moved.register (w : Moved b c p stop r hole) {q z : Nat} {v : UInt8} (low : p ≤ q) (ok : Frames.register b v stop q = .ok z) (out : ∀ i, q ≤ i → i < z → i < stop → ¬ hole i) :
    Frames.register c v (r+(stop-p)) (r+(q-p)) = .ok (r+(z-p)) ∧ q < z := by
  unfold Frames.register at ok ⊢
  split
  next one => simp only [one,ite_true] at ok; cases ok; exact ⟨by congr 1; omega,by omega⟩
  next one =>
    simp only [one] at ok
    cases run : Frames.leb b stop q with
    | error e => rw [run] at ok; cases ok
    | ok x =>
      rw [run] at ok; cases ok
      have fits := within_fits run
      obtain ⟨again,lt,_⟩ := w.leb low (v := x.1) (z := x.2) run fun i l u => out i l u (by omega)
      exact ⟨by rw [again]; rfl,lt⟩

theorem pointer_named : ∀ {l : List Char} {q y : Nat}, pointerAt l q = some y → 'P' ∈ l := by
  intro l q
  fun_induction pointerAt l q with
  | case1 => intro y h; cases h
  | case2 => intro y h; exact List.mem_cons_self
  | case3 _ _ ih => intro y h; exact List.mem_cons_of_mem _ (ih h)
  | case4 _ _ ih => intro y h; exact List.mem_cons_of_mem _ (ih h)
  | case5 _ _ _ _ _ _ ih => intro y h; exact List.mem_cons_of_mem _ (ih h)
  | case6 => intro y h; cases h

/-- Where a CIE has the pointer to its personality function. -/
def personAt (b : ByteArray) (p stop : Nat) : Option Nat :=
  let letters := (CoreLink.text b (p+1) (stop-p-1)).toList
  let place : Result (Option Nat) := do
    let (_,q) ← leb b stop (p+letters.length+2)
    let (_,q) ← (getSigned 64).within stop b q
    let q ← register b (b.get! p) stop q
    let (_,q) ← leb b stop q
    return pointerAt letters.tail q
  match place with | .ok o => o | .error _ => none

/-- **A CIE that was moved.** Only the address of its personality function's cell differs. -/
theorem common_moved {t t' : Table} {m : Common} (w : Moved b c p stop r hole) (ok : common b t p stop = .ok m)
    (only : ∀ i, p ≤ i → i < stop → hole i → ∃ y, personAt b p stop = some y ∧ Spans b y i)
    (person : match m.personality with
      | none => m' = m
      | some _ => ∃ y a z, personAt b p stop = some y ∧ value c (b.get! (y-1)).toNat (r+(y-p)) (t'.address+(r+(y-p)-t'.offset)) c.size = .ok (a,z) ∧
        m' = {m with personality := some a}) : common c t' r (r+(stop-p)) = .ok m' := by
  unfold common at ok ⊢
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨lt,version⟩,_,ends,⟨f,q⟩,first,⟨g,q'⟩,second,q'',third,ok⟩ := ok
  simp only at second third ok
  generalize letters_ : (CoreLink.text b (p+1) (stop-p-1)).toList = letters at *
  have own : Grown b b p stop stop := ⟨w.inside,w.inside,Nat.le_refl _,fun _ _ _ => rfl,fun _ _ _ => by omega⟩
  -- Which bytes the linker did not touch: all before the letters' data, and all if there is no such data.
  have low₁ : p+letters.length+2 < q ∧ q ≤ stop := by
    have := (within_grown (last := stop) (c := b) (p := p) (steady_unsigned 64) own (by omega) first).2
    exact this
  have low₂ : q < q' ∧ q' ≤ stop :=
    (within_grown (last := stop) (c := b) (p := p) (steady_signed 64) own (by omega) second).2
  have low₃ : q' < q'' := (register_grown (last := stop) (c := b) (p := p) own (by omega) third).2
  -- What the image has, if the linker wrote nothing before the letters' data.
  have front : (∀ i, p ≤ i → i < q'' → i < stop → ¬ hole i) → (c.get! r = b.get! p ∧ (CoreLink.text c (r+1) (r+(stop-p)-r-1)).toList = letters ∧
      leb c (r+(stop-p)) (r+letters.length+2) = .ok (f,r+(q-p)) ∧ (getSigned 64).within (r+(stop-p)) c (r+(q-p)) = .ok (g,r+(q'-p)) ∧
      register c (b.get! p) (r+(stop-p)) (r+(q'-p)) = .ok (r+(q''-p))) := fun clear => by
    refine ⟨by simpa using w.get (Nat.le_refl p) lt (clear p (Nat.le_refl _) (by omega) lt),?_,?_,?_,?_⟩
    · have := w.text (q := p+1) (by omega) (by omega) (by rw [show stop-(p+1) = stop-p-1 by omega,letters_]; omega)
        (by rw [show stop-(p+1) = stop-p-1 by omega,letters_]; exact fun i l u => clear i (by omega) (by omega) (by omega))
      rw [show r+(p+1-p) = r+1 by omega,show r+(stop-p)-(r+1) = r+(stop-p)-r-1 by omega,show stop-(p+1) = stop-p-1 by omega] at this
      rw [this,letters_]
    · have := (w.leb (by omega) first fun i l u => clear i (by omega) (by omega) (by omega)).1
      rwa [show r+(p+letters.length+2-p) = r+letters.length+2 by omega] at this
    · exact (w.within (movable_signed 64) (by omega) second fun i l u => clear i (by omega) (by omega) (by omega)).1
    · exact (w.register (by omega) third fun i l u => clear i (by omega) u).1
  have room := w.room
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq]
  split at ok
  next empty =>
    have nowhere : personAt b p stop = none := by
      unfold personAt
      rw [letters_,List.isEmpty_iff.mp empty]
      simp only [pointerAt,List.tail_nil]
      split
      next o h => simp only [bind_ok] at h; obtain ⟨_,_,_,_,_,_,_,_,e⟩ := h; cases e; rfl
      next => rfl
    cases ok
    have clear : ∀ i, p ≤ i → i < stop → ¬ hole i := fun i l u h => by obtain ⟨_,at_,_⟩ := only i l u h; rw [nowhere] at at_; cases at_
    obtain ⟨one,two,three,four,five⟩ := front fun i l _ u => clear i l u
    cases person
    refine ⟨(),⟨by omega,by rw [one]; exact version⟩,(),by rw [two]; omega,(f,r+(q-p)),by rw [two]; exact three,(g,r+(q'-p)),four,r+(q''-p),by rw [one]; exact five,?_⟩
    simp only [two,empty,ite_true]
    rw [← w.extract (x := p+letters.length+2) (by omega) (Nat.le_refl _) fun i l u => clear i (by omega) u,show r+(p+letters.length+2-p) = r+letters.length+2 by omega]
    rfl
  next some_ =>
    simp only [bind_ok,require_ok,decide_eq_true_eq] at ok
    obtain ⟨_,z,⟨n,start⟩,data,_,inside,⟨out,e⟩,all,is⟩ := ok
    cases is
    simp only at inside all
    have low₄ : q'' < start ∧ start ≤ stop := (leb_grown own (by omega) data).2
    have here : personAt b p stop = pointerAt letters.tail start := by
      unfold personAt
      simp only [letters_]
      rw [first]; simp only [Bind.bind,Except.bind,second,third,data]; rfl
    have clear : ∀ i, p ≤ i → i < start → ¬ hole i := fun i l u h => by
      obtain ⟨y,at_,_,_,_,_⟩ := only i l (by omega) h
      rw [here] at at_
      have := pointer_after at_; omega
    obtain ⟨one,two,three,four,five⟩ := front fun i l u _ => clear i l (by omega)
    have data := (w.leb (by omega) data fun i l u => clear i (by omega) u).1
    have ends' : r+(start-p)+n = r+(start+n-p) := by omega
    refine ⟨(),⟨by omega,by rw [one]; exact version⟩,(),by rw [two]; omega,(f,r+(q-p)),by rw [two]; exact three,(g,r+(q'-p)),four,r+(q''-p),by rw [one]; exact five,?_⟩
    simp only [two,some_,ite_false,Bool.false_eq_true]
    simp only [bind_ok,require_ok,decide_eq_true_eq]
    have program : c.extract (r+letters.length+2) (r+(start-p)-1) ++ c.extract (r+(start-p)+n) (r+(stop-p)) = b.extract (p+letters.length+2) (start-1) ++ b.extract (start+n) stop := by
      rw [← w.extract (x := p+letters.length+2) (y := start-1) (by omega) (by omega) fun i l u => clear i (by omega) (by omega),
        ← w.extract (x := start+n) (by omega) (Nat.le_refl _) fun i l u h => by
          obtain ⟨y,at_,k,wide,_,high⟩ := only i (by omega) u h
          rw [here] at at_
          obtain ⟨k',wide',fits⟩ := person_fits all at_
          rw [wide] at wide'; cases wide'; omega,
        show r+(p+letters.length+2-p) = r+letters.length+2 by omega,show r+(start-1-p) = r+(start-p)-1 by omega,ends']
    have named := letters_name all
    split at person
    next _ bare =>
      subst person
      have bare : out.personality = none := bare
      have plain : 'P' ∉ letters.tail := fun h => by have := named (.inl h); rw [bare] at this; cases this
      have nowhere : personAt b p stop = none := by
        rw [here]
        cases e : pointerAt letters.tail start with
        | none => rfl
        | some y => exact absurd (pointer_named e) plain
      obtain ⟨again,_⟩ := letters_moved (t' := t') w inside (m' := ⟨0,255,none,true,.empty⟩) (q := start) (by omega) plain (fun i l u h => by
        obtain ⟨_,at_,_⟩ := only i (by omega) (by omega) h; rw [nowhere] at at_; cases at_) rfl all
      refine ⟨(),z,(n,r+(start-p)),data,(),by simp only; omega,_,by simp only; rw [ends']; exact again,?_⟩
      simp only [program]
      rw [bare]; exact congrArg Except.ok (by rw [← bare])
    next v named_ =>
      obtain ⟨y,a,z',at_,reads,rfl⟩ := person
      rw [here] at at_
      obtain ⟨again,_⟩ := person_moved (t' := t') w inside (q := start) (by omega) at_ (fun i l u h => by
        obtain ⟨y',at',span⟩ := only i (by omega) (by omega) h
        rw [here,at_] at at'; cases at'; exact span) reads all
      refine ⟨(),z,(n,r+(start-p)),data,(),by simp only; omega,_,by simp only; rw [ends']; exact again,?_⟩
      simp only [program]; rfl

end MachoLink.Runtime.Frames

/-! ## What the Lean linker takes from a record -/
namespace MachoLink.Frames
open CoreLink

/-- Symbol `i` stands for the address that the pointer at `p` of section `k` leads to. -/
def Points (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (symbols : Array Symbol) (p w i : Nat) : Prop :=
  ∃ (d : Int) (j v : Nat) (s : Section), distance f f.sections[k]! fixups p w = .ok d ∧ (v : Int) = (f.sections[k]!).address+p+d ∧
    symbols[i]? = some (mark j v) ∧ f.sections[j]? = some s ∧ s.address ≤ v ∧ v < s.address+s.size

theorem Points.later {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {p w i : Nat} (h : Points f k fixups x.symbols p w i) (before : x.Before y) :
    Points f k fixups y.symbols p w i := by
  obtain ⟨d,j,v,s,a,b,c,rest⟩ := h
  exact ⟨d,j,v,s,a,b,before.at_ _ _ c,rest⟩

theorem point_told {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {p e i : Nat} (run : x.point f k fixups p e = .ok (y,i)) :
    y.records = x.records ∧ y.commons = x.commons ∧ e/16 = 1 ∧ ∃ w, Runtime.Frames.width (e%16) = .ok w ∧ Points f k fixups y.symbols p w i := by
  have before := State.point_before run
  unfold State.point State.find at run
  simp only [bind_ok,require_ok,beq_iff_eq] at run
  obtain ⟨w,wide,_,base,d,far,⟨z,target⟩,find,run⟩ := run
  split at find
  case h_2 => cases find
  next j found =>
  cases find; cases run
  obtain ⟨lt,inside,-⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  simp only [Bool.and_eq_true,decide_eq_true_eq] at inside
  refine ⟨rfl,rfl,base,w,wide,d,j,(((f.sections[k]!).address+p+d : Int)).toNat,f.sections[j],far,by omega,?_,Array.getElem?_eq_getElem lt,by omega,by omega⟩
  simp [State.name,State.relate,Array.getElem?_push]

/-- What the record says after the length of the function's code: where its table for exceptions is, if it has one, and where the program starts. -/
def Tail (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (symbols : Array Symbol) (c : Runtime.Frames.Common) (next after : Nat) (lsda : Option Nat) (rest : Nat) : Prop :=
  (c.augmented = false ∧ lsda = none ∧ rest = after) ∨ c.augmented = true ∧ ∃ n q, Runtime.Frames.leb (f.sections[k]!).data next after = .ok (n,q) ∧ rest = q+n ∧
    ((c.lsda = 255 ∧ lsda = none) ∨ c.lsda ≠ 255 ∧ ∃ w, Runtime.Frames.width (c.lsda%16) = .ok w ∧
      ((fixups.contains q = false ∧ field (f.sections[k]!).data q w = .ok 0 ∧ lsda = none) ∨ c.lsda/16 = 1 ∧ ∃ i, lsda = some i ∧ Points f k fixups symbols q w i))

/-- **What the Lean linker takes from the record of a function**, from `p` to `next`, whose CIE is `c`. -/
structure Told (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (symbols : Array Symbol) (c : Common) (p next : Nat) (r : FrameRecord) : Prop where
  here : r.section_ = k ∧ r.start = p ∧ r.personality = c.personality
  base : c.contents.pointer/16 = 1
  body : ∃ w rest, Runtime.Frames.width (c.contents.pointer%16) = .ok w ∧ Points f k fixups symbols (p+8) w r.function ∧ fixups.contains (p+8+w) = false ∧
    field (f.sections[k]!).data (p+8+w) w = .ok r.length ∧ Tail f k fixups symbols c.contents next (p+8+w+w) r.lsda rest ∧ p+8+w+w ≤ next ∧ rest ≤ next ∧
    r.program = c.contents.program ++ (f.sections[k]!).data.extract rest next

theorem frame_told {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {p next : Nat} (run : x.frame f k fixups p next = .ok y) :
    ∃ (back : Int) (c : Common) (r : FrameRecord), distance f f.sections[k]! fixups (p+4) 4 = .ok back ∧ 0 ≤ (p+4 : Int)-back ∧ x.commons[((p+4 : Int)-back).toNat]? = some c ∧
      y.records = x.records.push r ∧ y.commons = x.commons ∧ Told f k fixups y.symbols c p next r := by
  unfold State.frame at run
  obtain ⟨back,far,run⟩ := bind_ok.mp run
  simp only at run
  split at run
  case h_2 => cases run
  next c found =>
  split at found
  · cases found
  next low =>
  obtain ⟨w,wide,run⟩ := bind_ok.mp run
  obtain ⟨⟨z,function⟩,first,run⟩ := bind_ok.mp run
  obtain ⟨records,commons,base,w',wide',start⟩ := point_told first
  rw [wide] at wide'; cases wide'
  obtain ⟨_,bare,run⟩ := bind_ok.mp run
  have bare := require_ok.mp bare
  obtain ⟨length,size,run⟩ := bind_ok.mp run
  suffices ∃ r, y.records = z.records.push r ∧ y.commons = z.commons ∧ Told f k fixups y.symbols c p next r by
    obtain ⟨r,a,b,told⟩ := this
    exact ⟨back,c,r,far,by omega,found,by rw [a,records]; rfl,by rw [b,commons]; rfl,told⟩
  split at run
  next grown =>
    obtain ⟨⟨n,q⟩,data,run⟩ := bind_ok.mp run
    simp only at run
    split at run
    next some_ =>
      have some_ : c.contents.lsda ≠ 255 := by simpa using some_
      obtain ⟨w₂,wide₂,run⟩ := bind_ok.mp run
      obtain ⟨test,is,run⟩ := bind_ok.mp run
      split at run
      · next leads =>
        obtain ⟨⟨u,target⟩,second,run⟩ := bind_ok.mp run
        obtain ⟨records',commons',base',w₃,wide₃,table⟩ := point_told second
        rw [wide₂] at wide₃; cases wide₃
        obtain ⟨_,fits,run⟩ := bind_ok.mp run
        have fits := require_ok.mp fits
        simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
        cases run
        exact ⟨_,by rw [records'],commons',⟨rfl,rfl,rfl⟩,base,w,q+n,wide,start.later (State.point_before second),by simpa using bare,size,
          .inr ⟨grown,n,q,data,rfl,.inr ⟨some_,w₂,wide₂,.inr ⟨base',target,rfl,table⟩⟩⟩,fits.1,fits.2,rfl⟩
      · next zero =>
        obtain ⟨_,fits,run⟩ := bind_ok.mp run
        have fits := require_ok.mp fits
        simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
        cases run
        simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Bool.not_eq_true,Decidable.not_not] at zero
        have empty : fixups.contains q = false ∧ field (f.sections[k]!).data q w₂ = .ok 0 := ⟨zero.1,by rw [is,zero.2]⟩
        exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl⟩,base,w,q+n,wide,start,by simpa using bare,size,.inr ⟨grown,n,q,data,rfl,.inr ⟨some_,w₂,wide₂,.inl ⟨empty.1,empty.2,rfl⟩⟩⟩,fits.1,fits.2,rfl⟩
    next none =>
      obtain ⟨_,fits,run⟩ := bind_ok.mp run
      have fits := require_ok.mp fits
      simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
      cases run
      exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl⟩,base,w,q+n,wide,start,by simpa using bare,size,.inr ⟨grown,n,q,data,rfl,.inl ⟨by simpa using none,rfl⟩⟩,fits.1,fits.2,rfl⟩
  next plain =>
    obtain ⟨_,fits,run⟩ := bind_ok.mp run
    have fits := require_ok.mp fits
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    cases run
    exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl⟩,base,w,_,wide,start,by simpa using bare,size,.inl ⟨by simpa using plain,rfl,rfl⟩,fits.1,fits.2,rfl⟩

/-! ## Records of functions -/

/-- The bytes that a linker fills in in a record: the pointers to the function and to its table for exceptions. The way to the CIE is before them. -/
def Filled (b : ByteArray) (c : Runtime.Frames.Common) (p next : Nat) (lsda : Option Nat) (i : Nat) : Prop :=
  ∃ w, Runtime.Frames.width (c.pointer%16) = .ok w ∧ ((p+8 ≤ i ∧ i < p+8+w) ∨
    lsda.isSome = true ∧ ∃ n q w', Runtime.Frames.leb b next (p+8+w+w) = .ok (n,q) ∧ Runtime.Frames.width (c.lsda%16) = .ok w' ∧ q ≤ i ∧ i < q+w')

open Runtime.Frames in
theorem number_low (b : ByteArray) : ∀ n p, Relr.Elf.number b p n < 256^n
  | 0, _ => by simp [Relr.Elf.number,Relr.Store.read,Relr.value]
  | n+1, p => by
    rw [MachoLink.Tables.number_succ,Nat.pow_succ]
    have := number_low b n (p+1)
    have : Relr.Elf.bytes b p < 256 := by rw [← get_bytes]; exact UInt8.toNat_lt _
    omega

theorem width_most {e n : Nat} (h : Runtime.Frames.width e = .ok n) : n = 8 ∨ n = 4 ∨ n = 2 := by
  unfold Runtime.Frames.width at h
  split at h <;> cases h <;> simp

open Runtime.Frames in
/-- A plain number. -/
theorem value_number {b : ByteArray} {e q s w : Nat} (small : e < 8) (wide : width (e%16) = .ok w) (fit : q+w ≤ s) : value b e q 0 s = .ok (Relr.Elf.number b q w,q+w) := by
  have low : Relr.Elf.number b q w < 2^64 := by
    have := number_low b w q
    rcases width_most wide with rfl | rfl | rfl <;> omega
  unfold value
  simp only [bind_ok,require_ok,decide_eq_true_eq]
  refine ⟨w,wide,(),fit,?_⟩
  have : ¬ e%16 ≥ 8 := by omega
  rw [show e/16%8 = 0 by omega]
  simp only [this,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt low]; rfl

open Runtime.Frames in
/-- The number in a pointer that counts from its own field, if it does not lead back there. -/
theorem value_raw {b : ByteArray} {e q s s' at_ a z : Nat} (base : e/16 = 1) (ok : value b e q at_ s = .ok (a,z)) (away : a ≠ at_%2^64) (fit : z ≤ s') :
    ∃ raw, value b (e%16) q 0 s' = .ok (raw,z) ∧ raw ≠ 0 := by
  unfold value at ok ⊢
  simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
  obtain ⟨w,wide,_,_,ok⟩ := ok
  rw [show e/16%8 = 1 by omega] at ok
  rw [show e%16%16 = e%16 by omega,show e%16/16%8 = 0 by omega]
  cases ok
  refine ⟨_,⟨w,wide,(),fit,rfl⟩,fun zero => away ?_⟩
  have back : ∀ raw : Nat, raw%2^64 = 0 → (raw+at_)%2^64 = at_%2^64 := fun raw h => by omega
  exact back _ zero

open Runtime.Frames in
/-- A pointer that is zero. -/
theorem value_zero {b : ByteArray} {e q s w : Nat} (small : e < 16) (wide : width e = .ok w) (fit : q+w ≤ s) (zero : Relr.Elf.number b q w = 0) : value b e q 0 s = .ok (0,q+w) := by
  unfold value
  simp only [bind_ok,require_ok,decide_eq_true_eq]
  refine ⟨w,by rwa [Nat.mod_eq_of_lt small],(),fit,?_⟩
  have : ¬ 0 ≥ 2^(8*w-1) := by have := Nat.two_pow_pos (8*w-1); omega
  rw [show e/16%8 = 0 by omega,zero]
  simp only [this,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]; rfl

theorem field_number {b : ByteArray} {p n v : Nat} (h : field b p n = .ok v) : v = Relr.Elf.number b p n := by
  unfold field at h
  split at h <;> cases h; rfl

open Runtime.Frames in
/-- **The record of a function that was moved**, from `p` in the object to `m` in the file. The unwinder reads what the Lean linker took from the object, if
the pointers lead to `start` and `table`. `c'` is the CIE in the file. -/
theorem frame_moved {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {symbols : Array Symbol} {c : Common} {p next : Nat} {r : FrameRecord} (told : Told f k fixups symbols c p next r)
    {b : ByteArray} {t : Runtime.Table} {c' : Runtime.Frames.Common} (cie : c' = {c.contents with personality := c'.personality}) {m start : Nat}
    (moved : Moved (f.sections[k]!).data b (p+8) next (m+8) (Filled (f.sections[k]!).data c.contents p next r.lsda))
    (first : ∃ z, value b c.contents.pointer (m+8) (t.address+(m+8-t.offset)) b.size = .ok (start,z)) (some_ : 0 < r.length) (room : start+r.length ≤ 2^64)
    -- The data that the augmentation has begins with the pointer to the table.
    (long : c.contents.augmented = true → c.contents.lsda ≠ 255 → ∀ w n q w', width (c.contents.pointer%16) = .ok w → leb (f.sections[k]!).data next (p+8+w+w) = .ok (n,q) →
      width (c.contents.lsda%16) = .ok w' → w' ≤ n)
    {table : Option Nat} (second : match r.lsda with
      | none => table = none
      | some _ => ∃ a, table = some a ∧ ∀ w n q, width (c.contents.pointer%16) = .ok w → leb (f.sections[k]!).data next (p+8+w+w) = .ok (n,q) →
        (∃ z, value b c.contents.lsda (m+(q-p)) (t.address+(m+(q-p)-t.offset)) b.size = .ok (a,z)) ∧ a ≠ (t.address+(m+(q-p)-t.offset))%2^64) :
    frame b t c' (m+8) (m+(next-p)) = .ok ⟨start,start+r.length,c'.personality,table,r.program⟩ := by
  obtain ⟨w,rest,wide,-,-,size,tail,fits,fits',program⟩ := told.body
  obtain ⟨z,first⟩ := first
  obtain ⟨w₀,wide₀,rfl,_,pos⟩ := value_fits first
  rw [wide] at wide₀; cases wide₀
  have room' := moved.room
  have length := field_number size
  have after : ∀ {n q}, leb (f.sections[k]!).data next (p+8+w+w) = .ok (n,q) → p+8+w+w < q := fun h =>
    (leb_grown (p := 0) (last := next) (c := (f.sections[k]!).data) ⟨moved.inside,moved.inside,Nat.le_refl _,fun _ _ _ => rfl,fun _ _ _ => by omega⟩ (by omega) h).2.1
  -- The length and what comes up to the table is as in the object.
  have clear : ∀ i, p+8+w ≤ i → (∀ n q, leb (f.sections[k]!).data next (p+8+w+w) = .ok (n,q) → r.lsda.isSome = true → i < q) → ¬ Filled (f.sections[k]!).data c.contents p next r.lsda i := by
    rintro i low before ⟨w',wide',⟨_,high⟩ | ⟨some_,n,q,_,data,_,from_,_⟩⟩
    · rw [wide] at wide'; cases wide'; omega
    · rw [wide] at wide'; cases wide'
      have := before n q data some_; omega
  have number_ : Relr.Elf.number b (m+8+w) w = r.length := by
    rw [length]
    refine number_moved w (p+8+w) (m+8+w) fun i l => ?_
    have := moved.same (p+8+w+i) (by omega) (by omega) (clear _ (by omega) fun n q h _ => by have := after h; omega)
    rwa [show m+8+(p+8+w+i-(p+8)) = m+8+w+i by omega] at this
  have wide₁ : width (c.contents.pointer%16%8%16) = .ok w := by
    revert wide
    generalize c.contents.pointer%16 = e
    unfold width
    split <;> intro h <;> cases h <;> rfl
  have two := value_number (b := b) (e := c.contents.pointer%16%8) (q := m+8+w) (s := m+(next-p)) (Nat.mod_lt _ (by decide)) wide₁ (by omega)
  have ends : m+8+(next-(p+8)) = m+(next-p) := by omega
  rw [number_] at two
  unfold frame
  rw [cie]
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨_,value_within first (by omega),_,two,(),⟨some_,room⟩,?_⟩
  rcases tail with ⟨plain,none_,rfl⟩ | ⟨grown,n,q,data,rfl,tail⟩
  · have bytes := moved.extract (x := p+8+w+w) (y := next) (by omega) (Nat.le_refl _) fun i l _ => clear i (by omega) fun _ _ _ h => by rw [none_] at h; cases h
    rw [none_] at second
    simp only [plain,Bool.not_false,ite_true]
    rw [second,program,← bytes,ends,show m+8+(p+8+w+w-(p+8)) = m+8+w+w by omega]; rfl
  · obtain ⟨data',_,_⟩ := moved.leb (by omega) data fun i l u => clear i (by omega) fun n' q' data' _ => by rw [data] at data'; cases data'; exact u
    rw [ends,show m+8+(p+8+w+w-(p+8)) = m+8+w+w by omega,show m+8+(q-(p+8)) = m+(q-p) by have := after data; omega] at data'
    have later := after data
    have bytes : b.extract (m+(q-p)+n) (m+(next-p)) = (f.sections[k]!).data.extract (q+n) next := by
      rw [← moved.extract (x := q+n) (y := next) (by omega) (Nat.le_refl _) fun i l u h => ?_,ends]
      · congr 1; omega
      · obtain ⟨w',wide',⟨_,high⟩ | ⟨some_,n',q',w'',data',wide'',_,high⟩⟩ := h
        · rw [wide] at wide'; cases wide'; omega
        · rw [wide] at wide'; cases wide'
          rw [data] at data'; cases data'
          rcases tail with ⟨_,none_⟩ | ⟨wants,_⟩
          · rw [none_] at some_; cases some_
          · have := long grown wants w n q w'' wide data wide''; omega
    simp only [grown,Bool.not_true,Bool.false_eq_true,ite_false,bind_ok,require_ok,decide_eq_true_eq]
    refine ⟨_,data',(),by simp only; omega,?_⟩
    simp only [bytes]
    rcases tail with ⟨no,none_⟩ | ⟨wants,w₂,wide₂,⟨_,zero,none_⟩ | ⟨base,i,some_,_⟩⟩
    · rw [none_] at second
      simp only [no,beq_self_eq_true,ite_true]; rw [second,program]; rfl
    · rw [none_] at second
      have fit := long grown wants w n q w₂ wide data wide₂
      have wants' : (c.contents.lsda == 255) = false := by simpa using wants
      have zero' : Relr.Elf.number b (m+(q-p)) w₂ = 0 := by
        rw [field_number zero]
        refine number_moved w₂ q (m+(q-p)) fun i l => ?_
        have := moved.same (q+i) (by omega) (by omega) (clear _ (by omega) fun _ _ _ h => by rw [none_] at h; cases h)
        rwa [show m+8+(q+i-(p+8)) = m+(q-p)+i by omega] at this
      simp only [wants',Bool.false_eq_true,ite_false,bind_ok]
      refine ⟨_,value_zero (Nat.mod_lt _ (by decide)) wide₂ (by omega) zero',?_⟩
      simp only [beq_self_eq_true,ite_true]; rw [second,program]; rfl
    · rw [some_] at second
      obtain ⟨a,rfl,second⟩ := second
      obtain ⟨⟨z,leads⟩,away⟩ := second w n q wide data
      have fit := long grown wants w n q w₂ wide data wide₂
      obtain ⟨w₃,wide₃,is,_,_⟩ := value_fits leads
      rw [wide₂] at wide₃; cases wide₃
      have wants' : (c.contents.lsda == 255) = false := by simpa using wants
      obtain ⟨raw,number',nonzero⟩ := value_raw (s' := m+(q-p)+n) base leads away (by omega)
      simp only [wants',Bool.false_eq_true,ite_false,bind_ok]
      refine ⟨_,number',?_⟩
      have nonzero : (raw == 0) = false := by simpa using nonzero
      simp only [nonzero,Bool.false_eq_true,ite_false,bind_ok,require_ok,decide_eq_true_eq]
      exact ⟨(),by omega,_,value_within leads (by omega),by rw [program]; rfl⟩

#print axioms Runtime.Frames.common_moved
#print axioms frame_moved
end MachoLink.Frames
