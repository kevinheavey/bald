import MachoLinkRuntimeFrames
import MachoLinkTables

/-! Padding between the parts of `__eh_frame`. Each object's part can end in
zeros, which end the whole section for a reader. A CIE without functions, or
a longer last record, can cover them without changing any frame. -/
namespace MachoLink.Runtime.Frames
open CoreLink Relr.Elf

/-- Two files agree from `p` to `stop`, and the second has zeros from there
to `last`. -/
structure Grown (b c : ByteArray) (p stop last : Nat) : Prop where
  inside : stop ≤ b.size
  room : last ≤ c.size
  grows : stop ≤ last
  same : ∀ i, p ≤ i → i < stop → bytes c i = bytes b i
  zero : ∀ i, stop ≤ i → i < last → bytes c i = 0

theorem Grown.later {b c : ByteArray} (g : Grown b c p stop last) (h : p ≤ q) : Grown b c q stop last :=
  ⟨g.inside,g.room,g.grows,fun i l => g.same i (by omega),g.zero⟩

/-- The same bytes, seen as a shorter part. -/
theorem Grown.part {b c : ByteArray} (g : Grown b c p stop last) (h : q ≤ stop) : Grown b c p q q :=
  ⟨by have := g.inside; omega,by have := g.room; have := g.grows; omega,Nat.le_refl _,
    fun i l r => g.same i l (by omega),fun i l r => by omega⟩

theorem get_bytes (b : ByteArray) (i : Nat) : (b.get! i).toNat = bytes b i := by
  unfold bytes
  split
  next h => change (b.data[i]!).toNat = _; rw [getElem!_pos b.data i h]; rfl
  next h => change (b.data[i]!).toNat = _; rw [getElem!_neg b.data i h]; rfl

theorem get_same {b c : ByteArray} (h : bytes c i = bytes b i) : c.get! i = b.get! i :=
  UInt8.toNat_inj.mp (by rw [get_bytes,get_bytes,h])

theorem number_same {b c : ByteArray} : ∀ n p, (∀ i, p ≤ i → i < p+n → bytes c i = bytes b i) →
    number c p n = number b p n
  | 0, _, _ => rfl
  | n+1, p, h => by
    rw [MachoLink.Tables.number_succ,MachoLink.Tables.number_succ,h p (Nat.le_refl _) (by omega),
      number_same n (p+1) fun i l r => h i (by omega) (by omega)]

theorem getElem_bytes (b : ByteArray) (h : i < b.size) : b[i].toNat = bytes b i := by
  simp only [bytes,h,dite_true]; rfl

theorem byte_ok (h : Get.byte b p = .ok (v,q)) : p < b.size ∧ q = p+1 ∧ v.toNat = bytes b p := by
  unfold Get.byte at h
  split at h
  next i => cases h; exact ⟨i,rfl,getElem_bytes b i⟩
  next => cases h

theorem byte_same {b c : ByteArray} (h : Get.byte b p = .ok (v,q)) (room : p < c.size)
    (same : bytes c p = bytes b p) : Get.byte c p = .ok (v,q) := by
  obtain ⟨_,rfl,is⟩ := byte_ok h
  unfold Get.byte
  simp only [room,dite_true]
  congr 2
  exact UInt8.toNat_inj.mp (by rw [getElem_bytes,same,is])

theorem get_bind {g : Get α} {f : α → Get β} : (g >>= f) b p = .ok r ↔ ∃ v q, g b p = .ok (v,q) ∧ f v b q = .ok r := by
  change (match g b p with | .ok (v,q) => f v b q | .error e => .error e) = _ ↔ _
  cases g b p with
  | error e => simp
  | ok x => obtain ⟨v,q⟩ := x; simp only [Except.ok.injEq,Prod.mk.injEq]; exact ⟨fun h => ⟨v,q,⟨rfl,rfl⟩,h⟩,fun ⟨_,_,⟨e,f⟩,h⟩ => e ▸ f ▸ h⟩

theorem check_ok {test : Bool} : Get.check test why b p = .ok r ↔ test = true ∧ r = ((),p) := by
  unfold Get.check
  cases test
  · simp [Get.fail]
  · simp only [ite_true,true_and]
    change Except.ok _ = _ ↔ _
    simp only [Except.ok.injEq]; exact eq_comm

theorem pure_get {v : α} : (pure v : Get α) b p = .ok r ↔ r = (v,p) := by
  change Except.ok _ = _ ↔ _
  simp only [Except.ok.injEq]; exact eq_comm

theorem fail_get {why : String} : ¬ (Get.fail why : Get α) b p = .ok r := by simp [Get.fail]

/-- What a number read from `b` needs to be read from `c` as well. -/
def Steady (g : Get α) : Prop := ∀ b p v q, g b p = .ok (v,q) → p < q ∧ ∀ (c : ByteArray), q ≤ c.size →
  (∀ i, p ≤ i → i < q → bytes c i = bytes b i) → g c p = .ok (v,q)

theorem steady_unsigned (bits : Nat) : Steady (getUnsigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro b p v q h
    unfold getUnsigned at h
    rw [get_bind] at h
    obtain ⟨d,r,first,rest⟩ := h
    obtain ⟨_,rfl,_⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨test,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      refine ⟨by omega,fun c room same => ?_⟩
      unfold getUnsigned
      rw [get_bind]
      refine ⟨d,p+1,byte_same first (by omega) (same p (by omega) (by omega)),?_⟩
      simp only [small,ite_true]
      exact get_bind.mpr ⟨(),p+1,check_ok.mpr ⟨test,rfl⟩,pure_get.mpr rfl⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,r,more,e⟩ := rest
        cases pure_get.mp e
        obtain ⟨lt,again⟩ := ih (bits-7) (by omega) b (p+1) w q more
        refine ⟨by omega,fun c room same => ?_⟩
        unfold getUnsigned
        rw [get_bind]
        refine ⟨d,p+1,byte_same first (by omega) (same p (by omega) (by omega)),?_⟩
        simp only [large,wide,ite_false,dite_false]
        exact get_bind.mpr ⟨w,q,again c room fun i l r => same i (by omega) r,pure_get.mpr rfl⟩

theorem steady_signed (bits : Nat) : Steady (getSigned bits) := by
  induction bits using Nat.strongRecOn with
  | ind bits ih =>
    intro b p v q h
    unfold getSigned at h
    rw [get_bind] at h
    obtain ⟨d,r,first,rest⟩ := h
    obtain ⟨_,rfl,_⟩ := byte_ok first
    split at rest
    next small =>
      rw [get_bind] at rest
      obtain ⟨_,_,k,e⟩ := rest
      obtain ⟨test,k⟩ := check_ok.mp k
      cases k; cases pure_get.mp e
      refine ⟨by omega,fun c room same => ?_⟩
      unfold getSigned
      rw [get_bind]
      refine ⟨d,p+1,byte_same first (by omega) (same p (by omega) (by omega)),?_⟩
      simp only [small,ite_true]
      exact get_bind.mpr ⟨(),p+1,check_ok.mpr ⟨test,rfl⟩,pure_get.mpr rfl⟩
    next large =>
      split at rest
      · cases fail_get rest
      next wide =>
        rw [get_bind] at rest
        obtain ⟨w,r,more,e⟩ := rest
        cases pure_get.mp e
        obtain ⟨lt,again⟩ := ih (bits-7) (by omega) b (p+1) w q more
        refine ⟨by omega,fun c room same => ?_⟩
        unfold getSigned
        rw [get_bind]
        refine ⟨d,p+1,byte_same first (by omega) (same p (by omega) (by omega)),?_⟩
        simp only [large,wide,ite_false,dite_false]
        exact get_bind.mpr ⟨w,q,again c room fun i l r => same i (by omega) r,pure_get.mpr rfl⟩

theorem within_grown {g : Get α} (steady : Steady g) {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ q)
    {v : α} {r : Nat} (ok : g.within stop b q = .ok (v,r)) : g.within last c q = .ok (v,r) ∧ q < r ∧ r ≤ stop := by
  simp only [Get.within,bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨v',r'⟩,run,_,fit,e⟩ := ok
  cases e
  obtain ⟨lt,again⟩ := steady b q _ _ run
  have := w.room; have := w.grows
  exact ⟨⟨_,again c (by omega) fun i l k => w.same i (by omega) (by omega),(),by omega,rfl⟩,lt,fit⟩

theorem leb_grown {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ q) {v r : Nat}
    (ok : leb b stop q = .ok (v,r)) : leb c last q = .ok (v,r) ∧ q < r ∧ r ≤ stop :=
  within_grown (steady_unsigned 64) w h ok

theorem width_pos : width e = .ok n → 0 < n := by
  unfold width
  split <;> intro h <;> cases h <;> decide

theorem register_grown {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ q)
    (ok : register b v stop q = .ok r) : register c v last q = .ok r ∧ q < r := by
  unfold register at ok ⊢
  split
  next one => simp only [one,ite_true] at ok; cases ok; exact ⟨rfl,by omega⟩
  next one =>
    simp only [one] at ok
    cases run : leb b stop q with
    | error e => rw [run] at ok; cases ok
    | ok x =>
      rw [run] at ok; cases ok
      obtain ⟨again,lt,_⟩ := leb_grown w h (v := x.1) (r := x.2) run
      exact ⟨by rw [again]; rfl,lt⟩

theorem value_grown {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ q)
    (ok : value b e q a stop = .ok (v,r)) : value c e q a last = .ok (v,r) ∧ q < r ∧ r ≤ stop := by
  have := w.grows
  unfold value at ok ⊢
  simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
  obtain ⟨n,size,_,fit,ok⟩ := ok
  have some := width_pos size
  refine ⟨⟨n,size,(),by omega,?_⟩,?_⟩
  · rw [number_same n q fun i l k => w.same i (by omega) (by omega)]; exact ok
  · split at ok
    · cases ok; omega
    · cases ok; omega
    · cases ok

/-! Bytes of parts -/

theorem ext_bytes {b c : ByteArray} (size : b.size = c.size) (h : ∀ i, i < b.size → bytes b i = bytes c i) : b = c := by
  apply ByteArray.ext
  apply Array.ext size
  intro i l r
  have := h i l
  rw [MachoLink.Tables.byte_getElem l,MachoLink.Tables.byte_getElem r] at this
  exact UInt8.toNat_inj.mp this

theorem bytes_extract (b : ByteArray) (h : p+i < q) (room : q ≤ b.size) : bytes (b.extract p q) i = bytes b (p+i) := by
  have l : i < (b.extract p q).size := by simp only [ByteArray.size_extract]; omega
  rw [MachoLink.Tables.byte_getElem l,MachoLink.Tables.byte_getElem (by omega : p+i < b.size)]
  simp [ByteArray.data_extract]

theorem bytes_append (b c : ByteArray) (i : Nat) :
    bytes (b ++ c) i = if i < b.size then bytes b i else bytes c (i-b.size) := by
  by_cases l : i < b.size
  · have : i < (b ++ c).size := by simp only [ByteArray.size_append]; omega
    simp only [l,ite_true]
    rw [MachoLink.Tables.byte_getElem l,MachoLink.Tables.byte_getElem this]
    simp only [ByteArray.data_append]
    rw [Array.getElem_append_left (by exact l)]
  · simp only [l,ite_false]
    by_cases r : i-b.size < c.size
    · have : i < (b ++ c).size := by simp only [ByteArray.size_append]; omega
      rw [MachoLink.Tables.byte_getElem r,MachoLink.Tables.byte_getElem this]
      simp only [ByteArray.data_append]
      rw [Array.getElem_append_right (by exact Nat.le_of_not_lt l)]; rfl
    · have : ¬ i < (b ++ c).size := by simp only [ByteArray.size_append]; omega
      simp only [bytes,r,this,dite_false]

/-- Instructions that do nothing, `DW_CFA_nop`. -/
def nops (n : Nat) : ByteArray := MachoLink.Tables.file (List.replicate n 0)

@[simp] theorem nops_size (n : Nat) : (nops n).size = n := by simp [nops]

theorem nops_none : nops 0 = .empty := rfl

theorem nops_byte (n i : Nat) : bytes (nops n) i = 0 := by
  by_cases l : i < (List.replicate n (0 : UInt8)).length
  · rw [nops,MachoLink.Tables.file_byte l]; simp
  · have : ¬ i < (nops n).size := by simpa using l
    simp only [bytes,this,dite_false]

theorem extract_same {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ x) (l : y ≤ stop) :
    c.extract x y = b.extract x y := by
  have := w.inside; have := w.room; have := w.grows
  apply ext_bytes
  · simp only [ByteArray.size_extract]; omega
  · intro i k
    simp only [ByteArray.size_extract] at k
    rw [bytes_extract c (by omega) (by omega),bytes_extract b (by omega) (by omega),w.same _ (by omega) (by omega)]

theorem extract_grown {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ x) (l : x ≤ stop) :
    c.extract x last = b.extract x stop ++ nops (last-stop) := by
  have := w.inside; have := w.room; have := w.grows
  apply ext_bytes
  · simp only [ByteArray.size_extract,ByteArray.size_append,nops_size]; omega
  · intro i k
    simp only [ByteArray.size_extract] at k
    rw [bytes_append,bytes_extract c (by omega) (by omega)]
    split
    next i' =>
      simp only [ByteArray.size_extract] at i'
      rw [bytes_extract b (by omega) (by omega),w.same _ (by omega) (by omega)]
    next i' =>
      simp only [ByteArray.size_extract] at i'
      rw [nops_byte,w.zero _ (by omega) (by omega)]

theorem findZero_same {b c : ByteArray} : findZero b p s = z → z < s → z < s' →
    (∀ i, p ≤ i → i ≤ z → bytes c i = bytes b i) → findZero c p s' = z := by
  fun_induction findZero b p s with
  | case1 p lt zero =>
    intro e l l' same
    subst e
    unfold findZero
    rw [get_same (same p (Nat.le_refl _) (Nat.le_refl _))]
    simp only [l',zero,ite_true]
  | case2 p lt other ih =>
    intro e l l' same
    have low : p+1 ≤ z := by rw [← e]; exact (findZero_exact b lt).1
    unfold findZero
    rw [get_same (same p (Nat.le_refl _) (by omega))]
    have : p < s' := by omega
    simp only [this,other,ite_true]
    exact ih e l l' fun i k => same i (by omega)
  | case3 => intro e l; omega

theorem spell_length (b : ByteArray) : (spell b).toList.length = b.size := by
  simp only [spell,ofLetters,String.toList_ofList,List.length_map,Array.length_toList]; rfl

/-- A name that ends in its record is the same in a longer one. -/
theorem text_grown {b c : ByteArray} (w : Grown b c p stop last) (h : p ≤ q) (l : q ≤ stop)
    (ends : q+(text b q (stop-q)).toList.length+1 ≤ stop) : text c q (last-q) = text b q (stop-q) := by
  have := w.inside; have := w.room; have := w.grows
  unfold text at ends ⊢
  rw [show min b.size (q+(stop-q)) = stop by omega] at ends ⊢
  rw [show min c.size (q+(last-q)) = last by omega]
  have low := findZero_exact b l
  rw [spell_length] at ends
  simp only [ByteArray.size_extract] at ends
  have same : findZero c q last = findZero b q stop :=
    findZero_same rfl (by omega) (by omega) fun i k r => w.same i (by omega) (by omega)
  rw [same,extract_same w h low.2.1]

/-! Records -/

/-- The bytes from `p` can stand elsewhere in the section too, so that the
same offset is the same address. -/
theorem letter_grown {b c : ByteArray} (w : Grown b c p stop last) {x : Nat} (inside : x ≤ stop) {l : Char}
    (h : p ≤ s.2) (ok : letter b t x s l = .ok r) : letter c t x s l = .ok r ∧ p ≤ r.2 := by
  obtain ⟨m,q⟩ := s
  have v := w.part inside
  simp only at h
  unfold letter at ok ⊢
  simp only at ok ⊢
  split at ok
  · simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
    obtain ⟨_,lt,e⟩ := ok
    cases e
    exact ⟨⟨(),lt,by rw [get_same (w.same q h (by omega))]; rfl⟩,by simp; omega⟩
  · simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
    obtain ⟨_,lt,e⟩ := ok
    cases e
    exact ⟨⟨(),lt,by rw [get_same (w.same q h (by omega))]; rfl⟩,by simp; omega⟩
  · simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
    obtain ⟨_,lt,_,ptr,⟨a,n⟩,val,e⟩ := ok
    cases e
    rw [get_same (w.same q h (by omega))]
    obtain ⟨again,more,_⟩ := value_grown v (by omega) val
    exact ⟨⟨(),lt,(),ptr,(a,n),again,rfl⟩,by simp; omega⟩
  · cases ok; exact ⟨rfl,h⟩
  · cases ok; exact ⟨rfl,h⟩
  · cases ok; exact ⟨rfl,h⟩
  · cases ok

theorem letters_grown {b c : ByteArray} (w : Grown b c p stop last) {x : Nat} (inside : x ≤ stop) :
    ∀ {l : List Char} {s r}, p ≤ s.2 → l.foldlM (letter b t x) s = .ok r → l.foldlM (letter c t x) s = .ok r
  | [], _, _, _, ok => ok
  | _ :: _, _, _, h, ok => by
    simp only [List.foldlM_cons,bind_ok] at ok ⊢
    obtain ⟨m,one,rest⟩ := ok
    obtain ⟨again,h⟩ := letter_grown w inside h one
    exact ⟨m,again,letters_grown w inside h rest⟩

theorem common_grown {b c : ByteArray} (w : Grown b c p stop last) (ok : common b t p stop = .ok m) :
    common c t p last = .ok {m with program := m.program ++ nops (last-stop)} := by
  have := w.grows
  unfold common at ok ⊢
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨lt,version⟩,_,ends,⟨f,q⟩,first,⟨g,q'⟩,second,q'',third,ok⟩ := ok
  have name := text_grown w (q := p+1) (by omega) (by omega) (by rw [show stop-(p+1) = stop-p-1 by omega]; omega)
  rw [show last-(p+1) = last-p-1 by omega,show stop-(p+1) = stop-p-1 by omega] at name
  obtain ⟨first,_,_⟩ := leb_grown w (by omega) first
  obtain ⟨second,_,_⟩ := within_grown (steady_signed 64) w (by omega) second
  obtain ⟨third,_⟩ := register_grown w (by simp only; omega) third
  simp only at third
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq]
  rw [get_same (w.same p (Nat.le_refl _) lt),name]
  refine ⟨(),⟨by omega,version⟩,(),by omega,(f,q),first,(g,q'),second,q'',third,?_⟩
  split at ok
  next empty =>
    cases ok
    simp only [empty,ite_true]
    rw [extract_grown w (by omega) ends]; rfl
  next empty =>
    simp only [empty,ite_false,Bool.false_eq_true]
    simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
    obtain ⟨_,z,⟨n,start⟩,data,_,inside,⟨out,r⟩,all,e⟩ := ok
    cases e
    simp only at inside all
    obtain ⟨data,_,_⟩ := leb_grown w (by omega) data
    refine ⟨(),z,(n,start),data,(),by simp only; omega,(out,r),letters_grown w inside (by simp only; omega) all,?_⟩
    simp only
    rw [extract_grown w (by omega) inside,extract_same w (by omega) (by omega),← ByteArray.append_assoc]; rfl

theorem frame_grown {b c : ByteArray} (w : Grown b c p stop last) (ok : frame b t m p stop = .ok f) :
    frame c t m p last = .ok {f with program := f.program ++ nops (last-stop)} := by
  have := w.grows
  unfold frame at ok ⊢
  simp only [bind_ok,require_ok,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨start,q⟩,first,⟨size,q'⟩,second,_,range,ok⟩ := ok
  obtain ⟨first,_,_⟩ := value_grown w (Nat.le_refl _) first
  obtain ⟨second,_,end'⟩ := value_grown w (by omega) second
  refine ⟨(start,q),first,(size,q'),second,(),range,?_⟩
  split at ok
  next plain =>
    cases ok
    simp only [plain,ite_true]
    rw [extract_grown w (by omega) end',← ByteArray.append_assoc]; rfl
  next plain =>
    simp only [plain,ite_false,Bool.false_eq_true]
    simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
    obtain ⟨⟨n,r⟩,data,_,inside,ok⟩ := ok
    simp only at inside ok
    obtain ⟨data,_,_⟩ := leb_grown w (by omega) data
    refine ⟨(n,r),data,(),by simp only; omega,?_⟩
    simp only
    rw [extract_grown w (by omega) inside,← ByteArray.append_assoc]
    have v := w.part inside
    split at ok
    next none => cases ok; simp only [none,ite_true]; rfl
    next none =>
      simp only [none,ite_false,Bool.false_eq_true]
      simp only [bind_ok] at ok ⊢
      obtain ⟨⟨raw,x⟩,ptr,ok⟩ := ok
      obtain ⟨ptr,_,_⟩ := value_grown v (by omega) ptr
      refine ⟨(raw,x),ptr,?_⟩
      simp only at ok ⊢
      split at ok
      next zero => cases ok; simp only [zero,ite_true]; rfl
      next zero =>
        simp only [zero,ite_false,Bool.false_eq_true]
        simp only [bind_ok,require_ok,decide_eq_true_eq] at ok ⊢
        obtain ⟨_,direct,⟨lsda,y⟩,ptr,e⟩ := ok
        cases e
        obtain ⟨ptr,_,_⟩ := value_grown v (by omega) ptr
        exact ⟨(),direct,(lsda,y),ptr,rfl⟩

theorem record_grown {b c : ByteArray} (w : Grown b c (p+4) stop last) (inside : p+8 ≤ stop)
    (ok : record b t C p stop = .ok (f,D)) :
    ∃ g E, record c t C p last = .ok (g,E) ∧ g = f.map (fun f => {f with program := f.program ++ nops (last-stop)}) ∧
      (last = stop → E = D) := by
  unfold record at ok ⊢
  dsimp only at ok ⊢
  rw [number_same 4 (p+4) fun i k r => w.same i (by omega) (by omega)]
  split at ok
  next zero =>
    simp only [bind_ok] at ok
    obtain ⟨m,run,e⟩ := ok
    cases e
    simp only [zero,ite_true,common_grown (w.later (by omega)) run]
    exact ⟨_,_,rfl,rfl,fun e => by subst e; simp [nops_none]⟩
  next zero =>
    simp only [zero,ite_false,Bool.false_eq_true]
    split at ok
    next m found =>
      simp only [bind_ok] at ok
      obtain ⟨m,run,e⟩ := ok
      cases e
      simp only [frame_grown (w.later (by omega)) run]
      exact ⟨_,_,rfl,rfl,fun _ => rfl⟩
    next => cases ok

/-! Runs of records -/

/-- Reading from `p` with the CIEs `C` gives the records `rs`, the position
after them, and the CIEs then. -/
inductive Run (b : ByteArray) (t : Table) : Nat → Commons → List Record → Nat → Commons → Prop
  | none : Run b t p C [] p C
  | some (sound : 4 < number b p 4 ∧ number b p 4 < 0xfffffff0) (room : p+4+number b p 4 ≤ b.size)
      (one : record b t C p (p+4+number b p 4) = .ok (f,D)) (rest : Run b t (p+4+number b p 4) D rs q E) :
      Run b t p C (⟨p-t.offset,f⟩ :: rs) q E

theorem Run.le (r : Run b t p C rs q D) : p ≤ q := by induction r <;> omega

theorem Run.empty (r : Run b t p C [] q D) : q = p := by cases r; rfl

theorem Run.room (r : Run b t p C rs q D) (h : p ≤ b.size) : q ≤ b.size := by
  induction r with
  | none => exact h
  | some _ room _ _ ih => exact ih room

theorem Run.append (r : Run b t p C rs q D) (s : Run b t q D ss x E) : Run b t p C (rs ++ ss) x E := by
  induction r with
  | none => exact s
  | some sound room one _ ih => exact .some sound room one (ih s)

/-- The walk goes through a run. -/
theorem Run.walk (r : Run b t p C rs q D) (inside : q ≤ stop) (out : Array Record) :
    walk b t stop p C out = Frames.walk b t stop q D (out ++ rs) := by
  induction r generalizing out with
  | none => simp
  | @some p C f D rs q E sound room one rest ih =>
    have := rest.le
    rw [Frames.walk]
    have a : p < stop := by omega
    have b' : p+4 ≤ stop := by omega
    have c : ¬ number b p 4 = 0 := by omega
    have d : 4 < number b p 4 ∧ number b p 4 < 0xfffffff0 ∧ p+4+number b p 4 ≤ stop := ⟨sound.1,sound.2,by omega⟩
    simp only [a,b',c,d,ite_true,ite_false,one,and_self]
    rw [ih inside]; simp

/-- What a walk reads is a run, and only zeros can follow it. -/
theorem walk_run {b : ByteArray} (room : stop ≤ b.size) (h : p ≤ stop) (ok : walk b t stop p C out = .ok all) :
    ∃ rs q D, Run b t p C rs q D ∧ all = out ++ rs ∧ q ≤ stop ∧
      (q = stop ∨ q+4 ≤ stop ∧ ∀ i, q ≤ i → i < stop → bytes b i = 0) := by
  fun_induction walk b t stop p C out with
  | case1 p C out lt four n zero =>
    simp only [bind_ok,require_ok] at ok
    obtain ⟨_,zeros,e⟩ := ok
    cases e
    refine ⟨[],p,C,.none,by simp,h,.inr ⟨four,fun i l r => ?_⟩⟩
    have := List.all_eq_true.mp zeros (i-p) (List.mem_range.mpr (by omega))
    rw [show p+(i-p) = i by omega] at this
    rw [← get_bytes,eq_of_beq this]; rfl
  | case2 p C out lt four n zero sound f D one ih =>
    obtain ⟨rs,q,E,run,e,rest⟩ := ih (by omega) ok
    exact ⟨_,q,E,.some ⟨sound.1,sound.2.1⟩ (by omega) one run,by simp [e],rest⟩
  | case3 => cases ok
  | case4 => cases ok
  | case5 => cases ok
  | case6 p C out ge => cases ok; exact ⟨[],p,C,.none,by simp,h,.inl (by omega)⟩

/-- The walk ends at the end of the section or at zeros that fill it. -/
theorem walk_end {b : ByteArray} (h : q = stop ∨ q+4 ≤ stop ∧ ∀ i, q ≤ i → i < stop → bytes b i = 0) (out : Array Record) :
    walk b t stop q C out = .ok out := by
  unfold walk
  rcases h with rfl | ⟨four,zeros⟩
  · simp
  · have a : q < stop := by omega
    have n : number b q 4 = 0 := by
      have : ∀ n p, (∀ i, p ≤ i → i < p+n → bytes b i = 0) → number b p n = 0 := by
        intro n
        induction n with
        | zero => intro p _; simp [number,Relr.Store.read,Relr.value]
        | succ n ih =>
          intro p h
          rw [MachoLink.Tables.number_succ,h p (Nat.le_refl _) (by omega),ih (p+1) fun i l r => h i (by omega) (by omega)]
      exact this 4 q fun i l r => zeros i l (by omega)
    simp only [a,four,n,ite_true,bind_ok,require_ok]
    refine ⟨(),List.all_eq_true.mpr fun i mem => ?_,rfl⟩
    have lt := List.mem_range.mp mem
    have : b.get! (q+i) = 0 := UInt8.toNat_inj.mp (by rw [get_bytes,zeros _ (by omega) (by omega)]; rfl)
    simp [this]

/-- Other CIEs, further down the list, change nothing. -/
theorem Run.extend (r : Run b t p C rs q D) (more : Commons) : Run b t p (C ++ more) rs q (D ++ more) := by
  induction r with
  | none => exact .none
  | @some p C f D rs q E sound room one rest ih =>
    refine .some sound room ?_ ih
    unfold record at one ⊢
    dsimp only at one ⊢
    split at one
    next zero =>
      simp only [bind_ok] at one
      obtain ⟨m,run,e⟩ := one
      cases e
      simp only [zero,ite_true,run]; rfl
    next zero =>
      simp only [zero,ite_false,Bool.false_eq_true]
      split at one
      next m found =>
        simp only [bind_ok] at one
        obtain ⟨g,run,e⟩ := one
        cases e
        have : (if number b (p+4) 4 ≤ p+4 then List.lookup (p+4-number b (p+4) 4) (C ++ more) else Option.none) = Option.some m := by
          split at found
          next le => simp only [le,ite_true,List.lookup_append,found,Option.some_or]
          next => cases found
        simp only [this,run]; rfl
      next => cases one

/-- The run is the same in a file with the same bytes. -/
theorem Run.same (r : Run b t p C rs q D) (room : q ≤ c.size) (same : ∀ i, p ≤ i → i < q → bytes c i = bytes b i) :
    Run c t p C rs q D := by
  induction r with
  | none => exact .none
  | @some p C f D rs q E sound inside one rest ih =>
    have := rest.le
    have n : number c p 4 = number b p 4 := number_same 4 p fun i l r => same i l (by omega)
    obtain ⟨g,E',again,is,e⟩ := record_grown (c := c) (last := p+4+number b p 4)
      ⟨inside,by omega,Nat.le_refl _,fun i l r => same i (by omega) (by omega),fun i l r => by omega⟩ (by omega) one
    rw [e rfl,is,Nat.sub_self,nops_none] at again
    have back : f.map (fun f => {f with program := f.program ++ ByteArray.empty}) = f := by cases f <;> simp
    rw [back] at again
    exact .some (by rw [n]; exact sound) (by omega) (by rw [n]; exact again)
      (by rw [n]; exact ih room fun i l r => same i (by omega) r)

/-- The last record of a run. -/
theorem Run.last (r : Run b t p C rs q D) (some : rs ≠ []) : ∃ y E init f, Run b t p C init y E ∧
    record b t E y q = .ok (f,D) ∧ q = y+4+number b y 4 ∧ 4 < number b y 4 ∧ number b y 4 < 0xfffffff0 ∧
    q ≤ b.size ∧ rs = init ++ [⟨y-t.offset,f⟩] := by
  induction r with
  | none => exact absurd rfl some
  | @some p C f D rs q E sound room one rest ih =>
    by_cases more : rs = []
    · subst more
      cases rest
      exact ⟨p,C,[],f,.none,one,rfl,sound.1,sound.2,room,rfl⟩
    · obtain ⟨y,E',init,g,run,a,b',c',d,e,rfl⟩ := ih more
      exact ⟨y,E',_,g,.some sound room one run,a,b',c',d,e,rfl⟩

/-- The frame with further instructions that do nothing. -/
def Frame.grown (k : Nat) (f : Frame) : Frame := {f with program := f.program ++ nops k}

theorem grown_none (f : Option Frame) : f.map (Frame.grown 0) = f := by
  cases f <;> simp [Frame.grown,nops_none]

/-- The second list has the records of the first, where a program may end in
more instructions that do nothing, and perhaps further CIEs. -/
inductive Padded : List Record → List Record → Prop
  | nil : Padded [] []
  | keep (k : Nat) : Padded rs ss → Padded (⟨o,f⟩ :: rs) (⟨o,f.map (Frame.grown k)⟩ :: ss)
  | extra : Padded rs ss → Padded rs (⟨o,none⟩ :: ss)

theorem Padded.refl : ∀ rs, Padded rs rs
  | [] => .nil
  | ⟨o,f⟩ :: rs => by
    have := Padded.keep (o := o) (f := f) 0 (refl rs)
    rwa [grown_none] at this

theorem Padded.append (h : Padded rs ss) (k : Padded rs' ss') : Padded (rs ++ rs') (ss ++ ss') := by
  induction h with
  | nil => exact k
  | keep n _ ih => exact .keep n ih
  | extra _ ih => exact .extra ih

theorem nops_append (m n : Nat) : nops m ++ nops n = nops (m+n) := by
  apply ext_bytes
  · simp only [ByteArray.size_append,nops_size]
  · intro i _
    rw [bytes_append]
    split <;> simp only [nops_byte]

theorem Padded.trans (h : Padded rs ss) (k : Padded ss ts) : Padded rs ts := by
  induction k generalizing rs with
  | nil => exact h
  | @keep ss ts o f n _ ih =>
    cases h with
    | @keep rs _ _ f m h =>
      have twice : (f.map (Frame.grown m)).map (Frame.grown n) = f.map (Frame.grown (m+n)) := by
        cases f with
        | none => rfl
        | some f => simp only [Option.map_some,Frame.grown,ByteArray.append_assoc,nops_append]
      rw [twice]
      exact .keep _ (ih h)
    | extra h => exact .extra (ih h)
  | extra _ ih => exact .extra (ih h)

/-- Every address finds its frame as before. -/
theorem Padded.scan (h : Padded rs ss) (pc : Nat) : ∃ k, scan ss pc = (scan rs pc).map (Frame.grown k) := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | @keep rs ss o f k _ ih =>
    obtain ⟨n,ih⟩ := ih
    unfold Frames.scan at ih ⊢
    have same : (⟨o,f.map (Frame.grown k)⟩ : Record).covers pc = (⟨o,f⟩ : Record).covers pc := by cases f <;> rfl
    simp only [List.find?_cons,same]
    cases (⟨o,f⟩ : Record).covers pc with
    | true => exact ⟨k,rfl⟩
    | false => exact ⟨n,ih⟩
  | extra _ ih =>
    obtain ⟨n,ih⟩ := ih
    refine ⟨n,?_⟩
    rw [← ih]; rfl

/-- A longer last record that takes in the zeros after a run. -/
theorem Run.grow (r : Run b t p C rs q D) (some : rs ≠ []) {k : Nat} (room : q+k ≤ c.size)
    (word : ∀ y, y+4+number b y 4 = q → p ≤ y → rs.getLast some = ⟨y-t.offset,(rs.getLast some).frame⟩ →
      number c y 4 = number b y 4+k ∧ number b y 4+k < 0xfffffff0 ∧
        ∀ i, p ≤ i → i < q → ¬ (y ≤ i ∧ i < y+4) → bytes c i = bytes b i)
    (zero : ∀ i, q ≤ i → i < q+k → bytes c i = 0) : ∃ ss E, Run c t p C ss (q+k) E ∧ Padded rs ss ∧
      ∃ h : ss ≠ [], (ss.getLast h).offset = (rs.getLast some).offset := by
  obtain ⟨y,E,init,f,run,one,is,long,small,inside,rfl⟩ := r.last some
  obtain ⟨n,fits,same⟩ := word y is.symm run.le (by simp)
  obtain ⟨g,E',again,rfl,_⟩ := record_grown (c := c) (last := q+k)
    ⟨inside,room,by omega,fun i l r => same i (by have := run.le; omega) r (by omega),zero⟩ (by omega) one
  have here : y+4+number c y 4 = q+k := by omega
  refine ⟨_,E',(run.same (by omega) fun i l r => same i l (by omega) (by omega)).append
    (.some ⟨by omega,by omega⟩ (by omega) (by rw [here]; exact again) (by rw [here]; exact .none)),?_⟩
  exact ⟨(Padded.refl init).append (.keep _ .nil),by simp,by simp⟩

/-- Bald's CIE for a gap: no letters, code alignment 1, data alignment -8
and return address register 16. -/
theorem gap_run {c : ByteArray} (large : 13 ≤ g) (small : g < 0xfffffff0) (room : z+g ≤ c.size)
    (length : number c z 4 = g-4) (id : number c (z+4) 4 = 0) (version : bytes c (z+8) = 1) (name : bytes c (z+9) = 0)
    (code : bytes c (z+10) = 1) (data : bytes c (z+11) = 120) :
    ∃ m, Run c t z C [⟨z-t.offset,none⟩] (z+g) ((z,m) :: C) := by
  have here : z+4+number c z 4 = z+g := by omega
  have byte : ∀ {i n}, bytes c i = n → n < 256 → i < z+g → Get.byte c i = .ok (UInt8.ofNat n,i+1) := by
    intro i n is fits l
    unfold Get.byte
    have : i < c.size := by omega
    simp only [this,dite_true]
    congr 2
    exact UInt8.toNat_inj.mp (by rw [getElem_bytes,is,MachoLink.Tables.byte_toNat fits])
  have get : ∀ {i n}, bytes c i = n → n < 256 → c.get! i = UInt8.ofNat n := fun is fits =>
    UInt8.toNat_inj.mp (by rw [get_bytes,is,MachoLink.Tables.byte_toNat fits])
  have first : leb c (z+g) (z+10) = .ok (1,z+11) := by
    have run : getUnsigned 64 c (z+10) = .ok (1,z+11) := by
      unfold getUnsigned
      refine get_bind.mpr ⟨_,_,byte code (by decide) (by omega),?_⟩
      exact get_bind.mpr ⟨(),z+11,check_ok.mpr ⟨by decide,rfl⟩,pure_get.mpr rfl⟩
    simp only [leb,Get.within,run,bind_ok,require_ok,decide_eq_true_eq]
    exact ⟨_,rfl,(),by simp only; omega,rfl⟩
  have second : (getSigned 64).within (z+g) c (z+11) = .ok (-8,z+12) := by
    have run : getSigned 64 c (z+11) = .ok (-8,z+12) := by
      unfold getSigned
      refine get_bind.mpr ⟨_,_,byte data (by decide) (by omega),?_⟩
      exact get_bind.mpr ⟨(),z+12,check_ok.mpr ⟨by decide,rfl⟩,pure_get.mpr rfl⟩
    simp only [Get.within,run,bind_ok,require_ok,decide_eq_true_eq]
    exact ⟨_,rfl,(),by simp only; omega,rfl⟩
  have empty : (text c (z+8+1) (z+g-(z+8)-1)).toList = [] := by
    have at_ : findZero c (z+9) (min c.size (z+9+(z+g-(z+8)-1))) = z+9 := by
      unfold findZero
      have : z+9 < min c.size (z+9+(z+g-(z+8)-1)) := by omega
      simp only [this,get name (by decide),ite_true]; rfl
    apply List.eq_nil_of_length_eq_zero
    unfold text
    rw [show z+8+1 = z+9 by omega,at_,spell_length]
    simp
  have run : ∃ m, common c t (z+8) (z+g) = .ok m := by
    refine ⟨⟨0,255,none,false,c.extract (z+10) (z+g)⟩,?_⟩
    unfold common
    simp only [empty,get version (by decide),List.length_nil,bind_ok,require_ok]
    refine ⟨(),by simp; omega,(),by simp; omega,_,first,_,second,z+13,rfl,rfl⟩
  obtain ⟨m,run⟩ := run
  refine ⟨m,.some ⟨by omega,by omega⟩ (by omega) ?_ (by rw [here]; exact .none)⟩
  rw [here]
  unfold record
  simp only [id,beq_self_eq_true,ite_true,run]; rfl

end MachoLink.Runtime.Frames
