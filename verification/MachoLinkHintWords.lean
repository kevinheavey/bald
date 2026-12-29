import MachoLinkHints

/-! What the instructions that hints are about do, one by one, and which of them can stand for others. -/
namespace MachoLink.Meaning
open Reloc

theorem masked {w a c : Nat} (h : w &&& a = c) (b : Nat) (sub : a &&& b = b) : w &&& b = c &&& b := by
  rw [← h,Nat.and_assoc,sub]

/-- The number that `adrp` and `adr` hold. -/
def far (w : Nat) : Int := ((BitVec.ofNat 32 w).extractLsb' 5 19 ++ (BitVec.ofNat 32 w).extractLsb' 29 2 : BitVec 21).toInt

theorem extend_toInt (n v : Nat) (h : 0 < n) (small : v < 2^n) : extend n v = (BitVec.ofNat n v).toInt := by
  have two : 2^n = 2*2^(n-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have cast : (2 : Int)^n = ((2^n : Nat) : Int) := by simp
  simp only [extend,BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,cast]
  rw [Nat.mod_eq_of_lt small]
  rw [two] at small ⊢
  generalize 2^(n-1) = half at *
  split <;> split <;> omega

theorem bits_extract (w lo n : Nat) (h : lo+n ≤ 32) : Image.bits w lo n = ((BitVec.ofNat 32 w).extractLsb' lo n).toNat := by
  simp only [Image.bits,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have : (w%2^32).testBit (i+lo) = w.testBit (i+lo) := by
      rw [Nat.testBit_mod_two_pow]; simp [show i+lo < 32 by omega]
    simpa [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hi] using this.symm
  · simp [Nat.testBit_mod_two_pow,hi]

section
variable {cell : Nat → Option Int} {s : Registers} {at_ w : Nat}

theorem step_nothing : s.step cell at_ nothing = some s := by simp [Registers.step,nothing]

theorem step_page (is : w &&& 0x9f000000 = 0x90000000) (r : w%32 ≠ 31) :
    s.step cell at_ w = some (s.set (w%32) ⟨none,pageOf at_+4096*far w⟩) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd is (by decide)
  simp [Registers.step,a,is,r,Form.read,far]

theorem step_near (is : w &&& 0x9f000000 = 0x10000000) (r : w%32 ≠ 31) :
    s.step cell at_ w = some (s.set (w%32) ⟨none,at_+far w⟩) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd is (by decide)
  have b : extend 21 (4*Image.bits w 5 19+Image.bits w 29 2) = far w := by
    rw [bits_extract _ _ _ (by decide),bits_extract _ _ _ (by decide),extend_toInt _ _ (by decide) (by omega),far]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have low := ((BitVec.ofNat 32 w).extractLsb' 29 2).isLt
    rw [BitVec.toNat_append,Nat.shiftLeft_eq,Nat.mul_comm _ (2^2),← Nat.two_pow_add_eq_or_of_lt low,BitVec.toNat_ofNat]
    omega
  simp [Registers.step,a,is,r,b]

theorem step_add (is : w &&& 0xffc00000 = 0x91000000) (r : w%32 ≠ 31) {v : Value} (known : s.known.lookup (w/32%32) = some v) :
    s.step cell at_ w = some (s.set (w%32) { v with offset := v.offset+Image.bits w 10 12 }) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd is (by decide)
  have b := masked is 0x9f000000 (by decide)
  simp [Registers.step,a,is,b,r,known]

/-- An access with an offset that counts its size. -/
theorem step_access (is : w &&& 0x3b000000 = 0x39000000) {v : Value} (known : s.known.lookup (w/32%32) = some v) :
    s.step cell at_ w = some (match scale (BitVec.ofNat 32 w) with
      | some k => s.touch cell (w &&& 0xffc00000) (w%32) { v with offset := v.offset+2^k*Image.bits w 10 12 }
      | none => s.through w) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd is (by decide)
  have b : w &&& 0x9f000000 ≠ 0x90000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked is 0x1b000000 (by decide); simp_all
  have c : w &&& 0x9f000000 ≠ 0x10000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked is 0x1b000000 (by decide); simp_all
  have d : w &&& 0xffc00000 ≠ 0x91000000 := fun h => by
    have := masked h 0x3b000000 (by decide); simp_all
  simp [Registers.step,a,b,c,d,is,known]
  cases scale (BitVec.ofNat 32 w) <;> rfl

theorem step_through (is : w &&& 0x3b000000 = 0x38000000) : s.step cell at_ w = some (s.through w) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd is (by decide)
  have b : w &&& 0x9f000000 ≠ 0x90000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked is 0x1b000000 (by decide); simp_all
  have c : w &&& 0x9f000000 ≠ 0x10000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked is 0x1b000000 (by decide); simp_all
  have d : w &&& 0xffc00000 ≠ 0x91000000 := fun h => by
    have := masked h 0x3b000000 (by decide); simp_all
  simp [Registers.step,a,b,c,d,is]

theorem step_literal {code : Nat} (is : literal w = some code) (kind : w &&& 0x3b000000 = 0x18000000) :
    s.step cell at_ w = some (s.touch cell code (w%32) ⟨none,at_+4*extend 19 (Image.bits w 5 19)⟩) := by
  have a : w ≠ 0xd503201f := by rintro rfl; exact absurd kind (by decide)
  have b : w &&& 0x9f000000 ≠ 0x90000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked kind 0x1b000000 (by decide); simp_all
  have c : w &&& 0x9f000000 ≠ 0x10000000 := fun h => by
    have := masked h 0x1b000000 (by decide); have := masked kind 0x1b000000 (by decide); simp_all
  have d : w &&& 0xffc00000 ≠ 0x91000000 := fun h => by
    have := masked h 0x3b000000 (by decide); simp_all
  simp [Registers.step,a,b,c,d,is,kind]
end

/-- What an access does depends on the address and, if it stores, on the value. -/
theorem touch_last {cell} {s t : Registers} {code r : Nat} {a : Value}
    (same : code &&& 0x00400000 ≠ 0 ∨ code &&& 0x04800000 = 0x00800000 ∨
      s.known.lookup (if code &&& 0x04000000 != 0 then r+32 else r) = t.known.lookup (if code &&& 0x04000000 != 0 then r+32 else r)) :
    (s.touch cell code r a).last = (t.touch cell code r a).last ∧ (s.touch cell code r a).last.isSome = true := by
  unfold Registers.touch
  generalize (if code &&& 0x04000000 != 0 then r+32 else r) = q at *
  dsimp only
  split
  · split <;> simp [Registers.set]
  · split
    · simp
    · rename_i no
      simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,not_or] at no
      simp only [no.1,no.2,false_or] at same
      simp_all

theorem run_two {cell a b v w} : run cell [(a,v),(b,w)] =
    ((({} : Registers).step cell a v).bind fun s => s.step cell b w).bind (·.last) := by
  simp only [run,List.foldlM_cons,List.foldlM_nil]
  cases Registers.step cell {} a v <;> simp

theorem run_three {cell a b c u v w} : run cell [(a,u),(b,v),(c,w)] =
    (((({} : Registers).step cell a u).bind fun s => s.step cell b v).bind fun s => s.step cell c w).bind (·.last) := by
  simp only [run,List.foldlM_cons,List.foldlM_nil]
  cases Registers.step cell {} a u <;> simp

/-- Two instructions that leave an address in a register, and nothing else of note. -/
def Makes (cell : Nat → Option Int) (a b v w r : Nat) (t : Int) : Prop :=
  ∃ s, ((({} : Registers).step cell a v).bind fun s => s.step cell b w) = some s ∧ s.last = some (.value r ⟨none,t⟩) ∧
    s.known.lookup r = some ⟨none,t⟩ ∧ ∀ k, k ≠ r → s.known.lookup k = none

theorem Makes.run {cell a b v w r t} (h : Makes cell a b v w r t) : run cell [(a,v),(b,w)] = some (.value r ⟨none,t⟩) := by
  obtain ⟨s,run,last,_⟩ := h
  rw [run_two,run,Option.bind_some,last]

theorem lookup_one {β} {r k : Nat} {v : β} {l : List (Nat × β)} : ((r,v) :: l).lookup k = if k = r then some v else l.lookup k := by
  by_cases h : k = r
  · subst h; simp
  · simp [List.lookup_cons,h,beq_false_of_ne h]

/-- `adrp; add` -/
theorem makes_add {cell} {a b v w : Nat} (page : v &&& 0x9f000000 = 0x90000000) (add : w &&& 0xffc00000 = 0x91000000)
    (r : v%32 ≠ 31) (from_ : w/32%32 = v%32) (to : w%32 = v%32) :
    Makes cell a b v w (v%32) (pageOf a+4096*far v+Image.bits w 10 12) := by
  refine ⟨_,by rw [step_page page r,Option.bind_some,step_add add (by omega) (v := ⟨none,_⟩) (by rw [from_]; simp [Registers.set]; rfl)],
    by simp [Registers.set,to],by simp [Registers.set,to],fun k hk => ?_⟩
  simp [Registers.set,lookup_one,to,hk]

/-- `adr; nop` -/
theorem makes_near {cell} {a b v : Nat} (near : v &&& 0x9f000000 = 0x10000000) (r : v%32 ≠ 31) :
    Makes cell a b v nothing (v%32) (a+far v) := by
  refine ⟨_,by rw [step_near near r,Option.bind_some,step_nothing],by simp [Registers.set],by simp [Registers.set],fun k hk => ?_⟩
  simp [Registers.set,lookup_one,hk]

/-- `adrp; ldr` from a cell that holds an address of this image -/
theorem makes_load {cell} {a b v w : Nat} {t : Int} (page : v &&& 0x9f000000 = 0x90000000) (load : w &&& 0xffc00000 = 0xf9400000)
    (r : v%32 ≠ 31) (from_ : w/32%32 = v%32) (to : w%32 = v%32) {slot : Nat}
    (at_ : pageOf a+4096*far v+8*Image.bits w 10 12 = slot) (holds : cell slot = some t) :
    Makes cell a b v w (v%32) t := by
  have size : scale (BitVec.ofNat 32 w) = some 3 := by
    have all : ∀ x : BitVec 32, x &&& 0xffc00000#32 = 0xf9400000#32 → scale x = some 3 := by
      intro x h
      have a : x &&& 0x1fc00000#32 = 0x19400000#32 := by
        rw [show (0x1fc00000#32) = 0xffc00000#32 &&& 0x1fc00000#32 from rfl,← BitVec.and_assoc,h]; rfl
      have b : x &&& 0x3b000000#32 = 0x39000000#32 := by
        rw [show (0x3b000000#32) = 0xffc00000#32 &&& 0x3b000000#32 from rfl,← BitVec.and_assoc,h]; rfl
      have c : x &&& 0x04800000#32 = 0#32 := by
        rw [show (0x04800000#32) = 0xffc00000#32 &&& 0x04800000#32 from rfl,← BitVec.and_assoc,h]; rfl
      have d : x >>> 30 = 3#32 := by
        rw [show x >>> 30 = (x &&& 0xffc00000#32) >>> 30 by
          
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          match i with
          | 0 => simp
          | 1 => simp
          | i+2 => rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge _ _ (by omega),
              BitVec.getLsbD_of_ge _ _ (by omega)]]
        rw [h]; rfl
      simp [scale,a,b,c,d]
    apply all
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,BitVec.toNat_ofNat]
    have := Nat.and_mod_two_pow (a := w) (b := 0xffc00000) (n := 32)
    simpa [load] using this.symm
  have kind := masked load 0x3b000000 (by decide)
  refine ⟨_,by rw [step_page page r,Option.bind_some,step_access kind (v := ⟨none,_⟩) (by rw [from_]; simp [Registers.set]; rfl),size],?_⟩
  simp only [Registers.touch,load]
  have there : pageOf a+4096*far v+2^3*(Image.bits w 10 12 : Nat) = slot := by simpa using at_
  simp only [there,Int.natCast_nonneg,Int.toNat_natCast,holds,ite_true,and_self]
  refine ⟨by simp [Registers.set,to],by simp [Registers.set,to],fun k hk => ?_⟩
  simp [Registers.set,lookup_one,to,hk]

/-- `adrp; nop` -/
theorem makes_page {cell} {a b v : Nat} (page : v &&& 0x9f000000 = 0x90000000) (r : v%32 ≠ 31) :
    Makes cell a b v nothing (v%32) (pageOf a+4096*far v) := by
  refine ⟨_,by rw [step_page page r,Option.bind_some,step_nothing],by simp [Registers.set],by simp [Registers.set],fun k hk => ?_⟩
  simp [Registers.set,lookup_one,hk]

/-- An access after other instructions that give the same address. -/
theorem access_same {cell} {a b c v w v' w' m r : Nat} {t : Int} (old : Makes cell a b v w r t) (new : Makes cell a b v' w' r t)
    (kind : m &&& 0x3a000000 = 0x38000000) (base : m/32%32 = r) :
    (run cell [(a,v'),(b,w'),(c,m)]).isSome = true ∧ run cell [(a,v'),(b,w'),(c,m)] = run cell [(a,v),(b,w),(c,m)] := by
  obtain ⟨s,runs,_,known,others⟩ := old
  obtain ⟨s',runs',_,known',others'⟩ := new
  have same : ∀ k, s'.known.lookup k = s.known.lookup k := fun k => by
    by_cases h : k = r
    · rw [h,known,known']
    · rw [others k h,others' k h]
  have which : m &&& 0x3b000000 = 0x39000000 ∨ m &&& 0x3b000000 = 0x38000000 := by
    have split_ : m &&& 0x3b000000 = (m &&& 0x3a000000) ||| (m &&& 2^24) := by
      rw [← Nat.and_or_distrib_left]; rfl
    have one : m &&& 2^24 = 0 ∨ m &&& 2^24 = 2^24 := by
      cases h : m.testBit 24
      · left; apply Nat.eq_of_testBit_eq; intro i
        by_cases e : 24 = i
        · subst e; simp [h]
        · simp [Nat.testBit_two_pow_of_ne e]
      · right; apply Nat.eq_of_testBit_eq; intro i
        by_cases e : 24 = i
        · subst e; simp [h]
        · simp [Nat.testBit_two_pow_of_ne e]
    rw [split_,kind]
    rcases one with h | h <;> rw [h] <;> decide
  rw [run_three,run_three,runs,runs',Option.bind_some,Option.bind_some]
  rcases which with h | h
  · rw [step_access h (by rw [base]; exact known'),step_access h (by rw [base]; exact known)]
    split
    · exact ⟨(touch_last (s := s') (t := s') (.inr (.inr rfl))).2,(touch_last (.inr (.inr (same _)))).1⟩
    · simp [Registers.through,same]
  · rw [step_through h,step_through h]
    simp [Registers.through,same]

/-- What a load relative to its own address has to be to do the work of another one. -/
structure Stands (at_ m l : Nat) (t : Int) : Prop where
  kind : l &&& 0x3b000000 = 0x18000000
  code : literal l = some (m &&& 0xffc00000)
  load : m &&& 0xffc00000 &&& 0x00400000 ≠ 0 ∨ m &&& 0xffc00000 &&& 0x04800000 = 0x00800000
  old : m &&& 0x3b000000 = 0x39000000
  register : l%32 = m%32
  address : ∃ k, scale (BitVec.ofNat 32 m) = some k ∧ (at_ : Int)+4*extend 19 (Image.bits l 5 19) = t+2^k*Image.bits m 10 12

theorem Stands.same {cell} {s : Registers} {at_ m l r : Nat} {t : Int} (h : Stands at_ m l t) (base : m/32%32 = r)
    (known : s.known.lookup r = some ⟨none,t⟩) (s' : Registers) :
    ((s'.step cell at_ l).bind (·.last)).isSome = true ∧ (s'.step cell at_ l).bind (·.last) = (s.step cell at_ m).bind (·.last) := by
  obtain ⟨k,size,address⟩ := h.address
  rw [step_literal h.code h.kind,step_access h.old (by rw [base]; exact known),size,address,h.register]
  have := touch_last (cell := cell) (s := s') (t := s) (code := m &&& 0xffc00000) (r := m%32)
    (a := ⟨none,t+2^k*Image.bits m 10 12⟩) (by rcases h.load with h | h; exact .inl h; exact .inr (.inl h))
  exact ⟨this.2,this.1⟩

theorem literal_same {cell} {a b c v w m l r : Nat} {t : Int} (old : Makes cell a b v w r t) (base : m/32%32 = r)
    (new : Stands c m l t) : (run cell [(a,nothing),(b,nothing),(c,l)]).isSome = true ∧
      run cell [(a,nothing),(b,nothing),(c,l)] = run cell [(a,v),(b,w),(c,m)] := by
  obtain ⟨s,runs,_,known,_⟩ := old
  rw [run_three,run_three,runs,step_nothing,Option.bind_some,step_nothing]
  exact new.same base known _

/-- `adrp; ldr` -/
theorem page_literal_same {cell} {a b v m l : Nat} (page : v &&& 0x9f000000 = 0x90000000) (r : v%32 ≠ 31) (base : m/32%32 = v%32)
    (new : Stands b m l (pageOf a+4096*far v)) : (run cell [(a,nothing),(b,l)]).isSome = true ∧
      run cell [(a,nothing),(b,l)] = run cell [(a,v),(b,m)] := by
  rw [run_two,run_two,step_nothing,step_page page r]
  exact new.same base (by simp [Registers.set]) _

/-- `adrp; add` and an access, whose offset can take what `add` adds unless it stores the register itself. -/
theorem fold_same {cell} {a b c v w m l r k : Nat} {t p : Int} (old : Makes cell a b v w r t) (new : Makes cell a b v nothing r p)
    (kind : m &&& 0x3b000000 = 0x39000000) (kind' : l &&& 0x3b000000 = 0x39000000) (code : l &&& 0xffc00000 = m &&& 0xffc00000)
    (base : m/32%32 = r) (base' : l/32%32 = r) (register : l%32 = m%32) (size : scale (BitVec.ofNat 32 m) = some k)
    (size' : scale (BitVec.ofNat 32 l) = some k) (address : p+2^k*(Image.bits l 10 12 : Nat) = t+2^k*(Image.bits m 10 12 : Nat))
    (safe : m &&& 0xffc00000 &&& 0x00400000 ≠ 0 ∨ m &&& 0xffc00000 &&& 0x04800000 = 0x00800000 ∨
      m &&& 0xffc00000 &&& 0x04000000 ≠ 0 ∨ m%32 ≠ r ∨ p = t) (_small : r < 32) :
    (run cell [(a,v),(b,nothing),(c,l)]).isSome = true ∧ run cell [(a,v),(b,nothing),(c,l)] = run cell [(a,v),(b,w),(c,m)] := by
  obtain ⟨s,runs,_,known,others⟩ := old
  obtain ⟨s',runs',_,known',others'⟩ := new
  rw [run_three,run_three,runs,runs',Option.bind_some,Option.bind_some,step_access kind (by rw [base]; exact known),
    step_access kind' (by rw [base']; exact known'),size,size',code,register]
  dsimp only
  rw [address]
  have := touch_last (cell := cell) (s := s') (t := s) (code := m &&& 0xffc00000) (r := m%32)
    (a := ⟨none,t+2^k*Image.bits m 10 12⟩) (by
      rcases safe with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ?_)
        rw [ite_eq_left (by simpa using h),others _ (by omega),others' _ (by omega)]
      · refine .inr (.inr ?_)
        split
        · rw [others _ (by omega),others' _ (by omega)]
        · rw [others _ h,others' _ h]
      · refine .inr (.inr ?_)
        subst h
        generalize (if m &&& 0xffc00000 &&& 0x04000000 != 0 then m%32+32 else m%32) = q
        by_cases h : q = r
        · rw [h,known,known']
        · rw [others _ h,others' _ h])
  exact ⟨this.2,this.1⟩

end MachoLink.Meaning
