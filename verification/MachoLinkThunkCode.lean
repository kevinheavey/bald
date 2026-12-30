import MachoLinkBaldCells

/-! The code of Bald's thunks, as the claim reads it. -/
namespace MachoLink.Bald
open CoreLink (require)
open MachoLink.Meaning MachoLink.Reloc
open MachoLink.Tables (le Holds)

/-- A thunk at `v` for `t`: one branch where that reaches, or the address in two parts and a jump. -/
inductive ThunkCode (v t : Nat) : List UInt8 → Prop
  | near {w : Nat} (fills : Form.branch.write 0x14000000 v t = .ok w) (rest : List UInt8) (size : rest.length = 8) : ThunkCode v t (le 4 w ++ rest)
  | far {w x : Nat} (page : Form.page.write 0x90000010 v t = .ok w) (low : Form.low.write 0x91000210 (v+4 : Nat) t = .ok x) :
      ThunkCode v t (le 4 w ++ le 4 x ++ le 4 0xd61f0200)

private theorem outside {old : BitVec 32} {lo w : Nat} (v : BitVec w) (mask : BitVec 32) (apart : ∀ i < 32, lo ≤ i ∧ i < lo+w → mask.getLsbD i = false) :
    Reloc.insert old lo v &&& mask = old &&& mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and,BitVec.getLsbD_and,insert_get _ _ _ _ hi]
  split
  · rename_i h; simp [apart i hi h]
  · rfl

private theorem small (i : BitVec 32) : i.toNat < 256^4 := i.isLt

private theorem masked {i m c : BitVec 32} (h : i &&& m = c) : i.toNat &&& m.toNat = c.toNat := by
  rw [← h,BitVec.toNat_and]

theorem near_word {v t w : Nat} (h : Form.branch.write 0x14000000 v t = .ok w) : w < 256^4 ∧ w &&& 0xfc000000 = 0x14000000 := by
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨_,h⟩ := require_then h
  cases h
  refine ⟨small _,masked (m := 0xfc000000#32) (c := 0x14000000#32) ?_⟩
  rw [outside _ _ (by decide)]; decide

theorem page_word {v t w : Nat} (h : Form.page.write 0x90000010 v t = .ok w) : w < 256^4 ∧ w &&& 0x9f00001f = 0x90000010 := by
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨_,h⟩ := require_then h
  cases h
  refine ⟨small _,masked (m := 0x9f00001f#32) (c := 0x90000010#32) ?_⟩
  rw [outside _ _ (by decide),outside _ _ (by decide)]; decide

theorem low_word {v t w : Nat} (h : Form.low.write 0x91000210 v t = .ok w) : w < 256^4 ∧ w &&& 0xffc003ff = 0x91000210 := by
  dsimp only [Form.write] at h
  rw [show scale (BitVec.ofNat 32 0x91000210) = some 0 by decide] at h
  obtain ⟨_,h⟩ := require_then h
  cases h
  refine ⟨small _,masked (m := 0xffc003ff#32) (c := 0x91000210#32) ?_⟩
  rw [outside _ _ (by decide)]; decide

variable {l : Link} {s : Seen} {im : Image} {r : Referent} {via : Option String} {v t at_ n : Nat} {code : List UInt8}

/-- **The code of a thunk leads** to where its target leads. -/
theorem code_leads (is : ThunkCode v t code) (arch : s.view.arch ≠ .x64) (there : ∀ n ≤ Layout.thunkSize, s.view.position v n = some at_)
    (holds : Holds s.bytes at_ code) (leads : l.Leads s im r n t via) : l.Leads s im r (n+1) v via := by
  unfold Link.Leads
  cases is with
  | near fills rest size =>
    obtain ⟨fit,mark⟩ := near_word fills
    have word := MachoLink.Tables.number_le (MachoLink.Tables.holds_append.mp holds).1 fit
    refine .inr (.inr (.inr ⟨t,?_,leads⟩))
    have first : s.number v 4 = some _ := congrArg (Option.map _) (there 4 (by decide))
    rw [show (fun p => Relr.Elf.number s.bytes p 4) at_ = _ from word] at first
    unfold Link.jump
    rw [first]
    simp [arch,mark,Form.read_write fills,Form.expects,guard]
  | far page low =>
    obtain ⟨fit,mark⟩ := page_word page
    obtain ⟨fit',mark'⟩ := low_word low
    obtain ⟨h,last⟩ := MachoLink.Tables.holds_append.mp holds
    obtain ⟨first,second⟩ := MachoLink.Tables.holds_append.mp h
    have size := last.end
    simp only [MachoLink.Tables.le_length,List.length_append] at second last size
    refine .inr (.inr (.inl ⟨at_,there _ (Nat.le_refl _),t,?_,arch,leads⟩))
    have w0 := MachoLink.Tables.number_le first fit
    have w1 := MachoLink.Tables.number_le second fit'
    have w2 := MachoLink.Tables.number_le last (by decide)
    have r0 := Form.read_write page
    have r1 := Form.read_write low
    unfold Thunks.target
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show 4*2 = 8 from rfl,w0,w1,w2,mark,mark',r0,r1,Form.expects]
    have fits : at_+12 ≤ s.bytes.size := by omega
    have whole : MachoLink.Reloc.pageOf t+(t : Int) % 4096 = t := by unfold pageOf; omega
    simp [fits,whole,guard]

/-! ### Import stubs -/

private theorem block {w s n v : Nat} (h : w / 2^s % 2^n = v) {i : Nat} (low : s ≤ i) (high : i < s+n) : w.testBit i = v.testBit (i-s) := by
  rw [← h,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [show i-s < n by omega,show i-s+s = i by omega]

private theorem mask_is {w m c : Nat} (hm : m < 2^32) (hc : c < 2^32) (h : ∀ i < 32, m.testBit i = true → w.testBit i = c.testBit i)
    (out : ∀ i < 32, m.testBit i = false → c.testBit i = false) : w &&& m = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases lt : i < 32
  · cases on : m.testBit i with
    | true => rw [h i lt on,Bool.and_true]
    | false => rw [out i lt on,Bool.and_false]
  · have big {n : Nat} (h : n < 2^32) : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [big hm,big hc,Bool.and_false]

private theorem adrp_mask {w : Nat} (a : w / 2^0 % 2^5 = 16) (b : w / 2^24 % 2^5 = 16) (c : w / 2^31 % 2^1 = 1) : w &&& 0x9f00001f = 0x90000010 := by
  refine mask_is (by decide) (by decide) (fun i lt on => ?_) (by decide)
  rcases (show ∀ i < 32, (0x9f00001f : Nat).testBit i = true → i < 5 ∨ (24 ≤ i ∧ i < 29) ∨ (31 ≤ i ∧ i < 32) by decide) i lt on with h | h | h
  · rw [block a (by omega) (by omega)]; exact (show ∀ i < 5, (16 : Nat).testBit (i-0) = (0x90000010 : Nat).testBit i by decide) i h
  · rw [block b h.1 h.2]; exact (show ∀ i < 32, 24 ≤ i → i < 29 → (16 : Nat).testBit (i-24) = (0x90000010 : Nat).testBit i by decide) i lt h.1 h.2
  · rw [block c h.1 h.2]; exact (show ∀ i < 32, 31 ≤ i → (1 : Nat).testBit (i-31) = (0x90000010 : Nat).testBit i by decide) i lt h.1

private theorem load_mask {w : Nat} (a : w / 2^0 % 2^10 = 528) (b : w / 2^22 % 2^10 = 997) : w &&& 0xffc003ff = 0xf9400210 := by
  refine mask_is (by decide) (by decide) (fun i lt on => ?_) (by decide)
  rcases (show ∀ i < 32, (0xffc003ff : Nat).testBit i = true → i < 10 ∨ (22 ≤ i ∧ i < 32) by decide) i lt on with h | h
  · rw [block a (by omega) (by omega)]; exact (show ∀ i < 10, (528 : Nat).testBit (i-0) = (0xf9400210 : Nat).testBit i by decide) i h
  · rw [block b h.1 h.2]; exact (show ∀ i < 32, 22 ≤ i → (997 : Nat).testBit (i-22) = (0xf9400210 : Nat).testBit i by decide) i lt h.1

/-- The parts of `adrp x16`, by where they are in the word. -/
private theorem adrp_parts {d : Nat} (small : d < 2^21) : let w := MachoLink.Tables.pack (MachoLink.Tables.adrp 16 d)
    w < 256^4 ∧ w / 2^0 % 2^5 = 16 ∧ w / 2^5 % 2^19 = d/4 ∧ w / 2^24 % 2^5 = 16 ∧ w / 2^29 % 2^2 = d%4 ∧ w / 2^31 % 2^1 = 1 := by
  have ok : MachoLink.Tables.fits (MachoLink.Tables.adrp 16 d) = true := by simp [MachoLink.Tables.adrp]; omega
  have parts := MachoLink.Tables.unpack_pack ok
  have size := MachoLink.Tables.pack_lt ok
  rw [show ((MachoLink.Tables.adrp 16 d).map (·.1)).sum = 32 from rfl,show (2^32 : Nat) = 256^4 by decide] at size
  intro w
  change MachoLink.Tables.unpack [5,19,5,2,1] w = [16,d/4,16,d%4,1] at parts
  simp only [MachoLink.Tables.unpack,Nat.div_div_eq_div_mul,List.cons.injEq,and_true] at parts
  obtain ⟨a,b,c,e,f⟩ := parts
  exact ⟨size,by simpa using a,b,c,e,f⟩

private theorem load_parts {low : Nat} (small : low < 4096) : let w := MachoLink.Tables.pack (MachoLink.Tables.loadSlot low)
    w < 256^4 ∧ w / 2^0 % 2^10 = 528 ∧ w / 2^10 % 2^12 = low/8 ∧ w / 2^22 % 2^10 = 997 := by
  have ok : MachoLink.Tables.fits (MachoLink.Tables.loadSlot low) = true := by simp [MachoLink.Tables.loadSlot]; omega
  have parts := MachoLink.Tables.unpack_pack ok
  have size := MachoLink.Tables.pack_lt ok
  rw [show ((MachoLink.Tables.loadSlot low).map (·.1)).sum = 32 from rfl,show (2^32 : Nat) = 256^4 by decide] at size
  intro w
  change MachoLink.Tables.unpack [5,5,12,10] w = [16,16,low/8,997] at parts
  simp only [MachoLink.Tables.unpack,Nat.div_div_eq_div_mul,List.cons.injEq,and_true] at parts
  obtain ⟨a,b,c,e⟩ := parts
  exact ⟨size,by omega,c,e⟩

private theorem byte_at {b : ByteArray} {p : Nat} {c : UInt8} {l : List UInt8} (h : Holds b p (c :: l)) : b.get! p = c := by
  have e : c.toNat = (b.data[p]'h.1).toNat := h.2.1.symm.trans (MachoLink.Tables.byte_getElem h.1)
  rw [UInt8.toNat_inj.mp e]
  exact getElem!_pos b.data p h.1

open MachoLink.Tables (stub) in
/-- The claim finds the slot of a stub that Bald writes. -/
theorem slot_read {arch : Arch} {b : ByteArray} {v slot p : Nat} {code : List UInt8} (plain : arch ≠ .arm64e) (made : stub arch v slot = .ok code)
    (holds : Holds b p code) : stubSlot b arch v p = some (slot,none) := by
  cases arch with
  | arm64e => exact absurd rfl plain
  | arm64 =>
    simp only [stub,CoreLink.bind_ok,MachoLink.Tables.pure_ok,CoreLink.require_ok,decide_eq_true_eq] at made
    obtain ⟨_,aligned,d,hd,rfl⟩ := made
    have small := (MachoLink.Tables.land_reach21 hd).2
    simp only [MachoLink.Tables.reach,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨_,⟨near,far⟩,lands⟩ := hd
    have size := holds.end
    have ⟨h0,h⟩ := MachoLink.Tables.holds_append.mp holds
    have ⟨h1,h2⟩ := MachoLink.Tables.holds_append.mp h
    simp only [MachoLink.Tables.le_length,Nat.add_assoc,List.length_append] at h1 h2 size
    obtain ⟨f0,a0,b0,c0,d0,e0⟩ := adrp_parts small
    obtain ⟨f1,a1,b1,c1⟩ := load_parts (low := slot%4096) (by omega)
    have w0 := MachoLink.Tables.number_le h0 f0
    have w1 := MachoLink.Tables.number_le h1 f1
    have w2 := MachoLink.Tables.number_le h2 (by decide)
    simp only [stubSlot,Nat.mul_zero,Nat.add_zero,Nat.mul_one,show 4*2 = 4+4 from rfl,w0,w1,w2,adrp_mask a0 c0 e0,load_mask a1 c1,
      Image.bits,Nat.shiftRight_eq_div_pow,b0,d0,b1]
    rw [ite_eq_right (by decide),ite_eq_left ⟨by omega,by decide,by decide,by decide⟩]
    have whole : 4*(d/4)+d%4 = d := by omega
    rw [whole]
    unfold extend
    simp only [Nat.add_one_sub_one,Nat.reducePow,Int.reducePow] at near far lands ⊢
    have eight : 8*(slot%4096/8) = slot%4096 := by omega
    have parts : 4096*(slot/4096)+slot%4096 = slot := by omega
    refine congrArg (fun n => some (n,none)) ?_
    clear a0 b0 c0 d0 e0 a1 b1 c1 w0 w1 w2 f0 f1 h0 h1 h2 h holds
    split at lands <;> split <;> omega
  | x64 =>
    simp only [stub,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at made
    obtain ⟨d,hd,rfl⟩ := made
    have small := (MachoLink.Tables.land_reach32 hd).2
    simp only [MachoLink.Tables.reach,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at hd
    obtain ⟨_,⟨near,far⟩,lands⟩ := hd
    have size := holds.end
    have ⟨h0,h1⟩ := MachoLink.Tables.holds_append.mp holds
    simp only [MachoLink.Tables.le_length,List.length_append] at h1 size
    have w1 := MachoLink.Tables.number_le h1 (Nat.lt_of_lt_of_eq small (by decide))
    have g0 : b.get! p = 0xff := byte_at (l := [0x25]) h0
    have g1 : b.get! (p+1) = 0x25 := byte_at (l := []) h0.2.2
    simp only [stubSlot,w1,g0,g1]
    rw [ite_eq_left (by trivial),ite_eq_left ⟨by omega,by trivial,by trivial⟩]
    unfold extend
    simp only [Nat.reduceSub,Nat.reducePow,Int.reducePow] at near far lands ⊢
    refine congrArg (fun n => some (n,none)) ?_
    split at lands <;> split <;> omega

/-- **A stub leads** to the symbol of the cell that it jumps through. -/
theorem stub_leads {slot : Nat} (plain : s.view.arch ≠ .arm64e) (made : MachoLink.Tables.stub s.view.arch v slot = .ok code)
    (there : s.view.position v 6 = some at_) (holds : Holds s.bytes at_ code) (cell : l.Late s im r slot via) : l.Leads s im r (n+1) v via := by
  unfold Link.Leads
  exact .inr (.inl ⟨at_,there,(slot,none),slot_read plain made holds,rfl,cell⟩)

open MachoLink.Tables (stubSize writeStubs) in
/-- Each stub of a list is in the file. -/
theorem stub_at {arch : Arch} {b : ByteArray} : ∀ {slots : List Nat} {v p i slot : Nat} {bytes : List UInt8}, writeStubs arch v slots = .ok bytes →
    Holds b p bytes → slots[i]? = some slot → ∃ code, MachoLink.Tables.stub arch (v+i*stubSize arch) slot = .ok code ∧ Holds b (p+i*stubSize arch) code
  | [], _, _, _, _, _, _, _, h => by simp at h
  | s :: r, v, p, i, slot, bytes, made, holds, h => by
    simp only [writeStubs,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at made
    obtain ⟨c,first,m,rest,rfl⟩ := made
    obtain ⟨here,after⟩ := MachoLink.Tables.holds_append.mp holds
    rw [(MachoLink.Tables.readStub_holds first here).1] at after
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      exact ⟨c,by simpa [h] using first,by simpa using here⟩
    | succ i =>
      obtain ⟨code,one,there⟩ := stub_at rest after (by simpa using h)
      exact ⟨code,by rw [← one,Nat.succ_mul]; congr 1; omega,by rw [Nat.succ_mul,Nat.add_comm (i*_),← Nat.add_assoc]; exact there⟩

open MachoLink.Tables (stubSize writeStubs) in
/-- **Every stub leads to its symbol**, if the file has the list of them, one for the cell of each name, and the cells hold their symbols. -/
theorem stubs_lead {a : Assigned} {x : Selected} {names : List String} {slots : List Nat} {bytes : List UInt8} {start p : Nat} (plain : s.view.arch ≠ .arm64e)
    (places : ∀ n c, a.stub n = some c → ∃ i, names[i]? = some n ∧ c = start+i*stubSize s.view.arch)
    (cells : ∀ (i : Nat) n, names[i]? = some n → ∃ c, a.slot (.name n) = some c ∧ slots[i]? = some c)
    (made : writeStubs s.view.arch start slots = .ok bytes) (holds : Holds s.bytes p bytes)
    (there : ∀ i < names.length, s.view.position (start+i*stubSize s.view.arch) 6 = some (p+i*stubSize s.view.arch))
    (right : ∀ k r c, a.slot k = some c → k.Is x l r → l.Cell s im r c (k.via l)) :
    ∀ n c, a.stub n = some c → l.Leads s im (l.job.resolved.named n) 3 c (l.itself n) := by
  intro n c given
  obtain ⟨i,at_,rfl⟩ := places n c given
  obtain ⟨cell,slot,listed⟩ := cells i n at_
  obtain ⟨code,one,held⟩ := stub_at made holds listed
  exact stub_leads (n := 2) plain one (there i (List.getElem?_eq_some_iff.mp at_).1) held (.inl (right (.name n) _ cell slot rfl))

#print axioms stub_at
#print axioms stubs_lead
#print axioms slot_read
#print axioms stub_leads
#print axioms code_leads
end MachoLink.Bald
