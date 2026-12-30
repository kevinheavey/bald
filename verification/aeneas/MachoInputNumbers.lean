import LebReference
import MachoInputCommands

/-! LEB128 numbers in a Mach-O object. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow
open CoreLink (getUnsigned)
open bald_binary_read (shifts shift next_shift no_shift first_shifts shift_val)
namespace MachoInput
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Take a step that returns a pair off a run. -/
macro "two " h:ident " with " x:ident y:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

/-- The same for three values. -/
macro "three " h:ident " with " x:ident y:ident z:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨⟨$x:ident,$y:ident,$z:ident⟩,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))


theorem byte_ok {d : Slice Std.U8} {p q : Std.Usize} {r} (h : bald_macho_atoms.bald_binary_read.leb128.byte d p = ok (.Ok r,q)) : d.val[p.val]? = some r ∧ q.val = p.val + 1 := by
  unfold bald_macho_atoms.bald_binary_read.leb128.byte at h
  peel h with o got_
  have got_ : d.val[p.val]? = o := by rw [← same got_]; rfl
  peel h with r1 e1
  peel h with cf e2
  rcases branched.mp e2 with ⟨v,rfl,rfl⟩ | ⟨_,_,rfl⟩
  · have := supplied (o := o) (by rw [e1])
    subst this
    peel h with p1 e3
    cases same h
    have lt := (List.getElem?_eq_some_iff.mp got_).1
    refine ⟨got_,?_⟩
    have : q.val = p.val + (1#usize).val := by
      first
        | exact plus e3
        | exact wrapped (m := Slice.len d) e3 (by show _ + 1 ≤ d.val.length; exact lt)
    exact this
  · exfalso
    peel h with r2 e3
    cases same h
    exact residual e3

/-- The reference's reader takes one byte after another. -/
theorem unsigned_byte {d : List Std.U8} {p bits : Nat} {b : Std.U8} (h : d[p]? = some b) :
    getUnsigned bits (bytes d) p = if b.val < 128 then (if b.val < 2^bits then .ok (b.val,p+1) else .error s!"number too large at {p+1}")
      else if bits ≤ 7 then .error s!"number too long at {p+1}" else match getUnsigned (bits-7) (bytes d) (p+1) with
        | .ok (v,q) => .ok (b.val-128+128*v,q)
        | .error e => .error e := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [CoreLink.getUnsigned_step]
  have h' : p < (bytes d).size := by simpa using lt
  have byte : ((bytes d)[p]'h').toNat = d[p].val := by
    change ((bytes d).data[p]).toNat = _
    simp [bytes,raw]
  simp only [h',↓reduceDIte,byte]
  rfl

theorem no_more {d : Slice Std.U8} {p q : Std.Usize} {a v : Std.U64} (h : bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop (shifts 10) d p a = ok (.Ok v,q)) : False := by
  unfold bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop at h
  rw [loop] at h
  peel h with r step
  try dsimp only at step
  unfold bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop.body at step
  two step with o it next
  rw [no_shift] at next
  cases same next
  cases same step
  cases same h

theorem digits_ok {d : Slice Std.U8} : ∀ (left k : Nat), k + left = 10 → ∀ (p q : Std.Usize) (a v : Std.U64), a.val < 2^(7*k) →
    bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop (shifts k) d p a = ok (.Ok v,q) →
    ∃ m, getUnsigned (64-7*k) (bytes d.val) p.val = .ok (m,q.val) ∧ v.val = a.val + m*2^(7*k) ∧ p.val < q.val ∧ q.val ≤ d.val.length
  | left, k, count, p, q, a, v, small, h => by
    unfold bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop at h
    rw [loop] at h
    peel h with r step
    try dsimp only at step
    unfold bald_macho_atoms.bald_binary_read.leb128.read_uleb128_loop.body at step
    two step with o it next
    rcases Nat.lt_or_ge k 10 with lt | ge
    rotate_left
    · obtain rfl : k = 10 := by omega
      rw [no_shift] at next
      cases same next
      cases same step
      cases same h
    rw [next_shift k lt] at next
    cases same next
    try dsimp only at step
    two step with r1 p1 one
    peel step with cf e2
    rcases branched.mp e2 with ⟨b,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    rotate_left
    · exfalso
      peel step with r2 e3
      cases same step
      cases same h
      exact residual e3
    obtain ⟨here,p1_⟩ := byte_ok one
    have in_ := (List.getElem?_eq_some_iff.mp here).1
    try dsimp only at step
    peel step with low e3
    peel step with payload e4
    have payload_ : payload.val = b.val % 128 := by
      rw [← same e4,← bald_binary_read.low_bits,same e3]
      show (BitVec.setWidth 64 low.bv).toNat = low.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans low.bv.isLt (by decide))
    have shift_ := shift_val k lt
    -- What remains once the last digit is known to fit.
    have rest {i1 w : Std.U64} {i2 : Std.U8} (fits : k = 9 → payload.val ≤ 1) (moved : payload <<< shift k = ok i1 ∨ lift (Std.U64.wrapping_shl payload (IScalar.hcast .U32 (shift k))) = ok i1) (joined : lift (a ||| i1) = ok w) (top : lift (b &&& 128#u8) = ok i2)
        (step : (if i2 = 0#u8 then ok (done (.Ok w,p1)) else ok (cont (shifts (k+1),p1,w))) = ok r) : ∃ m, getUnsigned (64-7*k) (bytes d.val) p.val = .ok (m,q.val) ∧ v.val = a.val + m*2^(7*k) ∧ p.val < q.val ∧ q.val ≤ d.val.length := by
      have w_ : w.val = a.val + b.val % 128 * 2^(7*k) := by
        have count_ : (shift k).toNat = 7*k := by
          show Int.toNat (shift k).val = _
          omega
        have inside : 0 ≤ (shift k).val ∧ (shift k).toNat < UScalarTy.U64.numBits := ⟨by omega,by rw [count_]; show _ < 64; omega⟩
        have e : i1.bv = payload.bv <<< (7*k) := by
          rw [← count_]
          rcases moved with moved | moved
          · rw [Straight.shl payload (shift k) inside] at moved; rw [← same moved]
          · rw [← same moved,Straight.shlU64 payload (shift k) inside]
        have w_ : w.bv = BitVec.ofNat 64 (a.val + b.val % 128 * 2^(7*k)) := by
          rw [← same joined,← bald_binary_read.join _ _ _ small,← payload_]
          show a.bv ||| i1.bv = _
          have again (x : Std.U64) : BitVec.ofNat 64 x.val = x.bv := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.bv.isLt)
          rw [e,again,again]
        show w.bv.toNat = _
        rw [w_,BitVec.toNat_ofNat]
        refine Nat.mod_eq_of_lt ?_
        by_cases last : k = 9
        · subst last
          have := fits rfl
          have := Nat.mul_le_mul_right (2^(7*9)) (payload_ ▸ this)
          omega
        · have := Nat.mul_le_mul_right (2^(7*k)) (show b.val % 128 + 1 ≤ 128 by omega)
          rw [Nat.add_mul] at this
          have up : 2^(7*k) ≤ 2^(7*8) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have stop : i2 = 0#u8 ↔ b.val < 128 := by rw [← same top]; exact bald_binary_read.high_bit b
      rw [unsigned_byte here]
      rcases tested step with ⟨yes,step⟩ | ⟨no,step⟩
      · have small_ := stop.mp yes
        cases same step
        cases same h
        rw [Nat.mod_eq_of_lt small_] at w_ payload_
        have : b.val < 2^(64-7*k) := by
          by_cases last : k = 9
          · subst last; have := fits rfl; omega
          · exact Nat.lt_of_lt_of_le small_ (show 2^7 ≤ 2^(64-7*k) from Nat.pow_le_pow_right (by decide) (by omega))
        refine ⟨b.val,?_,w_,by omega,by omega⟩
        rw [ite_eq_left small_,ite_eq_left this,p1_]
      · have big := mt stop.mpr no
        cases same step
        have room : w.val < 2^(7*(k+1)) := by
          rw [w_,Nat.mul_add,Nat.pow_add]
          have : b.val % 128 < 128 := Nat.mod_lt _ (by decide)
          have := Nat.mul_le_mul_right (2^(7*k)) (show b.val % 128 + 1 ≤ 128 by omega)
          rw [Nat.add_mul] at this
          omega
        match left with
        | 0 => omega
        | left+1 =>
        have more : ¬64-7*k ≤ 7 := by
          intro le
          have : k = 9 := by omega
          subst this
          exact no_more h
        obtain ⟨m,read,value,up,within⟩ := digits_ok left (k+1) (by omega) p1 q w v room h
        refine ⟨b.val-128+128*m,?_,?_,by omega,within⟩
        · rw [ite_eq_right big,ite_eq_right more,show 64-7*k-7 = 64-7*(k+1) by omega,← p1_,read]
        · have byte : b.val < 256 := b.hBounds
          rw [value,w_,Nat.mul_add 7,Nat.pow_add,show b.val % 128 = b.val-128 by omega,Nat.add_mul]
          have : m*(2^(7*k)*2^(7*1)) = 128*m*2^(7*k) := by rw [show (2:Nat)^(7*1) = 128 by rfl]; rw [Nat.mul_comm (2^(7*k)),← Nat.mul_assoc,Nat.mul_comm m]
          omega
    rcases tested step with ⟨last,step⟩ | ⟨early,step⟩
    · rcases tested step with ⟨_,step⟩ | ⟨fits,step⟩
      · cases same step; cases same h
      peel step with i1 m1
      peel step with w m2
      peel step with i2 m3
      exact rest (fun _ => by have : ¬ (1#u64 : Std.U64).val < payload.val := fits; simpa using this) (by first | exact .inl m1 | exact .inr m1) m2 m3 step
    · peel step with i1 m1
      peel step with w m2
      peel step with i2 m3
      exact rest (fun e => absurd (by subst e; rfl) early) (by first | exact .inl m1 | exact .inr m1) m2 m3 step

/-- **A number that Bald reads is the one that the Lean linker reads,** and ends at the same place. -/
theorem uleb_ok {d : Slice Std.U8} {p q : Std.Usize} {v} (h : bald_macho_atoms.bald_binary_read.leb128.read_uleb128 d p = ok (.Ok v,q)) :
    getUnsigned 64 (bytes d.val) p.val = .ok (v.val,q.val) ∧ p.val < q.val ∧ q.val ≤ d.val.length := by
  unfold bald_macho_atoms.bald_binary_read.leb128.read_uleb128 at h
  peel h with r e1
  cases same e1
  peel h with it e2
  rw [first_shifts 0 0#i32 (by decide) rfl] at e2
  cases same e2
  obtain ⟨m,read,value,up,within⟩ := digits_ok 10 0 rfl p q 0#u64 v (by decide) h
  have : v.val = m := by simpa using value
  exact ⟨by rw [this]; exact read,up,within⟩

#print axioms uleb_ok
end MachoInput
