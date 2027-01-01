import InputParse
import LinkBytes
import LinkCrel
import ParseRun

/-! The LEB128 numbers of a compact relocation table. If Bald reads one, the
reference reads the same number and stops at the same byte. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.bald_elf_crel

/-- The step in either overflow mode. -/
macro "either " h:ident : tactic => `(tactic| first | exact .inl $h | exact .inr $h)

/-- A shift in either overflow mode. -/
theorem raised {x z : Std.U64} {s : Std.U32} (small : s.val < 64)
    (h : x <<< s = ok z ∨ lift (Std.U64.wrapping_shl x s) = ok z) : z.val = x.val * 2^s.val % 2^64 := by
  have : z = ⟨x.bv <<< s.val⟩ := by
    rcases h with h | h
    · rw [Straight.shlBy x s small] at h; exact (same h).symm
    · rw [Straight.shlU64By x s small] at h; exact (same h).symm
  rw [this]
  show (x.bv <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rfl

theorem added32 {a b c : Std.U32} (small : a.val + b.val < 2^32)
    (h : a + b = ok c ∨ lift (Std.U32.wrapping_add a b) = ok c) : c.val = a.val + b.val := by
  rcases h with h | h
  · exact plus h
  · rw [← same h,Std.U32.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt small

theorem next_ok {l : List Std.U8} {a c : Std.Usize} {s : Slice Std.U8} (whole : l = s.val) (lt : a.val < l.length)
    (h : a + 1#usize = ok c ∨ lift (Std.Usize.wrapping_add a 1#usize) = ok c) : c.val = a.val + 1 := by
  rcases h with h | h
  · exact plus h
  · refine wrapped (m := s.len) h ?_
    show a.val + 1 ≤ s.val.length
    rw [← whole]; exact lt

/-- The last digit has room for one bit, or for the sign. -/
def Fits (signed : Bool) (i b : Nat) : Prop := i = 9 → b % 128 = 0 ∨ b % 128 = if signed then 127 else 1

/-- What a step of the reader does with byte `x` as digit `i`, after a number `v`. -/
def Agrees (signed : Bool) (x : Option Nat) (i v p : Nat) :
    ControlFlow (Std.Usize × Std.U64 × Std.U32) (core.result.Result Std.U64 Malformed × Std.Usize) → Prop
  | .cont (q,w,s) => ∃ b, x = some b ∧ 128 ≤ b ∧ i < 9 ∧ q.val = p+1 ∧ w.val = v + b%128 * 2^(7*i) ∧ s.val = 7*(i+1)
  | .done (.Ok w,q) => ∃ b, x = some b ∧ b < 128 ∧ Fits signed i b ∧ q.val = p+1 ∧
      w.val = (v + b * 2^(7*i) + if signed ∧ 64 ≤ b ∧ i < 9 then 2^64 - 2^(7*(i+1)) else 0) % 2^64
  | .done (.Err _,q) => x = none ∧ q.val = p ∨ ∃ b, x = some b ∧ q.val = p+1 ∧ (¬Fits signed i b ∨ 128 ≤ b ∧ i = 9)

/-- Two parts of a number whose bits do not meet. -/
theorem union {v n : Nat} (le : n ≤ 64) (small : v < 2^n) (d : Nat) :
    v ||| (d * 2^n % 2^64) = (v + d * 2^n) % 2^64 := by
  have split : (2:Nat)^64 = 2^n * 2^(64-n) := by rw [← Nat.pow_add]; congr 1; omega
  rw [split,Nat.mul_comm d,Nat.mul_mod_mul_left,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt small,Nat.add_comm v,
    Nat.mod_mul,Nat.mul_add_mod,Nat.mod_eq_of_lt small,Nat.mul_add_div (Nat.two_pow_pos n),Nat.div_eq_of_lt small,
    Nat.add_zero,Nat.add_comm]

theorem low_bits (b : Std.U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7

theorem high_bit (b : Std.U8) : (b &&& 128#u8) = 0#u8 ↔ b.val < 128 := by
  have : ∀ x : BitVec 8, x &&& 128#8 = 0#8 ↔ x.toNat < 128 := by decide
  exact (UScalar.eq_equiv_bv_eq _ _).trans (this b.bv)

private theorem sign_bit (b : Std.U8) (small : b.val < 128) : ((b &&& 64#u8) != 0#u8) = true ↔ 64 ≤ b.val := by
  have : ∀ x : BitVec 8, x.toNat < 128 → (¬(x &&& 64#8 = 0#8) ↔ 64 ≤ x.toNat) := by decide
  rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
  exact this b.bv small

theorem step_ok {signed bytes pos v s y} {i : Nat} (digit : i < 10) (at_ : s.val = 7*i) (small : v.val < 2^(7*i))
    (h : leb_loop0.body signed bytes pos v s = ok y) :
    Agrees signed ((bytes.val[pos.val]?).map (·.val)) i v.val pos.val y := by
  unfold leb_loop0.body at h
  peel h with o get
  have get : o = bytes.val[pos.val]? := by
    simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using get
  subst get
  cases here : bytes.val[pos.val]? with
  | none => rw [here] at h; cases same h; exact .inl ⟨rfl,rfl⟩
  | some byte =>
    rw [here] at h
    dsimp only at h
    have lt := (List.getElem?_eq_some_iff.mp here).1
    peel h with p1 step
    have step := next_ok rfl lt (by either step)
    peel h with payload low
    have low : payload.val = byte.val % 128 := by
      rw [← same low]
      exact low_bits byte
    have byte_ : byte.val < 256 := byte.hBounds
    have power : 2^(7*i) ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
    have narrow : (63#u32 : Std.U32).val = 63 := rfl
    rcases tested h with ⟨last,h⟩ | ⟨early,h⟩
    case' inl =>
      have nine : i = 9 := by rw [last,narrow] at at_; omega
      peel h with b test
      rcases tested h with ⟨over,h⟩ | ⟨room,h⟩
      · cases same h
        refine .inr ⟨_,rfl,step,.inl fun fits => ?_⟩
        have fits := fits nine
        rw [← low] at fits
        cases signed with
        | false =>
          have := same test
          rw [← this] at over
          have : payload.val > 1 := by simpa using over
          simp only [Bool.false_eq_true,ite_false] at fits
          omega
        | true =>
          simp only [ite_true] at fits
          obtain ⟨_,test⟩ := (tested test).resolve_right fun ⟨no,_⟩ => no rfl
          rcases tested test with ⟨some_,test⟩ | ⟨_,test⟩
          · have := same test
            rw [← this] at over
            have a : payload.val ≠ 127 := by simpa [UScalar.eq_equiv] using over
            have b : payload.val ≠ 0 := by simpa [UScalar.eq_equiv] using some_
            omega
          · rw [← same test] at over; cases over
      have fits : Fits signed i byte.val := by
        intro _
        rw [← low]
        cases signed with
        | false =>
          have := same test
          rw [← this] at room
          have : ¬payload.val > 1 := by simpa using room
          simp only [Bool.false_eq_true,ite_false]
          omega
        | true =>
          simp only [ite_true]
          replace test := (tested test).resolve_right fun ⟨no,_⟩ => no rfl
          obtain ⟨_,test⟩ := test
          rcases tested test with ⟨_,test⟩ | ⟨zero,_⟩
          · have := same test
            rw [← this] at room
            exact .inr (by simpa using room)
          · exact .inl (by simpa using zero)
    case' inr =>
      have fits : Fits signed i byte.val := by
        intro nine
        exact (early (UScalar.eq_of_val_eq (by rw [at_,nine]; rfl))).elim
    all_goals
      peel h with d wide
      have wide : d.val = byte.val % 128 := by rw [← same wide,← low]; exact core.convert.num.FromU64U8.from_val_eq _
      peel h with r shifted
      have shifted := raised (s := s) (by omega) (by either shifted)
      rw [at_,wide] at shifted
      peel h with v1 join
      have join : v1.val = (v.val + byte.val % 128 * 2^(7*i)) % 2^64 := by
        rw [← same join,UScalar.val_or,shifted]
        exact union (by omega) small _
      peel h with top high
      have high : top = 0#u8 ↔ byte.val < 128 := by
        rw [← same high]
        exact high_bit byte
      rcases tested h with ⟨stop,h⟩ | ⟨more,h⟩
      · have stop := high.mp stop
        rw [Nat.mod_eq_of_lt stop] at join
        have plain (no : ¬(signed = true ∧ 64 ≤ byte.val ∧ i < 9)) {q : Std.Usize} (e : q.val = pos.val + 1) :
            Agrees signed (some byte.val) i v.val pos.val (.done (.Ok v1,q)) :=
          ⟨_,rfl,stop,fits,e,by rw [join,ite_eq_right no,Nat.add_zero]⟩
        rcases tested h with ⟨sign,h⟩ | ⟨no,h⟩
        case inr => cases same h; exact plain (fun ⟨yes,_⟩ => no yes) step
        peel h with low6 sixth
        have sixth : (low6 != 0#u8) = true ↔ 64 ≤ byte.val := by
          rw [← same sixth]
          exact sign_bit byte stop
        rcases tested h with ⟨neg,h⟩ | ⟨no,h⟩
        case inr => cases same h; exact plain (fun ⟨_,yes,_⟩ => no (sixth.mpr yes)) step
        rcases tested h with ⟨room,h⟩ | ⟨no,h⟩
        case inr => cases same h; exact plain (fun ⟨_,_,yes⟩ => no (by show s.val < 63; omega)) step
        have room : s.val < 63 := room
        peel h with n sum
        have sum := added32 (a := s) (b := 7#u32) (by rw [at_]; show 7*i+7 < _; omega) (by either sum)
        have sum : n.val = 7*(i+1) := by rw [sum,at_]; show 7*i+7 = _; omega
        peel h with ones shifted
        have shifted := raised (s := n) (by omega) (by either shifted)
        rw [sum] at shifted
        peel h with v2 join2
        cases same h
        have step_ : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
        have bound : 2^(7*(i+1)) ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
        have most : byte.val * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
        have join : v1.val = v.val + byte.val * 2^(7*i) := by
          rw [join]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨_,rfl,stop,fits,step,?_⟩
        rw [ite_eq_left ⟨sign,sixth.mp neg,by omega⟩,← same join2,UScalar.val_or,shifted,union (by omega) (by omega),join]
        have max_ : (core.num.U64.MAX).val = 2^64 - 1 := by decide
        rw [max_]
        have : (2^64-1) * 2^(7*(i+1)) = 2^64 * (2^(7*(i+1)) - 1) + (2^64 - 2^(7*(i+1))) := by
          rw [Nat.sub_mul,Nat.mul_sub]
          have := Nat.mul_le_mul_left (2^64) (Nat.one_le_two_pow (n := 7*(i+1)))
          omega
        rw [this]
        have (a b c : Nat) : a + (2^64*b + c) = a + c + 2^64*b := by omega
        rw [this,Nat.add_mul_mod_self_left]
      · have more : ¬byte.val < 128 := fun e => more (high.mpr e)
        peel h with s1 sum
        have sum := added32 (a := s) (b := 7#u32) (by rw [at_]; show 7*i+7 < _; omega) (by either sum)
        rw [at_] at sum
        rcases tested h with ⟨over,h⟩ | ⟨less,h⟩
        · cases same h
          have over : s1.val > 63 := by simpa using over
          have sum : s1.val = 7*i + 7 := sum
          exact .inr ⟨_,rfl,step,.inr ⟨Nat.le_of_not_lt more,by omega⟩⟩
        cases same h
        have : ¬s1.val > 63 := by simpa using less
        have sum : s1.val = 7*i + 7 := sum
        refine ⟨byte.val,rfl,by omega,by omega,step,?_,by omega⟩
        rw [join]
        refine Nat.mod_eq_of_lt ?_
        have : 2^(7*(i+1)) ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
        have : byte.val % 128 * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
        omega

open Relr.Elf (need) in
/-- One round of the reference's loop. -/
def round (b : ByteArray) (start : Nat) (signed : Bool) (i : Nat) (acc : Option (Nat × Nat) × Nat) :
    Except String (ForInStep (Option (Nat × Nat) × Nat)) :=
  match b[start+i]? with
  | some x => do
    if i == 9 then
      need (x.toNat%128 == 0 || x.toNat%128 == (if signed then 127 else 1)) "overflow in CREL LEB128"
    let value := acc.2 + ((x.toNat%128) <<< (7*i))
    if x.toNat < 128 then
      if signed && x.toNat%128 ≥ 64 && i < 9 then
        let value := value + (2^64 - 2^(7*(i+1)))
        return .done (some (value % 2^64,start+i+1),value)
      return .done (some (value % 2^64,start+i+1),value)
    return .yield (none,value)
  | none => throw "truncated CREL LEB128"

theorem rounds (b : ByteArray) (start : Nat) (signed : Bool) : LinkCrel.leb b start signed = (do
    let r ← forIn (List.range' 0 10) (none,0) (round b start signed)
    match r.1 with
    | some x => return x
    | none => throw "unterminated CREL LEB128") := by
  unfold LinkCrel.leb
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  have : (10 - 0 + 1 - 1) / 1 = 10 := rfl
  rw [this]
  congr 1
  · congr 1
    funext i acc
    unfold round
    cases b[start+i]? with
    | none => rfl
    | some x =>
      dsimp only
  · funext r
    cases r.1 <;> rfl

theorem byte_there {l : List Std.U8} {k : Nat} : (bytes l)[k]? = l[k]?.map raw := by
  by_cases lt : k < l.length
  · have lt' : k < (bytes l).size := by simpa using lt
    rw [List.getElem?_eq_getElem lt,getElem?_pos (bytes l) k lt']
    show some ((bytes l).data[k]) = _
    simp [bytes]
  · have lt' : ¬k < (bytes l).size := by simpa using lt
    rw [List.getElem?_eq_none (by omega),getElem?_neg (bytes l) k lt']
    rfl

theorem raw_nat (x : Std.U8) : (raw x).toNat = x.val := by simp [raw]

/-- The digits from `i` on. -/
theorem digits_ok {signed} {s : Slice Std.U8} {start : Nat} : ∀ (n i : Nat) pos (v : Std.U64) (sh : Std.U32) w q, i + n = 10 →
    i < 10 → pos.val = start + i → sh.val = 7*i → v.val < 2^(7*i) →
    leb_loop0 signed pos s v sh = ok (.Ok w,q) →
    pos.val < q.val ∧
      ∃ acc, forIn (List.range' i n) (none,v.val) (round (bytes s.val) start signed) = .ok (some (w.val,q.val),acc) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i pos v sh w q total lt at_ shift small h
    unfold leb_loop0 at h
    rw [loop] at h
    peel h with y step
    have agrees := step_ok lt shift small step
    have there : (bytes s.val)[start+i]? = (s.val[pos.val]?).map raw := by rw [byte_there,at_]
    rw [List.range'_succ,List.forIn_cons]
    unfold Agrees at agrees
    split at agrees
    · obtain ⟨b,here,big,less,next,sum,shift'⟩ := agrees
      obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
      have more : ∀ k, k ≤ 9 → 2^(7*k) ≤ 2^63 := fun k h => Nat.pow_le_pow_right (by decide) (by omega)
      have power : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
      have part : x.val % 128 * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨further,acc,rest⟩ := ih (i+1) _ _ _ _ _ (by omega) (by omega) (by omega) shift' (by omega) h
      refine ⟨by omega,acc,?_⟩
      have : round (bytes s.val) start signed i (none,v.val) = .ok (.yield (none,v.val + x.val % 128 * 2^(7*i))) := by
        unfold round
        rw [there,found]
        have nine : (i == 9) = false := by simp; omega
        simp only [Option.map_some,nine,raw_nat,Nat.shiftLeft_eq,Nat.not_lt.mpr big,ite_false,Bool.false_eq_true]
        rfl
      rw [this]
      rw [sum] at rest
      exact rest
    · obtain ⟨b,here,low,fits,next,sum⟩ := agrees
      cases same h
      obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
      have small_ : x.val % 128 = x.val := Nat.mod_eq_of_lt low
      have done_ : ∃ acc, round (bytes s.val) start signed i (none,v.val) = .ok (.done (some (w.val,q.val),acc)) := by
        unfold round
        rw [there,found]
        have ends : start + i + 1 = q.val := by omega
        simp only [Option.map_some,raw_nat,Nat.shiftLeft_eq,low,ite_true,small_,ends]
        have tail : ∃ acc, (if (signed && decide (x.val ≥ 64) && decide (i < 9)) = true then
              (pure (ForInStep.done (some ((v.val + x.val * 2^(7*i) + (2^64 - 2^(7*(i+1)))) % 2^64,q.val),
                v.val + x.val * 2^(7*i) + (2^64 - 2^(7*(i+1))))) : Except String _)
            else pure (ForInStep.done (some ((v.val + x.val * 2^(7*i)) % 2^64,q.val),v.val + x.val * 2^(7*i)))) =
              .ok (.done (some (w.val,q.val),acc)) := by
          by_cases sign : signed = true ∧ 64 ≤ x.val ∧ i < 9
          · rw [ite_eq_left (by simp [sign.1,sign.2.1,sign.2.2]),sum,ite_eq_left sign]; exact ⟨_,rfl⟩
          · rw [ite_eq_right (by simpa [and_assoc] using sign),sum,ite_eq_right sign,Nat.add_zero]; exact ⟨_,rfl⟩
        by_cases nine : i = 9
        · have fits := fits nine
          rw [small_] at fits
          have : (x.val == 0 || x.val == (if signed = true then 127 else 1)) = true := by simpa using fits
          obtain ⟨acc,tail⟩ := tail
          refine ⟨acc,?_⟩
          rw [ite_eq_left (by simpa using nine),this]
          exact tail
        · rw [ite_eq_right (by simpa using nine)]
          exact tail
      obtain ⟨acc,done_⟩ := done_
      refine ⟨by omega,acc,?_⟩
      rw [done_]
      rfl
    · cases same h

private theorem plus_wrap (p n : Std.Usize) (le : p.val + n.val ≤ UScalar.max .Usize) :
    p + n = ok (Std.Usize.wrapping_add p n) := by
  rw [Straight.add p n le]
  rfl

private def digit (b : Std.U8) : Std.U64 :=
  core.convert.num.FromU64U8.from (b &&& 127#u8)

private def last (signed : Bool) (b : Std.U8) : Std.U64 :=
  if signed && (b &&& 64#u8 != 0#u8) then digit b ||| 0xffff_ffff_ffff_ff80#u64 else digit b

/- At the last digit, biasing bit six and subtracting the bias implements
the loop's explicit sign extension. Only the 128 possible final bytes matter. -/
set_option maxHeartbeats 800000 in
private theorem final_value (signed : Bool) (b : Std.U8) (small : b < 128#u8) :
    terminal signed b = ok (last signed b) := by
  have check : ∀ x : BitVec 8, x.toNat < 128 →
      core.convert.num.FromU64U8.from ⟨x⟩ = last false ⟨x⟩ ∧
      core.num.U64.wrapping_sub (core.convert.num.FromU64U8.from (⟨x⟩ ^^^ 64#u8)) 64#u64 = last true ⟨x⟩ := by decide
  cases signed
  · exact congrArg ok (check b.bv small).1
  · simp only [terminal, ite_true, lift, Std.bind_ok]
    exact congrArg ok (check b.bv small).2

/- The two short paths agree with entering the general loop at digit zero.
On a miss the translated copies of the loop are definitionally equal, including
the starting position. For a hit, unroll once or twice. The shift and addition
lemmas cover both settings of Rust's overflow checks. -/
set_option linter.unusedSimpArgs false in
theorem leb_general (signed : Bool) (s : Slice Std.U8) (pos : Std.Usize) :
    leb signed s pos = leb_loop0 signed pos s 0#u64 0#u32 := by
  unfold leb
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok]
  cases at_ : s.val[pos.val]? with
  | none => rfl
  | some a =>
    have most := s.property
    have le := (List.getElem?_eq_some_iff.mp at_).1
    have one := plus_wrap pos 1#usize (by scalar_tac)
    have index : (Std.Usize.wrapping_add pos 1#usize).val = pos.val + 1 := plus one
    have read : s[pos]? = some a := at_
    dsimp only
    have sh (x : Std.U64) : x <<< 0#u32 = ok ⟨x.bv <<< 0⟩ := Straight.shlBy x 0#u32 (by decide)
    have shift : (0#u32 : Std.U32) + 7#u32 = ok 7#u32 := by rfl
    have pad : core.num.U64.MAX <<< 7#u32 = ok (0xffff_ffff_ffff_ff80#u64) := by rfl
    have start : (0#u64 ||| (⟨(digit a).bv <<< 0⟩ : Std.U64)) = digit a := by
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change 0#64 ||| (digit a).bv <<< 0 = (digit a).bv
      simp
    simp only [digit] at start

    have sh0 (x : Std.U64) : Std.U64.wrapping_shl x 0#u32 = ⟨x.bv <<< 0⟩ := by rfl
    have wrap : Std.U32.wrapping_add 0#u32 7#u32 = 7#u32 := by rfl
    have pad0 : Std.U64.wrapping_shl core.num.U64.MAX 7#u32 = 0xffff_ffff_ffff_ff80#u64 := by rfl
    by_cases small : a < 128#u8
    · rw [ite_eq_left small]
      have low := (high_bit a).mpr small
      rw [leb_loop0, loop]
      simp only [leb_loop0.body, core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok, read, one, lift,
        show ¬ (0#u32 : Std.U32) = 63#u32 by decide, ite_false, low, ite_true]
      cases signed <;>
        simp only [final_value _ a small, last, digit, lift, Std.bind_ok, Bool.false_eq_true, ite_true,
          ite_false, sh, shift, pad, sh0, wrap, pad0,
          Bool.true_and, Bool.false_and, start, show (0#u32 : Std.U32) < 63#u32 by decide]
      split <;> simp only [Std.bind_ok]
    · rw [ite_eq_right small]
      simp only [one, lift, Std.bind_ok]
      let next := Std.Usize.wrapping_add pos 1#usize
      cases there : s.val[next.val]? with
      | none =>
        rfl
      | some b =>
        have get : s[next]? = some b := there
        dsimp only
        by_cases short : b < 128#u8
        · rw [ite_eq_left short]
          have big : ¬ a &&& 128#u8 = 0#u8 := fun h => small ((high_bit a).mp h)
          have lt := (List.getElem?_eq_some_iff.mp there).1
          have size : next.val = pos.val + 1 := index
          have two := plus_wrap pos 2#usize (by scalar_tac)
          have advance := plus_wrap next 1#usize (by scalar_tac)
          have samepos : Std.Usize.wrapping_add next 1#usize = Std.Usize.wrapping_add pos 2#usize := by
            rw [UScalar.eq_equiv, plus advance, plus two, size]
            rfl
          have more : leb_loop0.body signed s pos 0#u64 0#u32 =
              ok (ControlFlow.cont (next, digit a, 7#u32)) := by
            simp only [leb_loop0.body, core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok, read,
              one, lift, two,
              show ¬ (0#u32 : Std.U32) = 63#u32 by decide, ite_false, big, ite_true,
              shift, show ¬ (7#u32 : Std.U32) > 63#u32 by decide,
              sh, sh0, start, wrap]
            rfl
          rw [leb_loop0, loop]
          simp only [more, Std.bind_ok]
          rw [loop]
          have low := (high_bit b).mpr short
          simp only [leb_loop0.body, core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok, get,
            advance, lift, two, samepos,
            show ¬ (7#u32 : Std.U32) = 63#u32 by decide, ite_false, low, ite_true, final_value _ b short]
          have scaled (x : Std.U64) : x <<< 7#i32 = ok ⟨x.bv <<< 7⟩ := Straight.shl x 7#i32 (by decide)
          have scaled' (x : Std.U64) : Std.U64.wrapping_shl x (IScalar.hcast .U32 7#i32) = ⟨x.bv <<< 7⟩ := by rfl
          have high (x : Std.U64) : x <<< 7#u32 = ok ⟨x.bv <<< 7⟩ := Straight.shlBy x 7#u32 (by decide)
          have high' (x : Std.U64) : Std.U64.wrapping_shl x 7#u32 = ⟨x.bv <<< 7⟩ := by rfl
          have add : (7#u32 : Std.U32) + 7#u32 = ok 14#u32 := by rfl
          have ext : core.num.U64.MAX <<< 14#u32 = ok (0xffff_ffff_ffff_c000#u64) := by rfl
          have ext' : Std.U64.wrapping_shl core.num.U64.MAX 14#u32 = 0xffff_ffff_ffff_c000#u64 := by rfl
          -- Extending the second digit before shifting it is equivalent to
          -- extending the assembled word from bit thirteen.
          have move (x y : Std.U64) :
              x ||| (⟨(y ||| 0xffff_ffff_ffff_ff80#u64).bv <<< 7⟩ : Std.U64) =
              x ||| (⟨y.bv <<< 7⟩ : Std.U64) ||| 0xffff_ffff_ffff_c000#u64 := by
            apply (UScalar.eq_equiv_bv_eq _ _).mpr
            change x.bv ||| ((y.bv ||| 0xffff_ffff_ffff_ff80#64) <<< 7) =
              x.bv ||| (y.bv <<< 7) ||| 0xffff_ffff_ffff_c000#64
            rw [BitVec.shiftLeft_or_distrib, BitVec.or_assoc]
            rfl
          cases signed <;> by_cases neg : (b &&& 64#u8 != 0#u8) = true <;>
            simp only [last, digit, scaled, scaled', high, high', add, ext, ext', move, neg, Std.bind_ok,
              Bool.true_and, Bool.false_and,
              Bool.false_eq_true, ite_true, ite_false, show (7#u32 : Std.U32) < 63#u32 by decide,
              show Std.U32.wrapping_add 7#u32 7#u32 = 14#u32 by rfl]
        · rw [ite_eq_right short]; rfl

theorem leb_ok {signed} {s : Slice Std.U8} {pos w q} (h : leb signed s pos = ok (.Ok w,q)) :
    LinkCrel.leb (bytes s.val) pos.val signed = .ok (w.val,q.val) := by
  rw [leb_general] at h
  obtain ⟨_,acc,run⟩ := digits_ok (start := pos.val) 10 0 pos 0#u64 0#u32 w q rfl (by decide) rfl rfl (by decide) h
  rw [rounds]
  exact (congrArg (· >>= _) run)

theorem leb_grows {signed} {s : Slice Std.U8} {pos w q} (h : leb signed s pos = ok (.Ok w,q)) : pos.val < q.val := by
  rw [leb_general] at h
  exact (digits_ok (start := pos.val) 10 0 pos 0#u64 0#u32 w q rfl (by decide) rfl rfl (by decide) h).1

/-- The reference refuses. -/
def Fails {α : Type} (x : Except String α) : Prop := ∃ m, x = .error m

theorem fails_bind {α β : Type} {x : Except String α} {f : α → Except String β} (h : Fails x) : Fails (x >>= f) := by
  obtain ⟨m,rfl⟩ := h; exact ⟨m,rfl⟩

theorem Fails.never {α : Type} {x : Except String α} {y : α} (h : Fails x) (run : x = .ok y) : False := by
  obtain ⟨m,h⟩ := h; rw [run] at h; cases h

/-- If Bald refuses the digits from `i` on, the reference does too. -/
theorem digits_fail {signed} {s : Slice Std.U8} {start : Nat} : ∀ (n i : Nat) pos (v : Std.U64) (sh : Std.U32) e q, i + n = 10 →
    i < 10 → pos.val = start + i → pos.val ≤ s.val.length → sh.val = 7*i → v.val < 2^(7*i) →
    leb_loop0 signed pos s v sh = ok (.Err e,q) →
    q.val ≤ s.val.length ∧ Fails (do
      let r ← forIn (List.range' i n) (none,v.val) (round (bytes s.val) start signed)
      match r.1 with
      | some x => return x
      | none => throw "unterminated CREL LEB128") := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i pos v sh e q total lt at_ inside shift small h
    unfold leb_loop0 at h
    rw [loop] at h
    peel h with y step
    have agrees := step_ok lt shift small step
    have there : (bytes s.val)[start+i]? = (s.val[pos.val]?).map raw := by rw [byte_there,at_]
    rw [List.range'_succ,List.forIn_cons]
    unfold Agrees at agrees
    split at agrees
    · obtain ⟨b,here,big,less,next,sum,shift'⟩ := agrees
      obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
      have within := (List.getElem?_eq_some_iff.mp found).1
      have more : ∀ k, k ≤ 9 → 2^(7*k) ≤ 2^63 := fun k h => Nat.pow_le_pow_right (by decide) (by omega)
      have power : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
      have part : x.val % 128 * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨further,rest⟩ := ih (i+1) _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) shift' (by omega) h
      refine ⟨further,?_⟩
      have : round (bytes s.val) start signed i (none,v.val) = .ok (.yield (none,v.val + x.val % 128 * 2^(7*i))) := by
        unfold round
        rw [there,found]
        have nine : (i == 9) = false := by simp; omega
        simp only [Option.map_some,nine,raw_nat,Nat.shiftLeft_eq,Nat.not_lt.mpr big,ite_false,Bool.false_eq_true]
        rfl
      rw [this]
      rw [sum] at rest
      exact rest
    · cases same h
    · cases same h
      obtain ⟨gone,stay⟩ | ⟨b,here,next,bad⟩ := agrees
      · refine ⟨by omega,fails_bind (fails_bind ?_)⟩
        unfold round
        rw [there,show s.val[pos.val]? = none by simpa using gone]
        exact ⟨_,rfl⟩
      obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
      have within := (List.getElem?_eq_some_iff.mp found).1
      refine ⟨by omega,?_⟩
      have nine : i = 9 := bad.elim (fun no => by_contra fun other => no fun yes => (other yes).elim) (·.2)
      have last : n = 0 := by omega
      subst last nine
      unfold round
      rw [there,found]
      simp only [Option.map_some,raw_nat,beq_self_eq_true,ite_true]
      by_cases fits : x.val % 128 = 0 ∨ x.val % 128 = if signed = true then 127 else 1
      · have big := (bad.resolve_left fun no => no fun _ => fits).1
        have : (x.val % 128 == 0 || x.val % 128 == (if signed = true then 127 else 1)) = true := by simpa using fits
        simp only [this,Nat.not_lt.mpr big,ite_false]
        exact ⟨_,rfl⟩
      · have : (x.val % 128 == 0 || x.val % 128 == (if signed = true then 127 else 1)) = false := by
          rw [Bool.eq_false_iff]; simpa using fits
        rw [this]
        exact ⟨_,rfl⟩

theorem leb_fails {signed} {s : Slice Std.U8} {pos e q} (inside : pos.val ≤ s.val.length) (h : leb signed s pos = ok (.Err e,q)) :
    q.val ≤ s.val.length ∧ Fails (LinkCrel.leb (bytes s.val) pos.val signed) := by
  rw [leb_general] at h
  rw [rounds]
  exact digits_fail (start := pos.val) 10 0 pos 0#u64 0#u32 e q rfl (by decide) rfl inside rfl (by decide) h

/-- What was read lies in the table. -/
theorem leb_inside {signed} {s : Slice Std.U8} {pos w q} (h : leb signed s pos = ok (.Ok w,q)) : q.val ≤ s.val.length := by
  have : ∀ (n i : Nat) pos (v : Std.U64) (sh : Std.U32), i + n = 10 → i < 10 → sh.val = 7*i → v.val < 2^(7*i) →
      leb_loop0 signed pos s v sh = ok (.Ok w,q) → q.val ≤ s.val.length := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i pos v sh total lt shift small h
      unfold leb_loop0 at h
      rw [loop] at h
      peel h with y step
      have agrees := step_ok lt shift small step
      unfold Agrees at agrees
      split at agrees
      · obtain ⟨b,here,big,less,next,sum,shift'⟩ := agrees
        have power : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
        have part : b % 128 * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
        exact ih (i+1) _ _ _ (by omega) (by omega) shift' (by omega) h
      · obtain ⟨b,here,_,_,next,_⟩ := agrees
        cases same h
        obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
        have := (List.getElem?_eq_some_iff.mp found).1
        omega
      · cases same h
  rw [leb_general] at h
  exact this 10 0 _ _ _ rfl (by decide) rfl (by decide) h

#print axioms leb_ok
#print axioms leb_fails

end bald_input_parse.bald_elf_crel
