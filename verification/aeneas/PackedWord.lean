import Straight
import AndroidRelocs

/-! Eight bytes of packed relocations are scanned at once. The result is what a reader of one byte at a time finds. -/
open Aeneas Aeneas.Std Result bald_android_relocs
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace PackedWord

/-- The integers that have ended, the bytes of the one that has not, and whether every tenth byte was a sign extension. -/
structure State where
  count : Nat
  width : Nat
  valid : Bool
  deriving DecidableEq

/-- Read one byte: `more` is its continuation bit, and `sign` tells that it is 0 or 127. -/
def next (s : State) (more sign : Bool) : State :=
  { count := if more then s.count else s.count + 1
    width := if more then s.width + 1 else 0
    valid := s.valid && (s.width + 1 != 10 || sign) }

def scan (s : State) : List (Bool × Bool) → State
  | [] => s
  | b :: bs => scan (next s b.1 b.2) bs

def outcome (s : State) : Option (Nat × Nat) := if s.valid then some (s.count,s.width) else none

/-- What a scalar reader finds in the bytes after `pending` bytes of an integer. -/
def scalar (bytes : List Std.U8) (pending : Nat) : Option (Nat × Nat) :=
  outcome (scan ⟨0,pending,true⟩ (bytes.map fun b => (decide (128 ≤ b.val),decide (b.val = 0 ∨ b.val = 127))))

private theorem eight (a b c d e f g h : BitVec 8) :
    BitVec.fromLEBytes [a,b,c,d,e,f,g,h] = h ++ g ++ f ++ e ++ d ++ c ++ b ++ a := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.fromLEBytes_getElem]
  change j < 64 at hj
  rw [← BitVec.getLsbD_eq_getElem (x := (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a))]
  simp only [BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_eq_testBit_toNat,Nat.testBit_zero]

/-- The word that has the top bit of byte `i` set where `ended i`. -/
def mask (a b c d e f g h : Bool) : BitVec 64 :=
  let one (x : Bool) : BitVec 8 := if x then 128#8 else 0#8
  one h ++ one g ++ one f ++ one e ++ one d ++ one c ++ one b ++ one a

private theorem ends (a b c d e f g h : BitVec 8) :
    ~~~(h ++ g ++ f ++ e ++ d ++ c ++ b ++ a) &&& 9259542123273814144#64 =
      mask (!a.getLsbD 7) (!b.getLsbD 7) (!c.getLsbD 7) (!d.getLsbD 7) (!e.getLsbD 7) (!f.getLsbD 7) (!g.getLsbD 7) (!h.getLsbD 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [mask,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_append]
  interval_cases k <;> simp <;> split <;> simp_all

/-- The number of set top bits, by adding all bytes into the last one. -/
def ones (w : BitVec 64) : Nat := ((w >>> 7 * 72340172838076673#64) >>> 56).toNat

/-- What the shifts and counts of the scanner compute from that word. -/
def table (w : BitVec 64) (pending : Nat) (sign : Bool) : Option (Nat × Nat) :=
  if w = 0#64 then if pending + 8 < 10 then some (0,pending + 8) else none
  else
    let length := pending + (w.ctz.toNat / 8 + 1)
    if pending ≠ 0 ∧ (10 < length ∨ length = 10 ∧ sign = false) then none
    else some (ones w,BitVec.leadingZeros w / 8)

private theorem all_words : ∀ (a b c d e f g h sign : Bool) (pending : Fin 10),
    table (mask (!a) (!b) (!c) (!d) (!e) (!f) (!g) (!h)) pending.val sign =
      outcome (scan ⟨0,pending.val,true⟩ ([a,b,c,d,e,f,g,h].zipIdx.map fun p => (p.1,p.2 + pending.val != 9 || (sign && !p.1)))) := by
  decide +kernel

private theorem scan_same (sign : Bool) (pending : Nat) : ∀ (bs : List (Bool × Bool)) (i : Nat) (s : State),
    s.width ≤ i ∨ s.width = pending + i → (∀ (j : Nat) (b : Bool × Bool), bs[j]? = some b → i + j + pending = 9 → b.2 = (sign && !b.1)) → i + bs.length ≤ 8 →
    scan s bs = scan s ((bs.zipIdx i).map fun p => (p.1.1,p.2 + pending != 9 || (sign && !p.1.1)))
  | [],_,_,_,_,_ => rfl
  | b :: bs,i,s,w,here,short => by
    have len : i + (bs.length + 1) ≤ 8 := short
    simp only [List.zipIdx_cons,List.map_cons,scan]
    have same : next s b.1 b.2 = next s b.1 (i + pending != 9 || (sign && !b.1)) := by
      have first := here 0 b (by simp)
      simp only [next,State.mk.injEq,true_and]
      by_cases tenth : s.width + 1 = 10
      · have nine : i + pending = 9 := by omega
        rw [first (by omega)]
        simp [nine]
      · have : (s.width + 1 != 10) = true := by simpa using tenth
        rw [this,Bool.true_or,Bool.true_or]
    rw [same]
    refine scan_same sign pending bs (i + 1) _ ?_ (fun j c h e => here (j + 1) c (by simpa using h) (by omega)) (by omega)
    simp only [next]
    split <;> omega

private theorem byte (b : Std.U8) : decide (128 ≤ b.val) = b.bv.getLsbD 7 ∧
    decide (b.val = 0 ∨ b.val = 127) = (decide (b.val = 0 ∨ b.val = 127) && !decide (128 ≤ b.val)) := by
  have all : ∀ b : BitVec 8, decide (128 ≤ b.toNat) = b.getLsbD 7 := by decide +kernel
  refine ⟨all b.bv,?_⟩
  by_cases h : b.val = 0 ∨ b.val = 127
  · simp only [h,decide_true,Bool.true_and,show ¬ 128 ≤ b.val by omega,decide_false,Bool.not_false]
  · simp only [h,decide_false,Bool.false_and]

private theorem top_byte (x : BitVec 64) : (BitVec.ushiftRight x 56).toNat < 2 ^ 8 := by
  change (x >>> 56).toNat < _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul x.isLt

private theorem leading (x : BitVec 64) : BitVec.leadingZeros x ≤ 64 := by
  unfold BitVec.leadingZeros
  split <;> omega

/-- The scan of a whole word agrees with the scalar reader on every word and every number of pending bytes below ten. -/
theorem scan_exact (word : Array Std.U8 8#usize) (pending : Std.Usize) (few : pending.val < 10) :
    ∃ r, scan_word word pending = ok r ∧ r.map (fun (n,left) => (n.val,left.val)) = scalar word.val pending.val := by
  have len : word.val.length = 8 := by simp
  obtain ⟨a,b,c,d,e,f,g,h,is⟩ : ∃ a b c d e f g h, word.val = [a,b,c,d,e,f,g,h] := by
    match word.val,len with
    | [a,b,c,d,e,f,g,h],_ => exact ⟨a,b,c,d,e,f,g,h,rfl⟩
  have load : (core.num.U64.from_le_bytes word).bv = h.bv ++ g.bv ++ f.bv ++ e.bv ++ d.bv ++ c.bv ++ b.bv ++ a.bv := by
    change (BitVec.fromLEBytes (word.val.map Std.U8.bv)).cast (by simp) = _
    have aux (xs : List Std.U8) (n : 8 * (xs.map Std.U8.bv).length = 64) (same : xs = [a,b,c,d,e,f,g,h]) :
        (BitVec.fromLEBytes (xs.map Std.U8.bv)).cast n = h.bv ++ g.bv ++ f.bv ++ e.bv ++ d.bv ++ c.bv ++ b.bv ++ a.bv := by
      subst same
      exact eight ..
    exact aux _ (by simp) is
  -- The byte that would be an integer's tenth.
  let sign : Bool := match word.val[9 - pending.val]? with | some b => decide (b.val = 0 ∨ b.val = 127) | none => true
  have spec : scalar word.val pending.val = table (~~~(core.num.U64.from_le_bytes word).bv &&& 9259542123273814144#64) pending.val sign := by
    rw [load,ends]
    refine Eq.trans ?_ (all_words _ _ _ _ _ _ _ _ sign ⟨pending.val,few⟩).symm
    rw [scalar,scan_same sign pending.val _ 0 _ (.inr rfl) ?_ (by simp [is])]
    · simp only [is,List.map_cons,List.map_nil,List.zipIdx_cons,List.zipIdx_nil,(byte _).1]
    · intro j b' there nine
      rw [List.getElem?_map] at there
      cases at_ : word.val[j]? with
      | none => rw [at_] at there; simp at there
      | some x =>
        rw [at_] at there
        obtain rfl : (decide (128 ≤ x.val),decide (x.val = 0 ∨ x.val = 127)) = b' := by simpa using there
        have : sign = decide (x.val = 0 ∨ x.val = 127) := by
          simp only [sign,show 9 - pending.val = j by omega,at_]
        rw [this]
        exact (byte x).2
  rw [spec]
  clear spec load
  have eight_ : (8#usize : Std.Usize).val = 8 := by simp
  have ten : (10#usize : Std.Usize).val = 10 := by simp
  have big : 128 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨p8,add8,wadd8,is8⟩ := Straight.plusSize pending 8#usize (by omega)
  unfold scan_word
  simp only [lift,bind_ok]
  generalize same : (~~~core.num.U64.from_le_bytes word &&& 9259542123273814144#u64 : Std.U64) = w
  have w_ : ~~~(core.num.U64.from_le_bytes word).bv &&& 9259542123273814144#64 = w.bv := by rw [← same]; rfl
  rw [w_]
  unfold table
  by_cases none_ : w = 0#u64
  · have zero : w.bv = 0#64 := by rw [none_]; rfl
    rw [ite_eq_left none_,ite_eq_left zero]
    simp only [add8,wadd8,bind_ok]
    simp only [core.bool.Bool.then_some]
    have fits : p8 < 10#usize ↔ pending.val + 8 < 10 := by
      change p8.val < (10#usize : Std.Usize).val ↔ _
      omega
    refine ⟨_,rfl,?_⟩
    by_cases small : pending.val + 8 < 10
    · simp [fits,small,is8]
    · simp [fits,small]
  have zero : ¬ w.bv = 0#64 := fun h => none_ (UScalar.eq_equiv_bv_eq _ _ |>.mpr h)
  rw [ite_eq_right none_,ite_eq_right zero]
  -- The three numbers that the scanner derives from the word.
  have shift : w >>> 7#i32 = ok ⟨BitVec.ushiftRight w.bv 7⟩ := Straight.shr w 7#i32 (by decide)
  have shift' : Std.U64.wrapping_shr w (IScalar.hcast .U32 7#i32) = ⟨BitVec.ushiftRight w.bv 7⟩ := Straight.shrU64 w 7#i32 (by decide)
  generalize product : core.num.U64.wrapping_mul ⟨BitVec.ushiftRight w.bv 7⟩ 72340172838076673#u64 = m
  have m_ : m.bv = BitVec.mul (BitVec.ushiftRight w.bv 7) 72340172838076673#64 := by rw [← product]; rfl
  have top : m >>> 56#i32 = ok ⟨BitVec.ushiftRight m.bv 56⟩ := Straight.shr m 56#i32 (by decide)
  have top' : Std.U64.wrapping_shr m (IScalar.hcast .U32 56#i32) = ⟨BitVec.ushiftRight m.bv 56⟩ := Straight.shrU64 m 56#i32 (by decide)
  have wide : ∀ n, n < 2 ^ 8 → n < 2 ^ UScalarTy.Usize.numBits := fun n small =>
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by
      change 8 ≤ System.Platform.numBits
      rcases System.Platform.numBits_eq with e | e <;> omega))
  have count : (UScalar.cast .Usize (⟨BitVec.ushiftRight m.bv 56⟩ : Std.U64) : Std.Usize).val =
      (BitVec.ushiftRight (BitVec.mul (BitVec.ushiftRight w.bv 7) 72340172838076673#64) 56).toNat := by
    rw [← m_,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (wide _ (top_byte m.bv))
  have narrow : ∀ x : Std.U32, x.val < 2 ^ 8 → (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    intro x small
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (wide _ small)
  have eighth : ∀ x : Std.U32, ∃ z, x / 8#u32 = ok z ∧ z.val = x.val / 8 := fun x => UScalar.div_spec x (by decide)
  have low : (core.num.U64.trailing_zeros w).val = (w.bv : BitVec 64).ctz.toNat ∧ (w.bv : BitVec 64).ctz.toNat ≤ 64 := by
    have : (w.bv : BitVec 64).ctz.toNat ≤ 64 := BitVec.clz_le
    refine ⟨?_,this⟩
    change ((w.bv : BitVec 64).ctz.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have high : (core.num.U64.leading_zeros w).val = BitVec.leadingZeros (w.bv : BitVec 64) ∧ BitVec.leadingZeros (w.bv : BitVec 64) ≤ 64 := by
    have : BitVec.leadingZeros (w.bv : BitVec 64) ≤ 64 := leading w.bv
    refine ⟨?_,this⟩
    change (BitVec.ofNat 32 (BitVec.leadingZeros (w.bv : BitVec 64))).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨q,ctz8,isq⟩ := eighth (core.num.U64.trailing_zeros w)
  obtain ⟨z,clz8,isz⟩ := eighth (core.num.U64.leading_zeros w)
  obtain ⟨q1,add1,wadd1,isq1⟩ := Straight.plus32 q 1#u32 (by
    have : 100 ≤ Std.U32.max := by scalar_tac
    change q.val + 1 ≤ _
    omega)
  have isq1 : q1.val = q.val + 1 := isq1
  obtain ⟨len_,addl,waddl,isl⟩ := Straight.plusSize pending (UScalar.cast .Usize q1) (by rw [narrow q1 (by omega)]; omega)
  rw [narrow q1 (by omega)] at isl
  have finish : ∃ r : Std.Usize × Std.Usize, (do
        let i8 ← (w >>> 7#i32 : Result Std.U64)
        let i10 ← core.num.U64.wrapping_mul i8 72340172838076673#u64 >>> 56#i32
        let i12 ← core.num.U64.leading_zeros w / 8#u32
        ok (some ((UScalar.cast .Usize i10 : Std.Usize),(UScalar.cast .Usize i12 : Std.Usize)))) = ok (some r) ∧
      (UScalar.cast .Usize (Std.U64.wrapping_shr (core.num.U64.wrapping_mul (Std.U64.wrapping_shr w (IScalar.hcast .U32 7#i32)) 72340172838076673#u64)
        (IScalar.hcast .U32 56#i32)),(UScalar.cast .Usize z : Std.Usize)) = r ∧
      (r.1.val,r.2.val) = (ones w.bv,BitVec.leadingZeros (w.bv : BitVec 64) / 8) := by
    refine ⟨(UScalar.cast .Usize (⟨BitVec.ushiftRight m.bv 56⟩ : Std.U64),UScalar.cast .Usize z),?_,?_,?_⟩
    · simp only [shift,bind_ok,product,top,clz8]
    · rw [shift',product,top']
    · refine Prod.ext count ?_
      change (UScalar.cast .Usize z : Std.Usize).val = _
      rw [narrow z (by omega),isz,high.1]
  obtain ⟨r,run,run',vals⟩ := finish
  have over : len_ > 10#usize ↔ 10 < pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1) := by
    change (10#usize : Std.Usize).val < len_.val ↔ _
    omega
  have exact_ : len_ = 10#usize ↔ pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1) = 10 := by
    rw [UScalar.eq_equiv]; omega
  have none_pending : pending ≠ 0#usize ↔ pending.val ≠ 0 := by
    rw [ne_eq,UScalar.eq_equiv]; simp
  have done_ : ∃ r', (some r : Option (Std.Usize × Std.Usize)) = r' ∧ r'.map (fun (n,left) => (n.val,left.val)) =
      some (ones w.bv,BitVec.leadingZeros (w.bv : BitVec 64) / 8) := ⟨_,rfl,congrArg some vals⟩
  obtain ⟨_,rfl,answer⟩ := done_
  simp only [bne_iff_ne,none_pending]
  by_cases p0 : pending.val ≠ 0
  swap
  · refine ⟨some r,?_,by rw [answer,ite_eq_right (fun h => p0 h.1)]⟩
    rw [ite_eq_right p0]
    first | exact run | simp only [clz8,bind_ok,run']
  simp only [ne_eq,p0,ctz8,add1,wadd1,bind_ok,addl,waddl,over,exact_,not_false_eq_true,ite_true,true_and]
  by_cases long : 10 < pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1)
  · exact ⟨none,by rw [ite_eq_left long],by rw [ite_eq_left (by simp [p0,long])]; rfl⟩
  rw [ite_eq_right long]
  by_cases tenth : pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1) = 10
  swap
  · refine ⟨some r,?_,by rw [answer,ite_eq_right (by simp [long,tenth])]⟩
    rw [ite_eq_right tenth]
    first | exact run | simp only [clz8,bind_ok,run']
  rw [ite_eq_left tenth]
  have nine : (9#usize : Std.Usize).val = 9 := by simp
  obtain ⟨i6,sub,wsub,is6⟩ := Straight.minusSize 9#usize pending (by omega)
  rw [nine] at is6
  have below : (w.bv : BitVec 64).ctz.toNat < 64 := by
    have := BitVec.ctz_lt_iff_ne_zero.mpr zero
    simpa [BitVec.lt_def] using this
  have inside : i6.val < word.val.length := by rw [len]; omega
  have get : Array.index_usize word i6 = ok word.val[i6.val] := by simp [Array.index_usize,List.getElem?_eq_getElem inside]
  have sign_ : sign = decide (word.val[i6.val].val = 0 ∨ word.val[i6.val].val = 127) := by
    simp only [sign,← is6,List.getElem?_eq_getElem inside]
  simp only [sub,wsub,get,bind_ok]
  clear_value sign
  have pick (b : Bool) (is : sign = b) : ∃ r', (if b = true then ok (some r) else ok none : Result (Option (Std.Usize × Std.Usize))) = ok r' ∧
      r'.map (fun x => (x.1.val,x.2.val)) =
        if ¬ pending.val = 0 ∧ (10 < pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1) ∨
          pending.val + ((w.bv : BitVec 64).ctz.toNat / 8 + 1) = 10 ∧ sign = false) then none
        else some (ones w.bv,BitVec.leadingZeros (w.bv : BitVec 64) / 8) := by
    subst is
    cases sign with
    | true => exact ⟨some r,rfl,answer.trans (ite_eq_right (by simp [long])).symm⟩
    | false => exact ⟨none,rfl,(ite_eq_left (by simp [p0,tenth])).symm⟩
  generalize word.val[i6.val] = x at sign_ ⊢
  split
  · obtain ⟨r',yes,is⟩ := pick true (by rw [sign_]; rfl)
    refine ⟨r',?_,is⟩
    rw [← yes]
    simp only [bind_ok,bind_tc_ok,ite_true]
    first | exact run | simp only [clz8,bind_ok,run']
  · obtain ⟨r',yes,is⟩ := pick true (by rw [sign_]; rfl)
    refine ⟨r',?_,is⟩
    rw [← yes]
    simp only [bind_ok,bind_tc_ok,ite_true]
    first | exact run | simp only [clz8,bind_ok,run']
  · rename_i u v
    obtain ⟨r',no,is⟩ := pick false (by
      rw [sign_]
      refine decide_eq_false ?_
      rintro (h | h)
      · exact u (UScalar.eq_of_val_eq h)
      · exact v (UScalar.eq_of_val_eq h))
    refine ⟨r',?_,is⟩
    rw [← no]
    simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

#print axioms scan_exact

end PackedWord
