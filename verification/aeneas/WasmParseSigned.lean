import WasmParseReader

/-! The signed numbers of Bald's reader. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

def SameI (v : Std.I32) (n : Int) : Prop := v.val = n
def SameI64 (v : Std.I64) (n : Int) : Prop := v.val = n

theorem signed_option (bits : Nat) (r : Reader) : (CoreLink.getSigned bits (input r) r.pos.val).toOption =
    (bald_binary_read.leadingSigned bits (r.bytes.val.drop r.pos.val)).map fun (v,n) => (v,r.pos.val + n) :=
  bald_binary_read.reference_leadingSigned bits _ _

/-- The two shifts that take the sign from bit `n-1`. -/
theorem sign_low (x : BitVec 32) (n k : Nat) (whole : n + k = 32) (pos : 0 < n) (small : x.toNat < 2^n) :
    ((x <<< k).sshiftRight k).toInt = if x.toNat < 2^(n-1) then (x.toNat : Int) else x.toNat - 2^n := by
  have split : (2:Nat)^32 = 2^n * 2^k := by rw [← Nat.pow_add,whole]
  have half : (2:Nat)^n = 2 * 2^(n-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have kpos : 0 < 2^k := Nat.two_pow_pos k
  have shifted : (x <<< k).toNat = x.toNat * 2^k := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt]
    rw [split]; exact Nat.mul_lt_mul_of_pos_right small kpos
  rw [BitVec.toInt_sshiftRight,BitVec.toInt_eq_toNat_cond,shifted,Int.shiftRight_eq_div_pow]
  have cond : 2 * (x.toNat * 2^k) < 2^32 ↔ x.toNat < 2^(n-1) := by
    rw [split,half,show 2 * (x.toNat * 2^k) = (2 * x.toNat) * 2^k by ring,Nat.mul_lt_mul_right kpos]; omega
  by_cases c : x.toNat < 2^(n-1)
  · rw [ite_eq_left (cond.mpr c),ite_eq_left c]
    push_cast
    exact Int.mul_ediv_cancel _ (by positivity)
  · rw [ite_eq_right (fun h => c (cond.mp h)),ite_eq_right c]
    have : ((x.toNat * 2^k : Nat) : Int) - ((2^32 : Nat) : Int) = ((x.toNat : Int) - 2^n) * 2^k := by
      rw [split]; push_cast; ring
    rw [this]
    exact Int.mul_ediv_cancel _ (by positivity)

theorem try_i32 (v : Std.I64) : ∃ x, core.convert.num.TryFromI32I64.try_from v = ok x ∧
    match x with
    | .Ok w => w.val = v.val
    | .Err _ => ¬ bald_binary_read.fitsSigned 32 v.val := by
  unfold core.convert.num.TryFromI32I64.try_from
  by_cases h : bald_binary_read.fitsSigned 32 v.val
  · have h' := h
    unfold bald_binary_read.fitsSigned at h'
    split
    · exact ⟨_,rfl,by simp⟩
    · rename_i c; exact absurd (by scalar_tac) c
  · split
    · rename_i c
      refine absurd ?_ h
      unfold bald_binary_read.fitsSigned; scalar_tac
    · exact ⟨_,rfl,h⟩

private theorem miss_i32_general {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.i32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.i32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

private theorem miss_i64 {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.i64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.i64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

theorem i64_reads (r : Reader) : Reads r (Codec.signed 64).get SameI64 (bald_wasm_binary.binary.Reader.i64 r) := by
  obtain ⟨x,q,run,is⟩ := signed_reference r.bytes r.pos
  unfold bald_wasm_binary.binary.Reader.i64
  rw [run]
  cases x with
  | Ok v =>
    refine of_option (x := .Ok v) (q := q) ?_ ⟨v.val,is,rfl⟩
    simp [core.result.Result.map_err]
  | Err e =>
    refine of_option (x := .Err ()) (q := q) ?_ is
    simp only [miss_i64,bind_ok,bind_tc_ok,uncurry]

theorem i32_general_reads (r : Reader) : Reads r (Codec.signed 32).get SameI (bald_wasm_binary.binary.Reader.i32_general r) := by
  obtain ⟨stop,s,is,cut,short⟩ := five_bytes r
  obtain ⟨x,q,run,found⟩ := signed_reference s r.pos
  have narrow : (CoreLink.getSigned 32 (input r) r.pos.val).toOption =
      ((CoreLink.getSigned 64 (bytes s.val) r.pos.val).toOption).filter (fun x => decide (bald_binary_read.fitsSigned 32 x.1)) := by
    rw [signed_option,bald_binary_read.reference_leadingSigned,bald_binary_read.leadingSigned_narrow,short]
    cases bald_binary_read.leadingSigned 64 ((r.bytes.val.drop r.pos.val).take 5) with
    | none => rfl
    | some y => by_cases f : bald_binary_read.fitsSigned 32 y.1 <;> simp only [Option.filter,Option.map_some,f,decide_true,decide_false,ite_true] <;> rfl
  unfold bald_wasm_binary.binary.Reader.i32_general
  rw [found] at narrow
  simp only [lift,bind_ok,← is,cut,run]
  cases x with
  | Err e =>
    refine of_option (x := .Err ()) (q := q) ?_ narrow
    simp only [miss_i32_general,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok v =>
    obtain ⟨y,cast,value⟩ := try_i32 v
    cases y with
    | Ok w =>
      have fits : bald_binary_read.fitsSigned 32 v.val := by
        have lo := w.hmin
        have hi := w.hmax
        unfold bald_binary_read.fitsSigned; scalar_tac
      refine of_option (x := .Ok w) (q := q) ?_ ⟨v.val,narrow.trans (by simp only [Option.filter,fits,decide_true,ite_true]),value⟩
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,cast,core.result.Result.Insts.AnyhowContext.context]
    | Err e =>
      refine of_option (x := .Err ()) (q := q) ?_ (narrow.trans (by simp only [Option.filter,value,decide_false,Bool.false_eq_true,ite_false]))
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,cast,core.result.Result.Insts.AnyhowContext.context]

/-! ## Numbers of one, two and three bytes -/

theorem shift_left (x : Std.I32) (s : Std.I32) (k : Nat) (is : s.val = k) (small : k < 32) :
    x <<< s = ok ⟨x.bv <<< k⟩ ∧ Std.I32.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< k⟩ := by
  have amount : s.toNat = k := by change s.val.toNat = _; omega
  have h : 0 ≤ s.val ∧ s.toNat < 32 := ⟨by omega,by omega⟩
  exact ⟨(Straight.sal x s (t := .I32) h).trans (by rw [amount]),(Straight.shlI32 x s h).trans (by rw [amount])⟩

theorem shift_right (x : Std.I32) (s : Std.I32) (k : Nat) (is : s.val = k) (small : k < 32) :
    x >>> s = ok ⟨x.bv.sshiftRight k⟩ ∧ Std.I32.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv.sshiftRight k⟩ := by
  have amount : s.toNat = k := by change s.val.toNat = _; omega
  have h : 0 ≤ s.val ∧ s.toNat < 32 := ⟨by omega,by omega⟩
  exact ⟨(Straight.sar x s (t := .I32) h).trans (by rw [amount]),(Straight.shrI32 x s h).trans (by rw [amount])⟩

theorem widened (b : Std.U8) : (I32.Insts.CoreConvertFromU8.from b) = ok ⟨BitVec.ofNat 32 b.val⟩ := by
  unfold I32.Insts.CoreConvertFromU8.from
  congr 2
  exact BitVec.eq_of_toNat_eq (by simp)

/-- One value of the reader for a number of `n` bits that starts at bit 0. -/
theorem taken (x n k : Nat) (whole : n + k = 32) (pos : 0 < n) (small : x < 2^n) :
    (⟨(BitVec.ofNat 32 x <<< k).sshiftRight k⟩ : Std.I32).val = if x < 2^(n-1) then (x : Int) else x - 2^n := by
  have le : 2^n ≤ 2^32 := Nat.pow_le_pow_right (by decide) (by omega)
  have is : (BitVec.ofNat 32 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  have := sign_low (BitVec.ofNat 32 x) n k whole pos (by omega)
  rw [is] at this
  exact this

open bald_binary_read (leadingSigned) in
theorem one_byte {b : Std.U8} {l : List Std.U8} (h : b.val < 128) :
    leadingSigned 32 (b :: l) = some (if b.val < 64 then (b.val : Int) else b.val - 128,1) := by
  simp only [leadingSigned,h,ite_true]
  exact ite_eq_left (by split <;> omega)

open bald_binary_read (leadingSigned) in
theorem two_bytes {a b : Std.U8} {l : List Std.U8} (ha : 128 ≤ a.val) (h : b.val < 128) :
    leadingSigned 32 (a :: b :: l) = some ((a.val % 128 : Nat) + 128 * (if b.val < 64 then (b.val : Int) else b.val - 128),2) := by
  have : ¬ a.val < 128 := by omega
  have fit : (-2^(32-7-1) : Int) ≤ (if b.val < 64 then (b.val : Int) else b.val - 128) ∧ (if b.val < 64 then (b.val : Int) else b.val - 128) < 2^(32-7-1) := by
    split <;> omega
  simp only [leadingSigned,this,h,ite_true,ite_false,fit,and_self]
  rfl

open bald_binary_read (leadingSigned) in
theorem three_bytes {a b c : Std.U8} {l : List Std.U8} (ha : 128 ≤ a.val) (hb : 128 ≤ b.val) (h : c.val < 128) :
    leadingSigned 32 (a :: b :: c :: l) =
      some ((a.val % 128 : Nat) + 128 * ((b.val % 128 : Nat) + 128 * (if c.val < 64 then (c.val : Int) else c.val - 128)),3) := by
  have na : ¬ a.val < 128 := by omega
  have nb : ¬ b.val < 128 := by omega
  have fit : (-2^(32-7-7-1) : Int) ≤ (if c.val < 64 then (c.val : Int) else c.val - 128) ∧ (if c.val < 64 then (c.val : Int) else c.val - 128) < 2^(32-7-7-1) := by
    split <;> omega
  simp only [leadingSigned,na,nb,h,ite_true,ite_false,fit,and_self]
  rfl

theorem i32_reads (r : Reader) : Reads r (Codec.signed 32).get SameI (bald_wasm_binary.binary.Reader.i32 r) := by
  have cap := r.bytes.property
  have goal {v : Std.I32} {q : Std.Usize} {n : Int} {k : Nat} {run} (returns : run = ok (.Ok v,{ r with pos := q }))
      (found : bald_binary_read.leadingSigned 32 (r.bytes.val.drop r.pos.val) = some (n,k)) (at_ : q.val = r.pos.val + k) (same : v.val = n) :
      Reads r (Codec.signed 32).get SameI run := by
    refine of_option (x := .Ok v) (q := q) returns ⟨n,?_,same⟩
    change (CoreLink.getSigned 32 (input r) r.pos.val).toOption = _
    rw [signed_option,found,at_]; rfl
  have l18 := fun x => shift_left x 18#i32 18 rfl (by decide)
  have r18 := fun x => shift_right x 18#i32 18 rfl (by decide)
  have l25 := fun x => shift_left x 25#i32 25 rfl (by decide)
  have r25 := fun x => shift_right x 25#i32 25 rfl (by decide)
  have l11 := fun x => shift_left x 11#i32 11 rfl (by decide)
  have r11 := fun x => shift_right x 11#i32 11 rfl (by decide)
  have l7 := fun x => shift_left x 7#i32 7 rfl (by decide)
  have l14 := fun x => shift_left x 14#i32 14 rfl (by decide)
  have or (x y : BitVec 32) : ((⟨x⟩ : Std.I32) ||| ⟨y⟩) = ⟨x ||| y⟩ := rfl
  unfold bald_wasm_binary.binary.Reader.i32
  by_cases h : r.pos.val < r.bytes.val.length
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok (some r.bytes.val[r.pos.val]) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    refine Does.as ?_ (Straight.pass get _)
    by_cases small : r.bytes.val[r.pos.val].val < 128
    · obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos 1#usize (by change _ + 1 ≤ _; omega)
      have found := (congrArg (bald_binary_read.leadingSigned 32) (List.drop_eq_getElem_cons h)).trans (one_byte small)
      refine goal ?_ found is (taken r.bytes.val[r.pos.val].val 7 25 rfl (by decide) small)
      simp only [show r.bytes.val[r.pos.val] < 128#u8 from small,ite_true,widened,add,wadd,lift,bind_ok,bind_tc_ok,l25,r25]
    · refine Does.as ?_ (ite_eq_right (show ¬ r.bytes.val[r.pos.val] < 128#u8 from small))
      unfold bald_wasm_binary.binary.Reader.i32_multibyte
      obtain ⟨s,is⟩ : ∃ s : Slice Std.U8, s = r.bytes.drop r.pos := ⟨_,rfl⟩
      have list : s.val = r.bytes.val.drop r.pos.val := by rw [is]; simp
      have len : s.val.length = r.bytes.val.length - r.pos.val := by rw [list]; simp
      have size : (Slice.len s).val = s.val.length := by simp
      have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.bytes { start := r.pos } = ok (some s) := by
        have : r.pos.val ≤ r.bytes.val.length := by omega
        simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,this,is]
      refine Does.as ?_ (Straight.pass get _)
      dsimp only
      have item (i : Std.Usize) (lt : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
        simp only [Slice.index_usize]
        rw [show s[i]? = some s.val[i.val] from List.getElem?_eq_getElem lt]
      by_cases two : 2 ≤ s.val.length
      · refine Does.as ?_ (ite_eq_left (show Slice.len s ≥ 2#usize by change 2 ≤ (Slice.len s).val; omega))
        have first := item 0#usize (by change 0 < _; omega)
        have second := item 1#usize (by change 1 < _; omega)
        have first : Slice.index_usize s 0#usize = ok (s.val[0]'(by omega)) := first
        have second : Slice.index_usize s 1#usize = ok (s.val[1]'(by omega)) := second
        have big : 128 ≤ (s.val[0]'(by omega)).val := by simpa [list] using small
        have cut : r.bytes.val.drop r.pos.val = (s.val[0]'(by omega)) :: (s.val[1]'(by omega)) :: s.val.drop 2 := by
          rw [← list,← List.drop_eq_getElem_cons (by omega),← List.drop_eq_getElem_cons (by omega)]; rfl
        have low := bald_binary_read.low_bits (s.val[0]'(by omega))
        generalize s.val[0]'(by omega) = a at *
        have w1 := (s.val[1]'(by omega)).hBounds
        by_cases e : (s.val[1]'(by omega)).val < 128
        · obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos 2#usize (by change _ + 2 ≤ _; omega)
          have found := (congrArg (bald_binary_read.leadingSigned 32) cut).trans (two_bytes big e)
          have test : (s.val[1]'(by omega)) < 128#u8 := e
          generalize s.val[1]'(by omega) = b at *
          refine goal ?_ found is ((taken (a.val % 128 + b.val * 2^7) 14 18 rfl (by decide) (by omega)).trans ?_)
          · simp only [first,second,widened,low,test,ite_true,add,wadd,lift,bind_ok,bind_tc_ok,l7,l18,r18,or,
              bald_binary_read.join (a.val % 128) b.val 7 (by omega)]
          · split <;> split <;> omega
        · have past : ¬ (s.val[1]'(by omega)) < 128#u8 := e
          refine Does.as ?_ (Straight.pass first _)
          refine Does.as ?_ (Straight.pass rfl _)
          refine Does.as ?_ (Straight.pass (widened _) _)
          refine Does.as ?_ (Straight.pass second _)
          refine Does.as ?_ (ite_eq_right past)
          by_cases three : 3 ≤ s.val.length
          · refine Does.as ?_ (ite_eq_left (show Slice.len s ≥ 3#usize by change 3 ≤ (Slice.len s).val; omega))
            have third : Slice.index_usize s 2#usize = ok (s.val[2]'(by omega)) := item 2#usize (by change 2 < _; omega)
            by_cases f : (s.val[2]'(by omega)).val < 128
            · obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos 3#usize (by change _ + 3 ≤ _; omega)
              have more : s.val.drop 2 = (s.val[2]'(by omega)) :: s.val.drop 3 := List.drop_eq_getElem_cons (by omega)
              rw [more] at cut
              have found := (congrArg (bald_binary_read.leadingSigned 32) cut).trans (three_bytes big (by omega) f)
              have test : (s.val[2]'(by omega)) < 128#u8 := f
              have low2 := bald_binary_read.low_bits (s.val[1]'(by omega))
              generalize s.val[1]'(by omega) = b at *
              generalize s.val[2]'(by omega) = c at *
              refine goal ?_ found is ((taken (a.val % 128 + b.val % 128 * 2^7 + c.val * 2^14) 21 11 rfl (by decide) (by omega)).trans ?_)
              · simp only [third,widened,low,low2,test,ite_true,add,wadd,lift,bind_ok,bind_tc_ok,l7,l14,l11,r11,or,
                  bald_binary_read.join (a.val % 128) (b.val % 128) 7 (by omega),
                  bald_binary_read.join (a.val % 128 + b.val % 128 * 2^7) c.val 14 (by omega)]
              · split <;> split <;> omega
            · refine Does.as ?_ ((Straight.pass third _).trans (ite_eq_right (show ¬ (s.val[2]'(by omega)) < 128#u8 from f)))
              exact i32_general_reads r
          · refine Does.as ?_ (ite_eq_right (show ¬ Slice.len s ≥ 3#usize by change ¬ 3 ≤ (Slice.len s).val; omega))
            exact i32_general_reads r
      · refine Does.as ?_ (ite_eq_right (show ¬ Slice.len s ≥ 2#usize by change ¬ 2 ≤ (Slice.len s).val; omega))
        exact i32_general_reads r
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    refine Does.as ?_ (Straight.pass get _)
    unfold bald_wasm_binary.binary.Reader.i32_multibyte
    by_cases e : r.pos.val = r.bytes.val.length
    · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.bytes { start := r.pos } =
          ok (some (r.bytes.drop r.pos)) := by
        simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,show r.pos.val ≤ r.bytes.val.length by omega]
      have empty : ¬ Slice.len (r.bytes.drop r.pos) ≥ 2#usize := by
        change ¬ 2 ≤ (Slice.len (r.bytes.drop r.pos)).val
        simp; omega
      refine Does.as ?_ ((Straight.pass get _).trans (ite_eq_right empty))
      exact i32_general_reads r
    · have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.bytes { start := r.pos } = ok none := by
        simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,show ¬ r.pos.val ≤ r.bytes.val.length by omega]
      refine Does.as ?_ (Straight.pass get _)
      exact i32_general_reads r

#print axioms i32_reads
#print axioms i64_reads
end WasmParse
