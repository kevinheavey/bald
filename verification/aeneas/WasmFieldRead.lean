import WasmFieldWrite
import WasmLinkFill
import Mathlib.Tactic.Ring

/-! `read_leb` reads a field exactly as the Lean linker does, if the number
takes up the whole field. -/
open Aeneas Aeneas.Std Result bald_wasm_reloc_field
namespace WasmField
set_option linter.unusedSimpArgs false

/-- The number that `read_leb` found. -/
def value : Number → Int
  | .Unsigned v => v.val
  | .Signed v => v.val

/-- The field as `read_leb` reads it: type indices are signed. -/
def readAs (kind : Nat) (f : WasmLink.Field) : WasmLink.Field :=
  { f with signed := f.signed || decide (kind = 6) }

private theorem clear (a b : Std.U8) : (a &&& b).val < 128 ↔ a.val < 128 ∨ b.val < 128 := by
  have bit : ∀ x : Std.U8, x.val < 128 ↔ x.val.testBit 7 = false := by
    intro x
    have : x.val < 256 := x.bv.isLt
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
    omega
  rw [bit,bit a,bit b,UScalar.val_and,Nat.testBit_and,Bool.and_eq_false_iff]

private theorem push (x y : Std.U64) (n : Nat) (low : x.val < 2^n) (room : y.val * 2^n < 2^64) :
    (x ||| (⟨y.bv <<< n⟩ : Std.U64)).val = x.val + y.val * 2^n := by
  have moved : (⟨y.bv <<< n⟩ : Std.U64).val = 2^n * y.val := by
    change (y.bv <<< n).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm (2^n)]
    exact Nat.mod_eq_of_lt room
  rw [UScalar.val_or,moved,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt low,Nat.add_comm,Nat.mul_comm]

private theorem seven (b : Std.U8) : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = b.val % 128 := by
  have : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = (b &&& 127#u8).val := by simp
  rw [this,UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

private theorem whole (b : Std.U8) : (core.convert.num.FromU64U8.from b).val = b.val := by simp

private theorem one (b : Std.U8) : (core.convert.num.FromU64U8.from (b &&& 1#u8)).val = b.val % 2 := by
  have : (core.convert.num.FromU64U8.from (b &&& 1#u8)).val = (b &&& 1#u8).val := by simp
  rw [this,UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 1

private theorem signed64 (v : Std.U64) :
    (UScalar.hcast .I64 v).val = if v.val < 2^63 then (v.val : Int) else v.val - 2^64 := by
  change (v.bv.setWidth 64).toInt = _
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  have : v.val < 2^64 := v.hBounds
  change (if 2 * (v.val % 2^64) < 2^64 then ((v.val % 2^64 : Nat) : Int) else ((v.val % 2^64 : Nat) : Int) - (2^64 : Nat)) = _
  split <;> split <;> omega

private theorem byte (b : Std.U8) : (UInt8.ofNat b.val).toNat = b.val := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt b.bv.isLt

private theorem unmark5 (a b c d e : Std.U8) :
    WasmLink.unmark (bytes [a,b,c,d,e]) =
      if (a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128) ∨ 128 ≤ e.val then none
      else some [a.val - 128,b.val - 128,c.val - 128,d.val - 128,e.val] := by
  simp only [bytes,List.map_cons,List.map_nil,WasmLink.unmark,byte]
  by_cases ha : a.val < 128 <;> by_cases hb : b.val < 128 <;> by_cases hc : c.val < 128 <;>
    by_cases hd : d.val < 128 <;> by_cases he : e.val < 128 <;>
    simp [ha,hb,hc,hd,he]

private theorem join5 (x0 x1 x2 x3 x4 : Std.U64) (h0 : x0.val < 128) (h1 : x1.val < 128) (h2 : x2.val < 128)
    (h3 : x3.val < 128) (h4 : x4.val < 128) :
    (x0 ||| (⟨x1.bv <<< 7⟩ : Std.U64) ||| (⟨x2.bv <<< 14⟩ : Std.U64) ||| (⟨x3.bv <<< 21⟩ : Std.U64) |||
      (⟨x4.bv <<< 28⟩ : Std.U64)).val =
      x0.val + x1.val * 2^7 + x2.val * 2^14 + x3.val * 2^21 + x4.val * 2^28 := by
  have s1 := push x0 x1 7 (by omega) (by omega)
  have s2 := push _ x2 14 (by rw [s1]; omega) (by omega)
  have s3 := push _ x3 21 (by rw [s2,s1]; omega) (by omega)
  have s4 := push _ x4 28 (by rw [s3,s2,s1]; omega) (by omega)
  rw [s4,s3,s2,s1]

private theorem five (l : List Std.U8) (h : l.length = 5) : ∃ a b c d e, l = [a,b,c,d,e] := by
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,l⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a,b,c,d,e,rfl⟩

private theorem extend (v : Std.U64) (h : v.val < 2^35) :
    (v ||| ~~~34359738367#u64).val = v.val + 18446744039349813248 := by
  have top : (~~~34359738367#u64 : Std.U64).val = 2^35 * (2^29 - 1) := by decide
  rw [UScalar.val_or,top,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt h]
  omega

private theorem read32 {kind : Std.U8} {field : Slice Std.U8} {s : Bool}
    (enc : RelocEncoding.for_kind kind = ok .Leb32) (sgn : signed kind = ok s)
    (len : field.val.length = 5) :
    ∃ o, read_leb kind field = ok o ∧ o.map value = WasmLink.Field.read ⟨true,false,s⟩ (bytes field.val) := by
  have size : Slice.len field = 5#usize := UScalar.eq_of_val_eq (by simpa using len)
  obtain ⟨a,b,c,d,e,same⟩ := five field.val len
  have i0 : Slice.index_usize field 0#usize = ok a := by simp [Slice.index_usize,same]
  have i1 : Slice.index_usize field 1#usize = ok b := by simp [Slice.index_usize,same]
  have i2 : Slice.index_usize field 2#usize = ok c := by simp [Slice.index_usize,same]
  have i3 : Slice.index_usize field 3#usize = ok d := by simp [Slice.index_usize,same]
  have i4 : Slice.index_usize field 4#usize = ok e := by simp [Slice.index_usize,same]
  have high : (a &&& b &&& c &&& d < 128#u8) ↔ a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 := by
    change (a &&& b &&& c &&& d).val < 128 ↔ _
    rw [clear,clear,clear]; tauto
  have past : (e >= 128#u8) ↔ 128 ≤ e.val := Iff.rfl
  have p8 : (e < 8#u8) ↔ e.val < 8 := Iff.rfl
  have p16 : (e < 16#u8) ↔ e.val < 16 := Iff.rfl
  have p120 : (e >= 120#u8) ↔ 120 ≤ e.val := Iff.rfl
  simp only [read_leb,enc,sgn,bind_ok,size,i0,i1,i2,i3,i4,lift,high,past,ite_true]
  simp only [WasmLink.Field.read,same,unmark5]
  by_cases marks : a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128
  · exact ⟨none,by simp [marks],by simp [marks]⟩
  by_cases last : 128 ≤ e.val
  · exact ⟨none,by simp [last],by simp [last]⟩
  have ba : a.val < 256 := a.bv.isLt
  have bb : b.val < 256 := b.bv.isLt
  have bc : c.val < 256 := c.bv.isLt
  have bd : d.val < 256 := d.bv.isLt
  have joined := join5 (core.convert.num.FromU64U8.from (a &&& 127#u8)) (core.convert.num.FromU64U8.from (b &&& 127#u8))
    (core.convert.num.FromU64U8.from (c &&& 127#u8)) (core.convert.num.FromU64U8.from (d &&& 127#u8))
    (core.convert.num.FromU64U8.from e) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega)
    (by rw [seven]; omega) (by rw [whole]; omega)
  simp only [seven] at joined
  simp only [whole] at joined
  straight [marks,last,ite_false,p8,p16,p120,show (7#i32 : Std.I32).toNat = 7 from rfl,
    show (14#i32 : Std.I32).toNat = 14 from rfl,show (21#i32 : Std.I32).toNat = 21 from rfl,
    show (28#i32 : Std.I32).toNat = 28 from rfl]
  generalize (_ ||| (⟨(core.convert.num.FromU64U8.from e).bv <<< 28⟩ : Std.U64)) = v at joined ⊢
  have ext := extend v (by omega)
  have total : WasmLink.total 128 [a.val - 128,b.val - 128,c.val - 128,d.val - 128,e.val] = v.val := by
    simp only [WasmLink.total]
    omega
  have long : (bytes [a,b,c,d,e]).length = 5 := rfl
  have narrow : v.val < 2^35 := by omega
  have e8 : e.val < 8 ↔ v.val < 2^31 := by omega
  have e16 : e.val < 16 ↔ v.val < 2^32 := by omega
  have e120 : 120 ≤ e.val ↔ 2^35 - 2^31 ≤ v.val := by omega
  simp only [e8,e16,e120,long,WasmLink.Field.width,WasmLink.Field.base,ite_true,total,List.length_cons,List.length_nil,
    or_self,ite_false,gt_iff_lt,lt_self_iff_false,ne_eq,not_true_eq_false,and_false]
  clear total e8 e16 e120 joined
  cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false,WasmLink.Field.number,WasmLink.wrap,WasmLink.Field.bits,
    true_and,false_and]
  · by_cases small : v.val < 2^31
    · refine ⟨_,by rw [ite_eq_left small],?_⟩
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some,value]
      exact congrArg some (by omega)
    by_cases fits : v.val < 2^32
    · refine ⟨_,by rw [ite_eq_right small,ite_eq_left fits],?_⟩
      rw [ite_eq_left (by omega)]
      simp only [Option.map_some,value]
      exact congrArg some (by omega)
    · refine ⟨_,by rw [ite_eq_right small,ite_eq_right fits],?_⟩
      rw [ite_eq_right (by omega)]
      rfl
  · by_cases small : v.val < 2^31
    · refine ⟨_,by rw [ite_eq_left small],?_⟩
      rw [ite_eq_left (by split_ifs <;> omega)]
      simp only [Option.map_some,value,signed64]
      exact congrArg some (by split_ifs <;> omega)
    by_cases fits : 2^35 - 2^31 ≤ v.val
    · refine ⟨_,by rw [ite_eq_right small,ite_eq_left fits],?_⟩
      rw [ite_eq_left (by split_ifs <;> omega)]
      simp only [Option.map_some,value,signed64,ext]
      exact congrArg some (by split_ifs <;> omega)
    · refine ⟨_,by rw [ite_eq_right small,ite_eq_right fits],?_⟩
      rw [ite_eq_right (by split_ifs <;> omega)]
      rfl

private theorem unmark10 (a b c d e f g h i j : Std.U8) :
    WasmLink.unmark (bytes [a,b,c,d,e,f,g,h,i,j]) =
      if (a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 ∨ e.val < 128 ∨ f.val < 128 ∨ g.val < 128 ∨ h.val < 128 ∨ i.val < 128) ∨ 128 ≤ j.val then none
      else some [a.val - 128,b.val - 128,c.val - 128,d.val - 128,e.val - 128,f.val - 128,g.val - 128,h.val - 128,i.val - 128,j.val] := by
  simp only [bytes,List.map_cons,List.map_nil,WasmLink.unmark,byte]
  by_cases ha : a.val < 128
  · simp [ha]
  by_cases hb : b.val < 128
  · simp [hb]
  by_cases hc : c.val < 128
  · simp [hc]
  by_cases hd : d.val < 128
  · simp [hd]
  by_cases he : e.val < 128
  · simp [he]
  by_cases hf : f.val < 128
  · simp [hf]
  by_cases hg : g.val < 128
  · simp [hg]
  by_cases hh : h.val < 128
  · simp [hh]
  by_cases hi : i.val < 128
  · simp [hi]
  by_cases hj : j.val < 128 <;> simp [ha,hb,hc,hd,he,hf,hg,hh,hi,hj]

private theorem join10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Std.U64) (h0 : x0.val < 128) (h1 : x1.val < 128) (h2 : x2.val < 128) (h3 : x3.val < 128) (h4 : x4.val < 128) (h5 : x5.val < 128) (h6 : x6.val < 128) (h7 : x7.val < 128) (h8 : x8.val < 128)
    (h9 : x9.val < 2) :
    (x0 ||| (⟨x1.bv <<< 7⟩ : Std.U64) ||| (⟨x2.bv <<< 14⟩ : Std.U64) ||| (⟨x3.bv <<< 21⟩ : Std.U64) ||| (⟨x4.bv <<< 28⟩ : Std.U64) ||| (⟨x5.bv <<< 35⟩ : Std.U64) ||| (⟨x6.bv <<< 42⟩ : Std.U64) ||| (⟨x7.bv <<< 49⟩ : Std.U64) ||| (⟨x8.bv <<< 56⟩ : Std.U64) ||| (⟨x9.bv <<< 63⟩ : Std.U64)).val =
      x0.val + x1.val * 2^7 + x2.val * 2^14 + x3.val * 2^21 + x4.val * 2^28 + x5.val * 2^35 + x6.val * 2^42 + x7.val * 2^49 + x8.val * 2^56 + x9.val * 2^63 := by
  have s1 := push x0 x1 7 (by omega) (by omega)
  have s2 := push _ x2 14 (by rw [s1]; omega) (by omega)
  have s3 := push _ x3 21 (by rw [s2,s1]; omega) (by omega)
  have s4 := push _ x4 28 (by rw [s3,s2,s1]; omega) (by omega)
  have s5 := push _ x5 35 (by rw [s4,s3,s2,s1]; omega) (by omega)
  have s6 := push _ x6 42 (by rw [s5,s4,s3,s2,s1]; omega) (by omega)
  have s7 := push _ x7 49 (by rw [s6,s5,s4,s3,s2,s1]; omega) (by omega)
  have s8 := push _ x8 56 (by rw [s7,s6,s5,s4,s3,s2,s1]; omega) (by omega)
  have s9 := push _ x9 63 (by rw [s8,s7,s6,s5,s4,s3,s2,s1]; omega) (by omega)
  rw [s9,s8,s7,s6,s5,s4,s3,s2,s1]

private theorem ten (l : List Std.U8) (len : l.length = 10) : ∃ a b c d e f g h i j, l = [a,b,c,d,e,f,g,h,i,j] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, _ | ⟨j,_ | ⟨k,l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  exact ⟨a,b,c,d,e,f,g,h,i,j,rfl⟩

/-- A number of ten digits whose lowest 63 bits are `low`. -/
private theorem settle (s : Bool) (low j : Nat) (small : low < 2^63) (last : j < 128) :
    (if WasmLink.Field.number ⟨true,true,s⟩ (WasmLink.wrap s 1180591620717411303424 (low + j * 2^63 : Nat)) =
        WasmLink.wrap s 1180591620717411303424 (low + j * 2^63 : Nat) then
      some (WasmLink.wrap s 1180591620717411303424 (low + j * 2^63 : Nat)) else none) =
    if j = 0 then some (low : Int)
    else if s then if j = 127 then some ((low : Int) - 2^63) else none
    else if j = 1 then some ((low : Int) + 2^63) else none := by
  have fold : ∀ v : Int, WasmLink.Field.number ⟨true,true,s⟩ v = WasmLink.wrap s 18446744073709551616 v := fun _ => rfl
  rw [fold]
  have whole : ((low + j * 2^63 : Nat) : Int) = low + j * 9223372036854775808 := by push_cast; norm_num
  rw [whole]
  cases s
  · simp only [WasmLink.wrap,Bool.false_eq_true,false_and,ite_false]
    by_cases zero : j = 0
    · subst zero
      rw [ite_eq_left (by omega),ite_eq_left rfl]
      exact congrArg some (by omega)
    by_cases top : j = 1
    · subst top
      rw [ite_eq_left (by omega),ite_eq_right (by decide),ite_eq_left rfl]
      exact congrArg some (by omega)
    · rw [ite_eq_right (by omega),ite_eq_right zero,ite_eq_right top]
  · simp only [WasmLink.wrap,true_and,ite_true]
    by_cases zero : j = 0
    · subst zero
      have w : (if ((1180591620717411303424 : Nat) : Int) ≤ 2 * (((low : Int) + (0 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat))
          then ((low : Int) + (0 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat) - (1180591620717411303424 : Nat)
          else ((low : Int) + (0 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat)) = low := by split <;> omega
      rw [w,ite_eq_left (by split <;> omega),ite_eq_left rfl]
    by_cases top : j = 127
    · subst top
      have w : (if ((1180591620717411303424 : Nat) : Int) ≤ 2 * (((low : Int) + (127 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat))
          then ((low : Int) + (127 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat) - (1180591620717411303424 : Nat)
          else ((low : Int) + (127 : Nat) * 9223372036854775808) % (1180591620717411303424 : Nat)) = low - 2^63 := by split <;> omega
      rw [w,ite_eq_left (by split <;> omega),ite_eq_right (by decide),ite_eq_left rfl]
    · rw [ite_eq_right (by split <;> split <;> omega),ite_eq_right zero,ite_eq_right top]

private theorem reads10 (a b c d e f g h i j : Std.U8) (s : Bool) :
    WasmLink.Field.read ⟨true,true,s⟩ (bytes [a,b,c,d,e,f,g,h,i,j]) =
      if (a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 ∨ e.val < 128 ∨ f.val < 128 ∨ g.val < 128 ∨ h.val < 128 ∨ i.val < 128) ∨ 128 ≤ j.val then none
      else
        let low : Nat := a.val % 128 + b.val % 128 * 2^7 + c.val % 128 * 2^14 + d.val % 128 * 2^21 +
      e.val % 128 * 2^28 + f.val % 128 * 2^35 + g.val % 128 * 2^42 + h.val % 128 * 2^49 + i.val % 128 * 2^56
        if j.val = 0 then some (low : Int)
        else if s then if j.val = 127 then some ((low : Int) - 2^63) else none
        else if j.val = 1 then some ((low : Int) + 2^63) else none := by
  have long : (bytes [a,b,c,d,e,f,g,h,i,j]).length = 10 := rfl
  unfold WasmLink.Field.read
  simp only [long,unmark10,WasmLink.Field.width,ite_true,gt_iff_lt,lt_self_iff_false,Bool.not_true,
    Bool.false_eq_true,false_and,or_self,ite_false]
  by_cases bad : (a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 ∨ e.val < 128 ∨ f.val < 128 ∨ g.val < 128 ∨ h.val < 128 ∨ i.val < 128) ∨ 128 ≤ j.val
  · simp only [bad,ite_true]
  simp only [bad,ite_false]
  simp only [not_or] at bad
  obtain ⟨⟨ma,mb,mc,md,me,mf,mg,mh,mi⟩,mj⟩ := bad
  have strip (x : Std.U8) (mark : ¬ x.val < 128) : x.val - 128 = x.val % 128 := by
    have : x.val < 256 := x.bv.isLt
    omega
  rw [strip a ma,strip b mb,strip c mc,strip d md,strip e me,strip f mf,strip g mg,strip h mh,strip i mi]
  rw [← settle s _ j.val (by omega) (by omega)]
  have total : WasmLink.total 128 [a.val % 128,b.val % 128,c.val % 128,d.val % 128,e.val % 128,f.val % 128,g.val % 128,h.val % 128,i.val % 128,j.val] =
      (a.val % 128 + b.val % 128 * 2^7 + c.val % 128 * 2^14 + d.val % 128 * 2^21 +
      e.val % 128 * 2^28 + f.val % 128 * 2^35 + g.val % 128 * 2^42 + h.val % 128 * 2^49 + i.val % 128 * 2^56) + j.val * 2^63 := by
    simp only [WasmLink.total]
    ring
  rw [← total]
  have sized : WasmLink.Field.base ⟨true,true,s⟩ = 128 := rfl
  have power : 128 ^ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 1180591620717411303424 := by norm_num
  simp only [sized,List.length_cons,List.length_nil,power]

private theorem read64 {kind : Std.U8} {field : Slice Std.U8} {s : Bool}
    (enc : RelocEncoding.for_kind kind = ok .Leb64) (sgn : signed kind = ok s)
    (len : field.val.length = 10) :
    ∃ o, read_leb kind field = ok o ∧ o.map value = WasmLink.Field.read ⟨true,true,s⟩ (bytes field.val) := by
  have size : Slice.len field = 10#usize := UScalar.eq_of_val_eq (by simpa using len)
  obtain ⟨a,b,c,d,e,f,g,h,i,j,same⟩ := ten field.val len
  have i0 : Slice.index_usize field 0#usize = ok a := by simp [Slice.index_usize,same]
  have i1 : Slice.index_usize field 1#usize = ok b := by simp [Slice.index_usize,same]
  have i2 : Slice.index_usize field 2#usize = ok c := by simp [Slice.index_usize,same]
  have i3 : Slice.index_usize field 3#usize = ok d := by simp [Slice.index_usize,same]
  have i4 : Slice.index_usize field 4#usize = ok e := by simp [Slice.index_usize,same]
  have i5 : Slice.index_usize field 5#usize = ok f := by simp [Slice.index_usize,same]
  have i6 : Slice.index_usize field 6#usize = ok g := by simp [Slice.index_usize,same]
  have i7 : Slice.index_usize field 7#usize = ok h := by simp [Slice.index_usize,same]
  have i8 : Slice.index_usize field 8#usize = ok i := by simp [Slice.index_usize,same]
  have i9 : Slice.index_usize field 9#usize = ok j := by simp [Slice.index_usize,same]
  have high : (a &&& b &&& c &&& d &&& e &&& f &&& g &&& h &&& i < 128#u8) ↔ a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 ∨ e.val < 128 ∨ f.val < 128 ∨ g.val < 128 ∨ h.val < 128 ∨ i.val < 128 := by
    change (a &&& b &&& c &&& d &&& e &&& f &&& g &&& h &&& i).val < 128 ↔ _
    rw [clear,clear,clear,clear,clear,clear,clear,clear]; tauto
  simp only [read_leb,enc,sgn,bind_ok,size,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,lift,high,ite_true]
  simp only [same,reads10]
  by_cases marks : a.val < 128 ∨ b.val < 128 ∨ c.val < 128 ∨ d.val < 128 ∨ e.val < 128 ∨ f.val < 128 ∨ g.val < 128 ∨ h.val < 128 ∨ i.val < 128
  · exact ⟨none,by simp [marks],by simp [marks]⟩
  have ba : a.val < 256 := a.bv.isLt
  have bb : b.val < 256 := b.bv.isLt
  have bc : c.val < 256 := c.bv.isLt
  have bd : d.val < 256 := d.bv.isLt
  have be : e.val < 256 := e.bv.isLt
  have bf : f.val < 256 := f.bv.isLt
  have bg : g.val < 256 := g.bv.isLt
  have bh : h.val < 256 := h.bv.isLt
  have bi : i.val < 256 := i.bv.isLt
  have bj : j.val < 256 := j.bv.isLt
  have joined := join10 (core.convert.num.FromU64U8.from (a &&& 127#u8)) (core.convert.num.FromU64U8.from (b &&& 127#u8)) (core.convert.num.FromU64U8.from (c &&& 127#u8)) (core.convert.num.FromU64U8.from (d &&& 127#u8)) (core.convert.num.FromU64U8.from (e &&& 127#u8)) (core.convert.num.FromU64U8.from (f &&& 127#u8)) (core.convert.num.FromU64U8.from (g &&& 127#u8)) (core.convert.num.FromU64U8.from (h &&& 127#u8)) (core.convert.num.FromU64U8.from (i &&& 127#u8))
    (core.convert.num.FromU64U8.from (j &&& 1#u8)) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [seven]; omega) (by rw [one]; omega)
  simp only [seven,one] at joined
  straight [marks,ite_false,show (7#i32 : Std.I32).toNat = 7 from rfl,show (14#i32 : Std.I32).toNat = 14 from rfl,show (21#i32 : Std.I32).toNat = 21 from rfl,show (28#i32 : Std.I32).toNat = 28 from rfl,show (35#i32 : Std.I32).toNat = 35 from rfl,show (42#i32 : Std.I32).toNat = 42 from rfl,show (49#i32 : Std.I32).toNat = 49 from rfl,show (56#i32 : Std.I32).toNat = 56 from rfl,show (63#i32 : Std.I32).toNat = 63 from rfl]
  generalize (_ ||| (⟨(core.convert.num.FromU64U8.from (j &&& 1#u8)).bv <<< 63⟩ : Std.U64)) = v at joined ⊢
  have small : a.val % 128 + b.val % 128 * 2^7 + c.val % 128 * 2^14 + d.val % 128 * 2^21 +
      e.val % 128 * 2^28 + f.val % 128 * 2^35 + g.val % 128 * 2^42 + h.val % 128 * 2^49 + i.val % 128 * 2^56 < 2^63 := by omega
  simp only [marks,false_or]
  generalize (a.val % 128 + b.val % 128 * 2^7 + c.val % 128 * 2^14 + d.val % 128 * 2^21 +
      e.val % 128 * 2^28 + f.val % 128 * 2^35 + g.val % 128 * 2^42 + h.val % 128 * 2^49 + i.val % 128 * 2^56) = low at joined small ⊢
  have ne (n : Std.U8) : (j != n) = decide (¬ j.val = n.val) := by
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]
  simp only [ne,show (0#u8 : Std.U8).val = 0 from rfl]
  clear marks high ba bb bc bd be bf bg bh bi
  by_cases zero : j.val = 0
  · have few : v.val < 2^63 := by omega
    have fine : ¬ 128 ≤ j.val := by omega
    simp only [zero,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true,fine]
    cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · exact ⟨_,rfl,congrArg some (by simp only [value]; omega)⟩
    · exact ⟨_,rfl,congrArg some (by simp only [value,signed64,few,ite_true]; omega)⟩
  cases s <;> simp only [zero,not_false_eq_true,decide_true,ite_true,Bool.false_eq_true,ite_false,bind_ok,
    show (1#u8 : Std.U8).val = 1 from rfl,show (127#u8 : Std.U8).val = 127 from rfl]
  · by_cases top : j.val = 1
    · have fine : ¬ 128 ≤ j.val := by omega
      simp only [fine,ite_false]
      simp only [top,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨_,rfl,congrArg some (by simp only [value]; omega)⟩
    · refine ⟨none,by simp only [top,not_false_eq_true,decide_true,ite_true],?_⟩
      simp only [top,ite_false,ite_self,Option.map_none]
  · by_cases top : j.val = 127
    · have fine : ¬ 128 ≤ j.val := by omega
      have large : ¬ v.val < 2^63 := by omega
      simp only [fine,ite_false]
      simp only [top,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨_,rfl,congrArg some (by simp only [value,signed64,large,ite_false]; omega)⟩
    · refine ⟨none,by simp only [top,not_false_eq_true,decide_true,ite_true],?_⟩
      simp only [top,ite_false,ite_self,Option.map_none]

def isSigned : Number → Bool
  | .Signed _ => true
  | .Unsigned _ => false

theorem read_leb_sign {kind : Std.U8} {field : Slice Std.U8} {e : RelocEncoding} {s : Bool} {m : Number}
    (enc : RelocEncoding.for_kind kind = ok e) (sgn : signed kind = ok s) (run : read_leb kind field = ok (some m)) : isSigned m = s := by
  suffices ∃ o, read_leb kind field = ok o ∧ ∀ m, o = some m → isSigned m = s by
    obtain ⟨o,run',sign⟩ := this
    rw [run] at run'
    exact sign m (by simpa using run'.symm)
  cases e
  · exact ⟨none,by simp only [read_leb,enc,bind_ok],by simp⟩
  · exact ⟨none,by simp only [read_leb,enc,bind_ok],by simp⟩
  · by_cases len : field.val.length = 5
    · have size : Slice.len field = 5#usize := UScalar.eq_of_val_eq (by simpa using len)
      obtain ⟨a,b,c,d,e,same⟩ := five field.val len
      have i0 : Slice.index_usize field 0#usize = ok a := by simp [Slice.index_usize,same]
      have i1 : Slice.index_usize field 1#usize = ok b := by simp [Slice.index_usize,same]
      have i2 : Slice.index_usize field 2#usize = ok c := by simp [Slice.index_usize,same]
      have i3 : Slice.index_usize field 3#usize = ok d := by simp [Slice.index_usize,same]
      have i4 : Slice.index_usize field 4#usize = ok e := by simp [Slice.index_usize,same]
      simp only [read_leb,enc,sgn,bind_ok,size,i0,i1,i2,i3,i4,lift,ite_true]
      straight [ite_true]
      cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> split_ifs <;> exact ⟨_,rfl,by simp [isSigned]⟩
    · have ne : ¬ Slice.len field = 5#usize := fun e => len (by simpa using congrArg UScalar.val e)
      exact ⟨none,by simp only [read_leb,enc,bind_ok,ne,ite_false],by simp⟩
  · by_cases len : field.val.length = 10
    · have size : Slice.len field = 10#usize := UScalar.eq_of_val_eq (by simpa using len)
      obtain ⟨a,b,c,d,e,f,g,h,i,j,same⟩ := ten field.val len
      have i0 : Slice.index_usize field 0#usize = ok a := by simp [Slice.index_usize,same]
      have i1 : Slice.index_usize field 1#usize = ok b := by simp [Slice.index_usize,same]
      have i2 : Slice.index_usize field 2#usize = ok c := by simp [Slice.index_usize,same]
      have i3 : Slice.index_usize field 3#usize = ok d := by simp [Slice.index_usize,same]
      have i4 : Slice.index_usize field 4#usize = ok e := by simp [Slice.index_usize,same]
      have i5 : Slice.index_usize field 5#usize = ok f := by simp [Slice.index_usize,same]
      have i6 : Slice.index_usize field 6#usize = ok g := by simp [Slice.index_usize,same]
      have i7 : Slice.index_usize field 7#usize = ok h := by simp [Slice.index_usize,same]
      have i8 : Slice.index_usize field 8#usize = ok i := by simp [Slice.index_usize,same]
      have i9 : Slice.index_usize field 9#usize = ok j := by simp [Slice.index_usize,same]
      simp only [read_leb,enc,sgn,bind_ok,size,i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,lift,ite_true]
      straight [ite_true]
      cases s <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> split_ifs <;> (try simp only [bind_ok]) <;>
        (try split_ifs) <;> exact ⟨_,rfl,by simp [isSigned]⟩
    · have ne : ¬ Slice.len field = 10#usize := fun e => len (by simpa using congrArg UScalar.val e)
      exact ⟨none,by simp only [read_leb,enc,bind_ok,ne,ite_false],by simp⟩

/-- `read_leb` finds what the Lean linker's reader does in a LEB field that
takes up all of its bytes, and nothing elsewhere. -/
theorem read_leb_ok {kind : Std.U8} {field : Slice Std.U8} {r : WasmLink.Rule}
    (known : WasmLink.rule kind.val = some r) :
    ∃ o, read_leb kind field = ok o ∧ o.map value =
      if r.field.leb ∧ field.val.length = r.field.width then (readAs kind.val r.field).read (bytes field.val)
      else none := by
  have enc := encoding_ok known
  have sgn := signed_ok known
  rcases h : r.field with ⟨_ | _, _ | _, s⟩ <;> rw [h] at enc sgn
  · exact ⟨none,by simp only [read_leb,enc,encoding,bind_ok],by simp⟩
  · exact ⟨none,by simp only [read_leb,enc,encoding,bind_ok],by simp⟩
  · by_cases len : field.val.length = 5
    · obtain ⟨o,run,same⟩ := read32 enc sgn len
      exact ⟨o,run,by simpa [WasmLink.Field.width,len,readAs] using same⟩
    · have ne : ¬ Slice.len field = 5#usize := fun e => len (by simpa using congrArg UScalar.val e)
      exact ⟨none,by simp only [read_leb,enc,encoding,bind_ok,ne,ite_false],by simp [WasmLink.Field.width,len]⟩
  · by_cases len : field.val.length = 10
    · obtain ⟨o,run,same⟩ := read64 enc sgn len
      exact ⟨o,run,by simpa [WasmLink.Field.width,len,readAs] using same⟩
    · have ne : ¬ Slice.len field = 10#usize := fun e => len (by simpa using congrArg UScalar.val e)
      exact ⟨none,by simp only [read_leb,enc,encoding,bind_ok,ne,ite_false],by simp [WasmLink.Field.width,len]⟩

/-- So it reads back a number that is in all the bytes of its field. -/
theorem read_leb_filled {kind : Std.U8} {out : Slice Std.U8} {r : WasmLink.Rule} (n : Int)
    (known : WasmLink.rule kind.val = some r) (leb : r.field.leb = true) (index : kind.val = 6 → 0 ≤ n ∧ n < 2^31)
    (same : bytes out.val = r.field.encode n) :
    ∃ m, read_leb kind out = ok (some m) ∧ value m = r.field.number n := by
  have len' : out.val.length = r.field.width := by
    rw [← WasmLink.encode_length r.field n,← same]; simp [bytes]
  obtain ⟨o,read,found⟩ := read_leb_ok (field := out) known
  rw [ite_eq_left ⟨leb,len'⟩,same] at found
  have back : (readAs kind.val r.field).read (r.field.encode n) = some (r.field.number n) := by
    by_cases six : kind.val = 6
    · have few := index six
      rw [six] at known
      have row := Option.some.inj known
      have shape : r.field = WasmLink.uleb32 := by rw [← row]
      have a : WasmLink.uleb32.number n = n :=
        WasmLink.number_exact _ _ (by simp [WasmLink.uleb32]; omega) (by simp [WasmLink.uleb32,WasmLink.Field.bits]; omega)
      have b : WasmLink.sleb32.number n = n :=
        WasmLink.number_exact _ _ (by simp [WasmLink.sleb32,WasmLink.Field.bits]; omega)
          (by simp [WasmLink.sleb32,WasmLink.Field.bits]; omega)
      have twin : WasmLink.uleb32.encode n = WasmLink.sleb32.encode n := by
        unfold WasmLink.Field.encode; rw [a,b]; rfl
      have reader : readAs kind.val WasmLink.uleb32 = WasmLink.sleb32 := by rw [six]; rfl
      rw [shape,reader,twin,WasmLink.read_encode,a,b]
    · have reader : readAs kind.val r.field = r.field := by simp [readAs,six]
      rw [reader,WasmLink.read_encode]
  rw [back] at found
  cases o with
  | none => cases found
  | some m => exact ⟨m,read,Option.some.inj found⟩

/-- What `rewrite` writes in place of the field. -/
def shortest : Number → ByteArray
  | .Unsigned v => CoreLink.putUnsigned v.val
  | .Signed v => CoreLink.putSigned v.val

/-- That is the short form of the Lean linker, for the number in the field. -/
theorem read_leb_short {kind : Std.U8} {out : Slice Std.U8} {r : WasmLink.Rule} (n : Int)
    (known : WasmLink.rule kind.val = some r) (leb : r.field.leb = true) (index : kind.val = 6 → 0 ≤ n ∧ n < 2^31)
    (same : bytes out.val = r.field.encode n) :
    ∃ m, read_leb kind out = ok (some m) ∧ shortest m = r.short n := by
  obtain ⟨m,read,same⟩ := read_leb_filled n known leb index same
  have sign := read_leb_sign (encoding_ok known) (signed_ok known) read
  have six : r.targets.isEmpty = decide (kind.val = 6) := by
    clear * - known
    each_kind kind known <;> rfl
  refine ⟨m,read,?_⟩
  unfold WasmLink.Rule.short
  rw [six,← same]
  rw [leb,Bool.true_and] at sign
  cases m with
  | Signed v => rw [ite_eq_left (by simpa [isSigned] using sign.symm)]; rfl
  | Unsigned v =>
    rw [ite_eq_right (by simpa [isSigned] using sign.symm)]
    exact congrArg CoreLink.putUnsigned (Int.toNat_natCast _).symm

/-- `store` leaves the number so. -/
theorem read_leb_store {kind : Std.U8} {field out : Slice Std.U8} {v : Std.U64} {r : WasmLink.Rule} (n : Int)
    (known : WasmLink.rule kind.val = some r) (leb : r.field.leb = true) (len : field.val.length = r.field.width)
    (word : (v.val : Int) = n % 2^64) (index : kind.val = 6 → 0 ≤ n ∧ n < 2^31)
    (run : store kind field v = ok (.Ok (),out)) :
    ∃ m, read_leb kind out = ok (some m) ∧ value m = r.field.number n := by
  obtain ⟨out',run',same⟩ := store_field n known len word (by intro six; have := index six; omega)
  rw [run] at run'
  simp only [Result.ok.injEq,Prod.mk.injEq,true_and] at run'
  subst run'
  exact read_leb_filled n known leb index same

#print axioms read_leb_ok
#print axioms read_leb_short
#print axioms read_leb_store

end WasmField
