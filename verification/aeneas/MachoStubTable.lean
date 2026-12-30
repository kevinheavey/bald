import MachoStubReach
import MachoWords

/-! The import and selector stubs are the reference linker's, for addresses
below 2^63. Import stubs are compared with the bytes that
`MachoLink.Tables.stub` lists. The reference has no selector stubs yet, so
each of their fields is compared with the relocation that would fill it. -/
open Aeneas Aeneas.Std Result bald_macho_link_image bald_macho_link_image.bald_macho_stubs
open LeFields (word)
open MachoLink.Reloc (Form pageOf)
open MachoLink.Tables (le stub reach)
open MachoBytes (raw splice)
open MachoStubReach (Outside adrpTo ldrTo near page distance)
namespace MachoStubTable

private theorem distance_exact (pc target : Std.U64) (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63) :
    (distance pc target).val = (pageOf target.val - pageOf pc.val) / 4096 ∧
      (page target : Int) - page pc = pageOf target.val - pageOf pc.val := by
  have wraps := MachoStubReach.distance_value pc target
  have small : -2 ^ 63 ≤ 4096 * (distance pc target).val ∧ 4096 * (distance pc target).val < 2 ^ 63 := by
    have : (distance pc target).val = ((target.bv &&& 0xfffffffffffff000#64) -
        (pc.bv &&& 0xfffffffffffff000#64) : BitVec 64).toInt / 4096 := by
      change (BitVec.sshiftRight _ 12).toInt = _
      rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]; rfl
    have lo := BitVec.le_toInt ((target.bv &&& 0xfffffffffffff000#64) - (pc.bv &&& 0xfffffffffffff000#64))
    have hi := BitVec.toInt_lt (x := (target.bv &&& 0xfffffffffffff000#64) - (pc.bv &&& 0xfffffffffffff000#64))
    omega
  unfold page at wraps ⊢
  unfold pageOf
  omega

/-- The reference's distance check for `adrp`. -/
theorem near_iff (pc target : Std.U64) (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63) :
    near pc target ↔ -1048576 ≤ (pageOf target.val - pageOf pc.val) / 4096 ∧
      (pageOf target.val - pageOf pc.val) / 4096 < 1048576 := by
  unfold near
  rw [(distance_exact pc target low low').1]

theorem back {l : List Std.U8} {k : Nat} : (BitVec.ofNat 32 (word l k)).toNat = word l k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (MachoBytes.word_small l k)

/-- The field holds the distance in pages. -/
private theorem adr_value {field : BitVec 21} {pc target : Std.U64} (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63)
    (lands : ((page pc : Int) + 4096 * field.toInt) % 2 ^ 64 = page target) :
    field.toInt = (pageOf target.val - pageOf pc.val) / 4096 := by
  have hi := BitVec.toInt_lt (x := field)
  have lo := BitVec.le_toInt field
  unfold page at lands
  unfold pageOf
  omega

private theorem kept {w : Nat} (h : w < 2 ^ 32) : (BitVec.ofNat 32 w).toNat = w := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem page_value {w reg : Nat} {pc target : Std.U64} (whole : w < 2 ^ 32) (small : reg < 32)
    (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63) (close : near pc target)
    (is : adrpTo w reg pc target) :
    Form.page.write (0x90000000 + reg) pc.val target.val = .ok w := by
  have ⟨mask,lands⟩ := is
  have lands := lands close
  have value := adr_value low low' lands
  have base : (0x90000000#32 ||| BitVec.ofNat 32 reg).toNat = 0x90000000 + reg := by
    interval_cases reg <;> decide
  rw [← base,← kept whole]
  refine MachoWords.page ?_ ?_ ?_ ((near_iff pc target low low').mp close)
  · interval_cases reg <;> decide
  · rw [mask]; interval_cases reg <;> decide
  · rw [← value]
    exact BitVec.ofInt_toInt.symm

theorem load_value {w : Nat} {base : BitVec 32} {at_ : Int} {target : Std.U64} (whole : w < 2 ^ 32)
    (kind : MachoLink.Reloc.scale (BitVec.ofNat 32 base.toNat) = some 3) (clear : base &&& 0xffc003ff#32 = base)
    (aligned : target.val % 8 = 0) (is : ldrTo w base target) :
    Form.low.write base.toNat at_ target.val = .ok w := by
  have ⟨mask,field⟩ := is
  rw [← kept whole]
  refine MachoWords.low 3 kind (by change (target.val : Int) % 4096 % 8 = 0; omega) ?_
  have value : BitVec.ofInt 12 ((target.val : Int) % 4096 / (2 ^ 3 : Nat)) =
      (BitVec.ofNat 32 w).extractLsb' 10 12 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    change ((target.val : Int) % 4096 / 8 % 4096).toNat = _
    omega
  rw [value]
  clear value field kind
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have mask := congrArg (·.getLsbD n) mask
  have clear := congrArg (·.getLsbD n) clear
  simp only [BitVec.getLsbD_and] at mask clear
  rw [MachoLink.Reloc.insert_get _ _ _ _ hn]
  interval_cases n <;> simp_all

theorem page_word {l : List Std.U8} {k reg : Nat} {pc target : Std.U64} (small : reg < 32)
    (low : pc.val < 2 ^ 63) (low' : target.val < 2 ^ 63) (close : near pc target)
    (is : adrpTo (word l k) reg pc target) : Form.page.write (0x90000000 + reg) pc.val target.val = .ok (word l k) :=
  page_value (MachoBytes.word_small l k) small low low' close is

theorem load_word {l : List Std.U8} {k : Nat} {base : BitVec 32} {at_ : Int} {target : Std.U64}
    (kind : MachoLink.Reloc.scale (BitVec.ofNat 32 base.toNat) = some 3) (clear : base &&& 0xffc003ff#32 = base)
    (aligned : target.val % 8 = 0) (is : ldrTo (word l k) base target) :
    Form.low.write base.toNat at_ target.val = .ok (word l k) :=
  load_value (MachoBytes.word_small l k) kind clear aligned is

/-! ### Import stubs -/

private theorem adrp_pack {w : BitVec 32} {d : Nat} (small : d < 2 ^ 21) (reg : Nat) (r : reg < 32)
    (mask : w &&& 0x9f00001f#32 = 0x90000000#32 ||| BitVec.ofNat 32 reg)
    (field : MachoStubReach.adrField w = BitVec.ofNat 21 d) :
    w.toNat = MachoLink.Tables.pack (MachoLink.Tables.adrp reg d) := by
  have low : (w.extractLsb' 0 5).toNat = reg := by
    have := congrArg (fun x : BitVec 32 => (x.extractLsb' 0 5).toNat) mask
    have same : (w &&& 0x9f00001f#32).extractLsb' 0 5 = w.extractLsb' 0 5 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
    simp only [same] at this
    rw [this]; interval_cases reg <;> decide
  have opcode : (w.extractLsb' 24 5).toNat = 16 ∧ (w.extractLsb' 31 1).toNat = 1 := by
    have a := congrArg (fun x : BitVec 32 => (x.extractLsb' 24 5).toNat) mask
    have b := congrArg (fun x : BitVec 32 => (x.extractLsb' 31 1).toNat) mask
    have same : (w &&& 0x9f00001f#32).extractLsb' 24 5 = w.extractLsb' 24 5 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
    have same' : (w &&& 0x9f00001f#32).extractLsb' 31 1 = w.extractLsb' 31 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k; simp
    simp only [same] at a
    simp only [same'] at b
    rw [a,b]; constructor <;> (interval_cases reg <;> decide)
  have value := congrArg BitVec.toNat field
  rw [MachoStubReach.adrField,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at value
  simp only [BitVec.extractLsb'_toNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.div_one] at low opcode value
  have small := w.isLt
  have a : w.toNat / 16777216 = w.toNat / 32 / 524288 := by rw [Nat.div_div_eq_div_mul]
  have b : w.toNat / 536870912 = w.toNat / 32 / 524288 / 32 := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  have c : w.toNat / 2147483648 = w.toNat / 32 / 524288 / 32 / 4 := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rw [a,c] at opcode
  rw [b] at value
  simp only [MachoLink.Tables.pack,MachoLink.Tables.adrp]
  have rest : w.toNat = 32 * (w.toNat / 32) + reg := by omega
  have top : w.toNat / 32 / 524288 < 256 := by omega
  clear a b c mask field
  rw [rest]
  generalize w.toNat / 32 = y at *
  have high : d / 4 = y % 524288 := by omega
  have halves : d % 4 = y / 524288 / 32 % 4 := by omega
  have split : y = y % 524288 + 524288 * (16 + 32 * (y / 524288 / 32 % 4 + 4)) := by omega
  rw [high,halves]
  omega

private theorem load_pack {w : BitVec 32} {low : Nat} (mask : w &&& 0xffc003ff#32 = 0xf9400210#32)
    (field : (w.extractLsb' 10 12).toNat * 8 = low) :
    w.toNat = MachoLink.Tables.pack (MachoLink.Tables.loadSlot low) := by
  have a := congrArg (fun x : BitVec 32 => (x.extractLsb' 0 10).toNat) mask
  have b := congrArg (fun x : BitVec 32 => (x.extractLsb' 22 10).toNat) mask
  have same : (w &&& 0xffc003ff#32).extractLsb' 0 10 = w.extractLsb' 0 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  have same' : (w &&& 0xffc003ff#32).extractLsb' 22 10 = w.extractLsb' 22 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; interval_cases k <;> simp
  simp only [same] at a
  simp only [same'] at b
  have c : (0xf9400210#32 : BitVec 32).extractLsb' 0 10 = 528#10 := by decide
  have d : (0xf9400210#32 : BitVec 32).extractLsb' 22 10 = 997#10 := by decide
  rw [c] at a; rw [d] at b
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.reducePow,Nat.div_one] at a b field
  have := w.isLt
  simp only [MachoLink.Tables.pack,MachoLink.Tables.loadSlot]
  omega

/-- The arm64 import stub is the reference's, and both refuse the same slots. -/
theorem import_arm64 (out : Slice Std.U8) (field : Std.Usize) (at_ slot : Std.U64)
    (room : field.val + 12 ≤ out.val.length) (aligned : slot.val % 8 = 0)
    (low : at_.val < 2 ^ 63) (low' : slot.val < 2 ^ 63) :
    ∃ r after, encode_stub out .Arm64 field at_ slot = ok (r,after) ∧
      match stub .arm64 at_.val slot.val with
      | .ok bytes => r = some () ∧ raw after.val = splice (raw out.val) field.val bytes
      | .error _ => r = none ∧ after = out := by
  obtain ⟨r,after,run,iff,none',some'⟩ := MachoStubReach.arm64 out field at_ slot room aligned
  refine ⟨r,after,run,?_⟩
  have pages := near_iff at_ slot low low'
  by_cases close : near at_ slot
  · have made := iff.mpr close
    have ⟨first,second,third,rest⟩ := some' made
    have ⟨mask,lands⟩ := first
    have lands := lands close
    have bound := pages.mp close
    obtain ⟨d,is,small⟩ : ∃ d, reach 21 (at_.val / 4096) (slot.val / 4096) = .ok d ∧ d < 2 ^ 21 := by
      have ok : (decide (at_.val / 4096 ≤ slot.val / 4096 + 2 ^ (21 - 1)) &&
          decide (slot.val / 4096 < at_.val / 4096 + 2 ^ (21 - 1))) = true := by
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        unfold pageOf at bound; omega
      have run : ∃ d, reach 21 (at_.val / 4096) (slot.val / 4096) = .ok d := by
        simp only [reach,ok]; exact ⟨_,rfl⟩
      obtain ⟨d,run⟩ := run
      exact ⟨d,run,(MachoLink.Tables.land_reach21 run).2⟩
    have value : MachoStubReach.adrField (BitVec.ofNat 32 (word after.val field.val)) = BitVec.ofNat 21 d := by
      have back := is
      simp only [reach,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok] at back
      obtain ⟨_,_,back⟩ := back
      have value := adr_value low low' lands
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
      have bound := (MachoStubReach.adrField (BitVec.ofNat 32 (word after.val field.val))).isLt
      rw [BitVec.toInt_eq_toNat_cond] at value
      generalize (MachoStubReach.adrField (BitVec.ofNat 32 (word after.val field.val))).toNat = x at *
      unfold pageOf at value
      push_cast at value
      split_ifs at value back <;> omega
    have w0 := adrp_pack small 16 (by decide) mask value
    have w1 := load_pack second.1 second.2
    rw [back] at w0 w1
    simp only [stub,aligned,decide_true,is]
    refine ⟨made,?_⟩
    have all := MachoBytes.words [word after.val field.val,word after.val (field.val + 4),word after.val (field.val + 8)]
      room rest.1 rest.2 (by
        intro j h
        have : j < 3 := h
        interval_cases j <;> rfl)
    rw [all,third,← w0,← w1]
    simp
  · have failed : r = none := by
      cases r with
      | none => rfl
      | some u => exact absurd (iff.mp rfl) close
    have bad : (decide (at_.val / 4096 ≤ slot.val / 4096 + 2 ^ (21 - 1)) &&
        decide (slot.val / 4096 < at_.val / 4096 + 2 ^ (21 - 1))) = false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq,Bool.and_eq_true,decide_eq_true_eq]
      intro h
      apply close
      rw [pages]
      unfold pageOf; omega
    simp only [stub,aligned,decide_true,reach,bad]
    exact ⟨failed,none' failed⟩

private theorem signed_field {w : Nat} (small : w < 2 ^ 32) {source target d : Nat} {x : Int}
    (is : MachoStubReach.signed w = x) (value : x = target - source) (r : reach 32 source target = .ok d) : w = d := by
  simp only [reach,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨_,_,r⟩ := r
  unfold MachoStubReach.signed at is
  split_ifs at is r <;> omega

private theorem jump : raw [255#u8,37#u8] = le 2 0x25ff := by decide

private theorem joined {l : List Std.U8} {k d : Nat} (room : k + 6 ≤ l.length) (first : l[k]? = some 255#u8)
    (second : l[k + 1]? = some 37#u8) (same : word l (k + 2) = d) : raw ((l.drop k).take 6) = le 2 0x25ff ++ le 4 d := by
  have cut : (l.drop k).take 6 = (l.drop k).take 2 ++ (l.drop (k + 2)).take 4 := by
    rw [show 6 = 2 + 4 from rfl,List.take_add,List.drop_drop]
  have two : (l.drop k).take 2 = [255#u8,37#u8] := by
    rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at first second
    simp only [List.take_succ_cons,List.take_zero,Option.some.inj first,Option.some.inj second]
  have four : ((l.drop (k + 2)).take 4).length = 4 := by simp; omega
  rw [cut,MachoBytes.raw_append,two,jump,MachoBytes.raw_unsigned (List.take 4 _),four,← same]
  rfl

private theorem slot_distance {source target : Nat} {d : Int} (wraps : ((source : Int) + 6 + d) % 2 ^ 64 = target)
    (lo : -2 ^ 63 ≤ d) (hi : d < 2 ^ 63) (low : source < 2 ^ 63 - 6) (low' : target < 2 ^ 63) :
    d = target - (source + 6 : Nat) := by omega

private theorem slot_near {source target : Nat} {d : Int} (is : d = target - (source : Int)) :
    (-2147483648 ≤ d ∧ d < 2147483648) ↔
      (decide (source ≤ target + 2 ^ (32 - 1)) && decide (target < source + 2 ^ (32 - 1))) = true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]; omega

private theorem reach_some {source target : Nat}
    (h : (decide (source ≤ target + 2 ^ (32 - 1)) && decide (target < source + 2 ^ (32 - 1))) = true) :
    ∃ e, reach 32 source target = .ok e := by
  simp only [reach,h]; exact ⟨_,rfl⟩

private theorem x64_ok {source target d : Nat} (h : reach 32 (source + 6) target = .ok d) :
    stub .x64 source target = .ok (le 2 0x25ff ++ le 4 d) := by
  simp only [stub,h]; rfl

private theorem x64_error {source target : Nat}
    (h : ¬(decide (source + 6 ≤ target + 2 ^ (32 - 1)) && decide (target < source + 6 + 2 ^ (32 - 1))) = true) :
    ∃ m, stub .x64 source target = .error m := by
  simp only [stub,reach,Bool.eq_false_iff.mpr h]; exact ⟨_,rfl⟩

/-- The x86-64 import stub is the reference's, and both refuse the same slots. -/
theorem import_x86_64 (out : Slice Std.U8) (field : Std.Usize) (at_ slot : Std.U64)
    (room : field.val + 6 ≤ out.val.length) (low : at_.val < 2 ^ 63 - 6) (low' : slot.val < 2 ^ 63) :
    ∃ r after, encode_stub out .X86_64 field at_ slot = ok (r,after) ∧
      match stub .x64 at_.val slot.val with
      | .ok bytes => r = some () ∧ raw after.val = splice (raw out.val) field.val bytes
      | .error _ => r = none := by
  obtain ⟨r,after,d,run,wraps,lo,hi,iff,first,second,rel,rest⟩ := MachoStubReach.x86_64 out field at_ slot room
  refine ⟨r,after,run,?_⟩
  have value := slot_distance wraps lo hi low low'
  have check := iff.trans (slot_near value)
  by_cases fits : r = some ()
  · obtain ⟨e,run⟩ := reach_some (check.mp fits)
    have same := signed_field (MachoBytes.word_small _ _) (rel fits) value run
    rw [x64_ok run]
    refine ⟨fits,MachoBytes.spliced (by simpa using rest.2) ?_⟩
    have len : after.val.length = out.val.length := rest.1
    simp only [List.length_append,MachoLink.Tables.le_length,Nat.reduceAdd]
    exact joined (by omega) first second same
  · have none' : r = none := by
      cases r with
      | none => rfl
      | some u => exact absurd rfl fits
    obtain ⟨m,bad⟩ := x64_error (fun h => fits (check.mpr h))
    rw [bad]
    exact none'

#print axioms import_arm64
#print axioms import_x86_64
end MachoStubTable
