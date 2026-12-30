import MachoRelocKinds
import Straight

/-! **The relocations of a section.** If Bald's tables answer truthfully about each of them, Bald leaves the section that the claim computes
from the object file, or reports an error. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.Reloc (Context Site)
open MachoLink.InPlace (Want Apart Done Touches)
namespace MachoRelocTable
open MachoRelocBytes MachoRelocNames MachoRelocNear MachoRelocSection MachoRelocEach MachoRelocKinds
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Info := bald_macho_types.RelocationInfo

/-! ### Fields of a record -/

/-- The type of a record, the width of its field and where that is. -/
def code (r : Info) : Nat := r.r_info.val/2^28
def width (r : Info) : Nat := 2^(r.r_info.val/2^25%4)
def offset (r : Info) : Nat := r.r_address.val.toNat

theorem type_is (r : Info) : ∃ k, bald_macho_types.RelocationInfo.r_type r = ok k ∧ k.val = code r := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.r_type],?_⟩
  change (((r.r_info.bv >>> 28) &&& 15#32).setWidth 8).toNat = r.r_info.bv.toNat / 2^28
  have small : r.r_info.bv.toNat < 2^32 := r.r_info.bv.isLt
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (15#32).toNat = 2^4 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem width_is (r : Info) : ∃ n, bald_macho_types.RelocationInfo.field_width r = ok n ∧ n.val = width r := by
  have length : ∃ i, bald_macho_types.RelocationInfo.length r = ok i ∧ i.val = r.r_info.val/2^25%4 := by
    refine ⟨_,by straight [bald_macho_types.RelocationInfo.length],?_⟩
    change (((r.r_info.bv >>> 25) &&& 3#32).setWidth 8).toNat = r.r_info.bv.toNat / 2^25 % 4
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      show (3#32).toNat = 2^2 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨i,run,vi⟩ := length
  unfold bald_macho_types.RelocationInfo.field_width bald_macho_types.RelocationInfo.width bald_macho_types.FieldWidth.bytes width
  rw [run,← vi]
  have small : i.val < 4 := by omega
  have bits : 32 ≤ UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq
    change 32 ≤ System.Platform.numBits
    omega
  have shifted : ∃ n, (1#usize <<< i : Result Std.Usize) = ok n ∧ Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 i) = n ∧ n.val = 2^i.val := by
    refine ⟨⟨(1#usize : Std.Usize).bv <<< i.val⟩,?_,?_,?_⟩
    · change UScalar.shiftLeft_UScalar 1#usize i = _
      simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,show i.val < UScalarTy.Usize.numBits by omega,ite_true]
      rfl
    · apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change (1#usize : Std.Usize).bv.shiftLeft _ = _
      have : (UScalar.cast .U32 i).val % UScalarTy.Usize.numBits = i.val := by
        have : (UScalar.cast .U32 i).val = i.val := by
          rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      exact congrArg _ this
    · change ((1#usize : Std.Usize).bv <<< i.val).toNat = _
      have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
      rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨n,shift,wrap,vn⟩ := shifted
  refine ⟨n,?_,vn⟩
  simp only [bind_ok,shift,wrap,lift]

theorem offset_is (r : Info) (low : 0 ≤ r.r_address.val) :
    (IScalar.hcast .Usize r.r_address).val = offset r ∧ (IScalar.hcast .U64 r.r_address).val = offset r := by
  have small : r.r_address.val < 2^31 := r.r_address.bv.toInt_lt
  have room : (2:Int)^32 ≤ 2^UScalarTy.Usize.numBits := by
    have := System.Platform.numBits_eq
    change (2:Int)^32 ≤ 2^System.Platform.numBits
    rcases this with h | h <;> rw [h]; decide
  unfold offset
  rw [IScalar.hcast_val_eq,IScalar.hcast_val_eq,Int.emod_eq_of_lt low (by omega),Int.emod_eq_of_lt low (by change _ < (2:Int)^64; omega)]
  exact ⟨rfl,rfl⟩

/-- Where Bald sees the field of a record. -/
theorem placed_is (place : section.Place) (r : Info) (a : Std.I64) (low : 0 ≤ r.r_address.val) (fits : place.output.val + offset r < 2^64) :
    ∃ f, section.Place.fixup place r a = ok f ∧ f.kind.val = code r ∧ f.width.val = width r ∧ f.at.val = offset r ∧ f.addend = a ∧
      f.place.val = place.output.val + offset r ∧ f.input.val = (place.input.val + offset r) % 2^64 := by
  obtain ⟨k,kind,vk⟩ := type_is r
  obtain ⟨n,wide,vn⟩ := width_is r
  obtain ⟨here,there⟩ := offset_is r low
  obtain ⟨z,sum,sum',vz⟩ := Straight.plus64 place.output (IScalar.hcast .U64 r.r_address) (by
    have : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,U64.numBits]
    rw [there,this]; exact Nat.le_sub_one_of_lt fits)
  refine ⟨_,by simp only [section.Place.fixup,kind,wide,bind_ok,lift,sum,sum']; rfl,vk,vn,here,rfl,by rw [vz,there],?_⟩
  change (core.num.U64.wrapping_add place.input (IScalar.hcast .U64 r.r_address)).val = _
  rw [show (core.num.U64.wrapping_add place.input (IScalar.hcast .U64 r.r_address)).val =
    (place.input.val + (IScalar.hcast .U64 r.r_address).val) % 2^64 from by
      have := UScalar.wrapping_add_val_eq place.input (IScalar.hcast .U64 r.r_address)
      rwa [UScalar.size_def] at this,there]

/-! ### Items -/

/-- A field that the reader accepts has four or eight bytes, and a signed pointer eight. -/
theorem legal_sizes {c : Context} {f : Fixup} {pcrel : Bool} {target : MachoLink.Target}
    (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true) : 4 ≤ f.width.val ∧ (f.kind.val = 11 → f.width.val = 8) := by
  unfold MachoLink.Reloc.legal at legal
  change (match MachoLink.Reloc.shape c.arch f.kind.val with
    | none => false
    | some s => pcrel == s.pcrel && s.widths.contains f.width.val && _) = true at legal
  split at legal
  · cases legal
  · rename_i s shape
    simp only [Bool.and_eq_true] at legal
    have mem := legal.1.2
    unfold MachoLink.Reloc.shape at shape
    split at shape <;> first
      | (cases shape; simp at mem; constructor <;> omega)
      | cases shape

variable {N E L T : Type}

/-- The answers of Bald's tables about one relocation, and what the claim wants of it. `via` is where a call goes. -/
inductive Item (arm : Bool) (find : Names N E) (asks : section.Link L N E) (link : L) (sites : section.Sites T N E) (place : section.Place)
    (Kept : T → Prop) (Noted : Prop) (data : Slice Std.U8) (x : PairedRelocation) : Want → Prop
  /-- An instruction or a pointer on its own. `find'` is `find`, except for a call of a selector's stub. -/
  | arm {via : Int → Int} {a : Std.I64} {f : Fixup} {names : N} {c : Context} {s : Site} {pcrel : Bool} {target : MachoLink.Target} {find' : Names N E}
      (is : arm = true) (arch : c.arch ≠ .x64) (alone : x.pairing = .Single) (added : PairedRelocation.addend x = ok a)
      (placed : section.Place.fixup place x.reloc a = ok f) (checks : ∃ r, asks.check link x.reloc = ok r)
      (site : ∀ v, Kept v → ∃ v', sites.site v x.reloc = ok (names,v') ∧ Kept v') (refuses : Refuses asks link Noted x.reloc (some f.place))
      (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true) (room : f.at.val + f.width.val ≤ data.val.length)
      (asked : ∀ now v, arm64.apply find sites now f names x.index v = arm64.apply find' sites now f names x.index v)
      (known : Arm find' names c s f pcrel data target) (routes : f.kind.val = 2 → Routes sites Kept via x.index f.place) :
      Item arm find asks link sites place Kept Noted data x (Wanted via c s (fixup f pcrel target))
  | x64 {f : Fixup} {names : N} {c : Context} {s : Site} {pcrel : Bool} {target : MachoLink.Target} {find' : Names N E}
      (is : arm = false) (arch : c.arch = .x64) (alone : x.pairing = .Single)
      (placed : section.Place.fixup place x.reloc 0#i64 = ok f) (checks : ∃ r, asks.check link x.reloc = ok r)
      (site : ∀ v, Kept v → ∃ v', sites.site v x.reloc = ok (names,v') ∧ Kept v') (refuses : Refuses asks link Noted x.reloc (some f.place))
      (legal : MachoLink.Reloc.legal c.arch (fixup f pcrel target) = true) (room : f.at.val + f.width.val ≤ data.val.length)
      (asked : ∀ now, Fresh c (fixup f pcrel target) now data → x86_64.apply find now f names = x86_64.apply find' now f names)
      (known : X64 find' names c s f pcrel data target) :
      Item arm find asks link sites place Kept Noted data x (Wanted id c s (fixup f pcrel target))
  /-- A difference to a symbol. -/
  | apart {a : Std.I64} {m : Info} {names : N} {c : Context} {s : Site} {i : Nat} {from_ : MachoLink.Target} {ends : difference.Ends}
      {behind : Std.I128} {other : Int → Option Int} {p n : Std.Usize} (paired : x.pairing = .Subtrahend (some m))
      (added : (if arm then PairedRelocation.addend x else ok 0#i64) = ok a) (at_ : lift (IScalar.hcast .Usize x.reloc.r_address) = ok p)
      (wide : bald_macho_types.RelocationInfo.field_width x.reloc = ok n) (names_ : asks.second link m = ok names)
      (refuses : Refuses asks link Noted x.reloc none) (known_ : asks.ends link x.reloc m = ok (.Ok (ends,behind)))
      (legal : MachoLink.Reloc.legal c.arch (MachoRelocDifference.pair p.val n.val from_ (.symbol i) a.val) = true)
      (room : p.val + n.val ≤ data.val.length) (from_is : MachoRelocDifference.Subtrahend c from_ ends.from ends.from_input)
      (to_is : MachoRelocDifference.Minuend find names c i behind.val other ends.to)
      (near : ∀ h : Std.I64, h.val = MachoRelocDifference.held data p.val n.val →
        -2 ^ 63 ≤ MachoRelocDifference.sum h a ends ∧ MachoRelocDifference.sum h a ends + behind.val < 2 ^ 63) (back : 0 ≤ behind.val) :
      Item arm find asks link sites place Kept Noted data x (Wanted id c s (MachoRelocDifference.pair p.val n.val from_ (.symbol i) a.val))
  /-- A difference to a place in a section. -/
  | within {a : Std.I64} {m : Info} {names : N} {c : Context} {s : Site} {i : Nat} {base : Std.U64} {from_ : MachoLink.Target}
      {ends : difference.Ends} {behind : Std.I128} {p n : Std.Usize} (paired : x.pairing = .Subtrahend (some m))
      (added : (if arm then PairedRelocation.addend x else ok 0#i64) = ok a) (at_ : lift (IScalar.hcast .Usize x.reloc.r_address) = ok p)
      (wide : bald_macho_types.RelocationInfo.field_width x.reloc = ok n) (names_ : asks.second link m = ok names)
      (refuses : Refuses asks link Noted x.reloc none) (known_ : asks.ends link x.reloc m = ok (.Ok (ends,behind)))
      (legal : MachoLink.Reloc.legal c.arch (MachoRelocDifference.pair p.val n.val from_ (.section_ i) a.val) = true)
      (room : p.val + n.val ≤ data.val.length) (from_is : MachoRelocDifference.Subtrahend c from_ ends.from ends.from_input)
      (to_is : Section find names c i base) (run : find.address names = ok (.Ok ends.to)) :
      Item arm find asks link sites place Kept Noted data x (Wanted id c s (MachoRelocDifference.pair p.val n.val from_ (.section_ i) a.val))

variable {arm : Bool} {find : Names N E} {asks : section.Link L N E} {link : L} {sites : section.Sites T N E}
  {place : section.Place} {Kept : T → Prop} {Noted : Prop} {data : Slice Std.U8} {x : PairedRelocation} {w : Want}

theorem Item.meets (h : Item arm find asks link sites place Kept Noted data x w) :
    Meets (one arm find asks link sites place) Kept Noted data x w := by
  have span {p n : Nat} {c : Context} {s : Site} {from_ target : MachoLink.Target} {a : Int} (j : Nat) (h : Span p n j) :
      (Wanted id c s (MachoRelocDifference.pair p n from_ target a)).touches j := ⟨Nat.le_trans h.1 (Nat.le_add_right _ _),h.2⟩
  cases h with
  | @arm via a f names c s pcrel target find' is arch alone added placed checks site refuses legal room asked known routes =>
    subst is
    obtain ⟨four,eight⟩ := legal_sizes legal
    refine single_meets alone added placed checks site refuses (fun j own => ?_) eight four fun now v kept size fresh => ?_
    · refine ⟨?_,own.2⟩
      have := own.1
      simp only [Bool.not_true,Bool.false_eq_true,false_and,ite_false] at this
      change f.at.val ≤ _; omega
    · unfold filled
      rw [ite_eq_left rfl,asked]
      obtain ⟨y,next,v',run,kept',lost | does⟩ := arm_goes arch legal room known routes now v kept ⟨size,fresh⟩
      · obtain ⟨_,_,e,_,_,is_⟩ := lost
        exact ⟨y,next,v',run,kept',.inl ⟨_,is_⟩⟩
      · exact ⟨y,next,v',run,kept',.inr does⟩
  | @x64 f names c s pcrel target find' is arch alone placed checks site refuses legal room asked known =>
    subst is
    obtain ⟨four,eight⟩ := legal_sizes legal
    have none_ : f.addend.val = 0 := by
      have : Every (fun f : Fixup => f.addend = 0#i64) (section.Place.fixup place x.reloc 0#i64) := by
        unfold section.Place.fixup
        repeat refine Every.bind fun _ _ => ?_
        exact .ok rfl
      rw [this f placed]; rfl
    refine single_meets alone (by rfl) placed checks site refuses (fun j own => ?_) eight four fun now v kept size fresh => ?_
    · refine ⟨?_,own.2⟩
      rw [arch]
      change f.at.val ≤ j+(if MachoLink.Arch.x64 = .x64 ∧ (f.kind.val = 3 ∨ f.kind.val = 9) then 3 else 0)
      simpa using own.1
    · obtain ⟨y,next,run,does⟩ := x64_goes arch none_ legal room known now ⟨size,fresh⟩
      refine ⟨y,next,v,?_,kept,.inr does⟩
      unfold filled
      simp only [Bool.false_eq_true,ite_false,asked now ⟨size,fresh⟩,run,bind_ok,uncurry]
  | @apart a m names c s i from_ ends behind other p n paired added at_ wide names_ refuses known_ legal room from_is to_is near back =>
    refine pair_meets paired added at_ wide names_ refuses span (.inr ⟨_,_,known_,fun now size fresh => ?_⟩)
    have whole : word now.val p.val n.val = word data.val p.val n.val := (show Fresh c _ now data from ⟨size,fresh⟩).word (Nat.le_refl _)
    have held : MachoRelocDifference.held now p.val n.val = MachoRelocDifference.held data p.val n.val := by
      unfold MachoRelocDifference.held; rw [whole]
    change ∃ y next, _ ∧ Does now next y (applyVia id c s _ (bytes now.val))
    rw [applyVia_id]
    rw [← held] at near
    exact MachoRelocDifference.difference_symbol legal (by rw [size]; exact room) from_is to_is near back
  | @within a m names c s i base from_ ends behind p n paired added at_ wide names_ refuses known_ legal room from_is to_is run =>
    refine pair_meets paired added at_ wide names_ refuses span (.inr ⟨_,_,known_,fun now size fresh => ?_⟩)
    change ∃ y next, _ ∧ Does now next y (applyVia id c s _ (bytes now.val))
    rw [applyVia_id]
    exact MachoRelocDifference.difference_section legal (by rw [size]; exact room) from_is to_is run

/-- **The relocations of a section.** `items` are the entries of its table, and `wants` what the claim wants of the fields, which share no
byte. Bald reports an error, or leaves the bytes that the claim computes from those of the object file, except in the pointers that dyld
fills in. These hold their addresses, if they are of this image. -/
theorem table_is {I : Type} {it : core.iter.traits.iterator.Iterator I PairedRelocation} {i : I} {items : List PairedRelocation}
    {wants : List Want} {v : T} (reads : IteratorStream.Reads it.next i items)
    (each : List.Forall₂ (Item arm find asks link sites place Kept Noted data) (items.filter fun x => !second x) wants)
    (apart : wants.Pairwise Apart) (kept : Kept v) :
    Unreached Noted (section.apply arm find asks sites it data link v i place) ∨
    ∃ r after v', section.apply arm find asks sites it data link v i place = ok (r,after,v') ∧ Kept v' ∧
      (r = .Ok () → ¬Noted → Done (bytes data.val) wants (bytes after.val)) :=
  relocates reads (each.imp fun _ _ h => h.meets) apart kept

#print axioms placed_is
#print axioms table_is

end MachoRelocTable
