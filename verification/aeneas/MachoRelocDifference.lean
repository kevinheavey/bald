import MachoRelocX64

/-! Differences: a SUBTRACTOR and the UNSIGNED after it, on either architecture. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open MachoLink.Reloc (Context Site Resolved Reach Rule Form rule)
namespace MachoRelocDifference
open MachoRelocBytes MachoRelocNames MachoRelocPointer
open MachoRelocX64 (Exact)
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

variable {N E L : Type} {find : Names N E} {names : N} {asks : section.Link L N E} {link : L} {one two : bald_macho_types.RelocationInfo}

/-- Bald's answers about the first end, symbol `i`, which is at `address`. `asks` says where an offset from it leads in this difference. -/
structure Minuend (find : Names N E) (names : N) (asks : section.Link L N E) (link : L) (one two : bald_macho_types.RelocationInfo) (c : Context) (i : Nat)
    (address : Std.U64) : Prop where
  plain : find.section names = ok none
  known : ∃ d, c.symbol i = some d ∧ d.descriptor = false ∧ (d.home = .image address.val ∨ d.home = .constant address.val ∧ ∀ a, c.apart i a = none)
  apart : ∀ a : Std.I64, a ≠ 0#i64 → ∃ o, asks.apart link one two a = ok o ∧ (∀ v ∈ o, -2^65 ≤ v.val ∧ v.val < 2^65) ∧
    (o.map (·.val)).getD (address.val+a.val) = c.offset i address.val a.val
  start : c.apart i 0 = none

/-- The second end is at `from_`, and its section, if it names one, is at `input` in the object file. -/
def Subtrahend (c : Context) (from_ : MachoLink.Target) (address input : Std.U64) : Prop :=
  match from_ with
  | .symbol j => input = 0#u64 ∧ c.place (.symbol j) 0 = .ok address.val
  | .section_ j => c.start j = input.val ∧ c.place (.section_ j) (c.start j) = .ok address.val

theorem apart_is {c : Context} {i : Nat} {address : Std.U64} (to_ : Minuend find names asks link one two c i address) (a : Std.I128)
    (fits : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63) :
    ∃ o, difference.apart asks link one two a = ok o ∧ (∀ v ∈ o, -2^65 ≤ v.val ∧ v.val < 2^65) ∧
      (o.map (·.val)).getD (address.val+a.val) = c.offset i address.val a.val := by
  have lo : (core.convert.num.FromI128I64.from core.num.I64.MIN).val = -9223372036854775808 := by decide
  have hi : (core.convert.num.FromI128I64.from core.num.I64.MAX).val = 9223372036854775807 := by decide
  have below : ¬a < core.convert.num.FromI128I64.from core.num.I64.MIN := by
    intro h; have : a.val < _ := h; rw [lo] at this; omega
  have above : ¬a > core.convert.num.FromI128I64.from core.num.I64.MAX := by
    intro h; have : _ < a.val := h; rw [hi] at this; omega
  by_cases zero : a = 0#i128
  · subst zero
    refine ⟨none,by simp only [difference.apart,ite_true],by simp,?_⟩
    rw [Context.offset,show (0#i128 : Std.I128).val = 0 from rfl,to_.start]; rfl
  · have cut : (IScalar.cast .I64 a).val = a.val := by
      change (a.bv.signExtend 64).toInt = a.bv.toInt
      have fits : -2 ^ 63 ≤ a.bv.toInt ∧ a.bv.toInt < 2 ^ 63 := fits
      rw [BitVec.toInt_signExtend,Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
    obtain ⟨o,found,near,is⟩ := to_.apart (IScalar.cast .I64 a) (fun h => zero (IScalar.eq_of_val_eq (by
      have := congrArg IScalar.val h; rw [cut] at this; exact this)))
    rw [cut] at is
    exact ⟨o,by simp only [difference.apart,zero,below,above,ite_false,lift,bind_ok,found],near,is⟩

/-- The sum of the field, the ADDEND and the second end's address in the object file. -/
def sum (stored explicit : Std.I64) (ends : difference.Ends) : Int := stored.val + explicit.val + ends.from_input.val

private theorem ranges (a : Std.I64) (u : Std.U64) : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 ∧ 0 ≤ (u.val : Int) ∧ (u.val : Int) < 2 ^ 64 := by
  exact ⟨a.bv.le_toInt,a.bv.toInt_lt,Int.natCast_nonneg _,small64 u⟩

/-- The claim's difference. -/
theorem ends_symbol {c : Context} {i : Nat} {ends : difference.Ends} (to_ : Minuend find names asks link one two c i ends.to) (stored explicit : Std.I64)
    (near : -2 ^ 63 ≤ sum stored explicit ends ∧ sum stored explicit ends < 2 ^ 63) :
    ∃ y, difference.value find asks stored link one two ends explicit names = ok y ∧
      Exact y (c.place (.symbol i) (sum stored explicit ends) >>= fun t => .ok (t - ends.from.val)) := by
  obtain ⟨d,known,ordinary,home⟩ := to_.known
  obtain ⟨vt,_,_⟩ := WideInts.nat64 ends.to
  obtain ⟨vf,_,_⟩ := WideInts.nat64 ends.from
  obtain ⟨vi,_,_⟩ := WideInts.nat64 ends.from_input
  obtain ⟨a1,a2,_,_⟩ := ranges stored ends.to
  obtain ⟨a3,a4,_,_⟩ := ranges explicit ends.to
  obtain ⟨x,p1,p1',vx⟩ := WideInts.plus (core.convert.num.FromI128I64.from stored) (core.convert.num.FromI128I64.from explicit)
    (a := stored.val) (b := explicit.val) (by simp) (by simp) (by omega)
  obtain ⟨a,p2,p2',va⟩ := WideInts.plus x _ vx vi (by omega)
  change a.val = sum stored explicit ends at va
  obtain ⟨o,found,low,is⟩ := apart_is to_ a (va ▸ near)
  rw [va] at is
  have placed : c.place (.symbol i) (sum stored explicit ends) = .ok (c.offset i ends.to.val (sum stored explicit ends)) := by
    rcases home with home | ⟨home,none_⟩
    · simp only [Context.place,known,ordinary,home]; rfl
    · simp only [Context.place,Context.offset,known,ordinary,home,none_]; rfl
  rw [placed,← is]
  obtain ⟨m,p3,p3',vm⟩ := WideInts.plus _ a vt va (by omega)
  cases o with
  | none =>
    obtain ⟨n,p4,p4',vn⟩ := WideInts.minus m _ vm vf (by omega)
    refine ⟨_,by follow [difference.value,p1,p1',p2,p2',to_.plain,found,p3,p3',core.option.Option.unwrap_or,p4,p4'],⟨n,rfl,?_⟩,?_⟩ <;>
      simp only [Option.map_none,Option.getD_none] <;> omega
  | some t =>
    have := low t rfl
    obtain ⟨n,p4,p4',vn⟩ := WideInts.minus t _ rfl vf (by omega)
    refine ⟨_,by follow [difference.value,p1,p1',p2,p2',to_.plain,found,p3,p3',core.option.Option.unwrap_or,p4,p4'],⟨n,rfl,?_⟩,?_⟩ <;>
      simp only [Option.map_some,Option.getD_some] <;> omega

/-- A first end in a section, whose address in the object file is in the field. -/
theorem ends_section {c : Context} {i : Nat} {base : Std.U64} {ends : difference.Ends} (sec : Section find names c i base)
    (run : find.address names = ok (.Ok ends.to)) (stored explicit : Std.I64) :
    ∃ y, difference.value find asks stored link one two ends explicit names = ok y ∧
      Exact y (c.place (.section_ i) (sum stored explicit ends) >>= fun t => .ok (t - ends.from.val)) := by
  obtain ⟨vt,_,_⟩ := WideInts.nat64 ends.to
  obtain ⟨vf,_,_⟩ := WideInts.nat64 ends.from
  obtain ⟨vi,_,_⟩ := WideInts.nat64 ends.from_input
  obtain ⟨vb,_,_⟩ := WideInts.nat64 base
  obtain ⟨a1,a2,_,_⟩ := ranges stored ends.to
  obtain ⟨a3,a4,_,_⟩ := ranges explicit ends.to
  obtain ⟨x,p1,p1',vx⟩ := WideInts.plus (core.convert.num.FromI128I64.from stored) (core.convert.num.FromI128I64.from explicit)
    (a := stored.val) (b := explicit.val) (by simp) (by simp) (by omega)
  obtain ⟨a,p2,p2',va⟩ := WideInts.plus x _ vx vi (by omega)
  change a.val = sum stored explicit ends at va
  have wide : -2 ^ 65 ≤ sum stored explicit ends ∧ sum stored explicit ends < 2 ^ 66 := by unfold sum; omega
  rcases sec.place with ⟨u,run',_,all⟩ | ⟨⟨e,no⟩,_⟩
  · cases once run run'
    obtain ⟨y,asked,is⟩ := all a
    rw [va] at is
    cases there : c.inside i (sum stored explicit ends) with
    | none =>
      rw [there] at is
      obtain ⟨e,rfl⟩ := is
      refine ⟨_,by follow [difference.value,p1,p1',p2,p2',sec.named,asked],?_⟩
      simp only [Context.place,there]
      exact (⟨_,rfl⟩ : ∃ e, core.result.Result.Err _ = .Err e)
    | some b =>
      rw [there] at is
      obtain ⟨rfl,at_⟩ := is
      obtain ⟨m,p3,p3',vm⟩ := WideInts.plus _ a vt va (by omega)
      obtain ⟨n,p4,p4',vn⟩ := WideInts.minus m _ vm vb (by omega)
      obtain ⟨q,p5,p5',vq⟩ := WideInts.minus n _ vn vf (by omega)
      refine ⟨_,by follow [difference.value,p1,p1',p2,p2',sec.named,asked,p3,p3',p4,p4',p5,p5'],?_⟩
      simp only [Context.place,there]
      exact ⟨⟨q,rfl,by omega⟩,by omega,by omega⟩
  · cases once run no

/-! ### The field -/

/-- What the field holds in the object file. -/
def held (out : Slice Std.U8) (p w : Nat) : Int := (BitVec.ofNat (8 * w) (word out.val p w)).toInt

/-- A difference that must fit four signed bytes, or any modulo 2^64. -/
def taken (w : Nat) (v : Int) : CoreLink.Result Nat :=
  if w = 8 ∨ MachoLink.Reloc.fits 32 v = true then .ok (BitVec.ofInt (8 * w) v).toNat else .error ""

theorem store_is (out : Slice Std.U8) {p w : Std.Usize} (at_ : lift (IScalar.hcast .Usize one.r_address) = ok p)
    (wide : bald_macho_types.RelocationInfo.field_width one = ok w) (ends : difference.Ends) (explicit : Std.I64)
    (width : w.val = 4 ∨ w.val = 8) (room : p.val + w.val ≤ out.val.length) (goal : CoreLink.Result Int)
    (value : ∀ a : Std.I64, a.val = held out p.val w.val →
      ∃ y, difference.value find asks a link one two ends explicit names = ok y ∧ Exact y goal) :
    ∃ x after, difference.store find asks out link one two ends explicit names = ok (x,after) ∧
      Fills out after x p.val w.val (goal >>= taken w.val) := by
  replace at_ : IScalar.hcast .Usize one.r_address = p := by simpa [lift] using at_
  rcases width with v | v
  · have four : w = 4#usize := UScalar.eq_of_val_eq v
    subst four
    obtain ⟨a,back,run,old,same,put⟩ := inside E 4#usize (n := 4) rfl out p room
    obtain ⟨y,asked,is⟩ := value (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a))
      (by rw [show (core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)).val = (core.num.I32.from_le_bytes a).val by simp,fromI32,old]; rfl)
    have no : ¬(4#usize : Std.Usize) = 8#usize := by decide
    have yes : ((4#usize : Std.Usize) != 4#usize) = false := by decide
    cases goal with
    | error _ =>
      obtain ⟨e,rfl⟩ := is
      exact ⟨_,_,by follow [difference.store,at_,wide,no,yes,run,asked],_,rfl⟩
    | ok t =>
      obtain ⟨⟨d,rfl,vd⟩,_,_⟩ := is
      obtain ⟨n,made,fine⟩ := MachoRelocWords.signed32_is (E := E) d
      rw [vd] at fine
      change ∃ x after, _ ∧ Fills out after x p.val 4 (taken 4 t)
      unfold taken
      cases fits : MachoLink.Reloc.fits 32 t with
      | false =>
        rw [fits] at fine
        obtain ⟨e,rfl⟩ := fine
        exact ⟨_,_,by follow [difference.store,at_,wide,no,yes,run,asked,made],_,rfl⟩
      | true =>
        rw [fits] at fine
        obtain ⟨m,rfl,vm⟩ := fine
        refine ⟨_,_,by follow [difference.store,at_,wide,no,yes,run,asked,made],rfl,room,?_⟩
        have := put (core.num.U32.to_le_bytes m)
        rw [LeFields.value32] at this
        exact (show m.val = _ from vm) ▸ this
  · have eight : w = 8#usize := UScalar.eq_of_val_eq v
    subst eight
    obtain ⟨a,back,run,old,same,put⟩ := inside E 8#usize (n := 8) rfl out p room
    obtain ⟨y,asked,is⟩ := value (core.num.I64.from_le_bytes a) (by rw [fromI64,old]; rfl)
    cases goal with
    | error _ =>
      obtain ⟨e,rfl⟩ := is
      exact ⟨_,_,by follow [difference.store,at_,wide,run,asked],_,rfl⟩
    | ok t =>
      obtain ⟨⟨d,rfl,vd⟩,_,_⟩ := is
      refine ⟨_,_,by follow [difference.store,at_,wide,run,asked],rfl,room,?_⟩
      have := put (core.num.U64.to_le_bytes (IScalar.hcast .U64 d))
      rwa [LeFields.value64,cut64,vd] at this

/-- The fixup of a SUBTRACTOR and an UNSIGNED. -/
def pair (p w : Nat) (from_ target : MachoLink.Target) (explicit : Int) : MachoLink.Fixup :=
  ⟨p,⟨0,w,false,some from_⟩,target,explicit⟩

theorem follows {c : Context} {s : Site} {out : Slice Std.U8} {p w : Std.Usize} {ends : difference.Ends} {explicit : Std.I64}
    {from_ target : MachoLink.Target}
    (at_ : lift (IScalar.hcast .Usize one.r_address) = ok p) (wide : bald_macho_types.RelocationInfo.field_width one = ok w)
    (legal : MachoLink.Reloc.legal c.arch (pair p.val w.val from_ target explicit.val) = true)
    (room : p.val + w.val ≤ out.val.length) (second : Subtrahend c from_ ends.from ends.from_input)
    (value : ∀ a : Std.I64, a.val = held out p.val w.val → ∃ y, difference.value find asks a link one two ends explicit names = ok y ∧
      Exact y (c.place target (sum a explicit ends) >>= fun t => .ok (t - ends.from.val))) :
    ∃ x after, difference.store find asks out link one two ends explicit names = ok (x,after) ∧
      Does out after x (MachoLink.Reloc.apply c s (pair p.val w.val from_ target explicit.val) (bytes out.val)) := by
  have width : w.val = 4 ∨ w.val = 8 := by
    have legal := legal
    unfold MachoLink.Reloc.legal at legal
    change (match MachoLink.Reloc.shape c.arch 0 with
      | none => false
      | some s => false == s.pcrel && s.widths.contains w.val && _) = true at legal
    cases arch : c.arch <;> rw [arch] at legal <;> simp_all [MachoLink.Reloc.shape]
  have table : rule c.arch (pair p.val w.val from_ target explicit.val).kind = some ⟨.address,.number w.val,false⟩ := by
    cases arch : c.arch <;> rfl
  obtain ⟨x,after,run,fills⟩ := store_is out at_ wide ends explicit width room _ (fun a va => by
    have := value a va
    have e : sum a explicit ends = held out p.val w.val + explicit.val + ends.from_input.val := by unfold sum; rw [va]
    rwa [e] at this)
  refine ⟨x,after,run,?_⟩
  have total : MachoLink.Reloc.implicit c.arch 0 (.number w.val) (word out.val p.val w.val) = held out p.val w.val := by
    unfold MachoLink.Reloc.implicit held
    simp
  have expected : MachoLink.Reloc.apply c s (pair p.val w.val from_ target explicit.val) (bytes out.val) =
      (c.place target (held out p.val w.val + explicit.val + ends.from_input.val) >>= fun t =>
        MachoLink.Reloc.emit c s (pair p.val w.val from_ target explicit.val) (bytes out.val) (word out.val p.val w.val)
          (.number w.val) (.constant (t - ends.from.val))) := by
    have apart : c.difference target from_ (held out p.val w.val + explicit.val) =
        (c.place target (held out p.val w.val + explicit.val + ends.from_input.val) >>= fun t => .ok (t - ends.from.val)) := by
      unfold Context.difference
      cases from_ with
      | symbol j =>
        obtain ⟨zero,at_⟩ := second
        have zero : (ends.from_input.val : Int) = 0 := by rw [zero]; rfl
        simp only [zero,at_]; rfl
      | section_ j =>
        obtain ⟨base,at_⟩ := second
        rw [base] at at_
        simp only [base,at_]; rfl
    unfold MachoLink.Reloc.apply
    rw [legal]
    change (CoreLink.field (bytes out.val) p.val w.val >>= _) = _
    rw [read room]
    change (MachoLink.Reloc.aim c s (pair p.val w.val from_ target explicit.val) (word out.val p.val w.val) >>= _) = _
    unfold MachoLink.Reloc.aim
    rw [table]
    change ((c.difference target from_ (MachoLink.Reloc.implicit c.arch 0 (.number w.val) (word out.val p.val w.val) + explicit.val) >>= _) >>= _) = _
    rw [total,apart]
    cases c.place target (held out p.val w.val + explicit.val + ends.from_input.val) with
    | error _ => rfl
    | ok t =>
      change (CoreLink.require (w.val == w.val) _ >>= _) = _
      rw [beq_self_eq_true]; rfl
  rw [expected]
  cases placed : c.place target (held out p.val w.val + explicit.val + ends.from_input.val) with
  | error _ => rw [placed] at fills; exact fills
  | ok t =>
    rw [placed] at fills
    change Fills out after x p.val w.val (taken w.val (t - ends.from.val)) at fills
    have plain : (c.arch == .arm64e && (0 : Nat) == 11) = false := by simp
    change Does out after x (do
      CoreLink.require (!(c.arch == .arm64e && (0 : Nat) == 11)) "only an address can be signed"
      CoreLink.require (false || (Form.number w.val == .number 8) || MachoLink.Reloc.fits 32 (t - ends.from.val)) "difference does not fit its field"
      MachoLink.Reloc.store c s (pair p.val w.val from_ target explicit.val) (bytes out.val) (.number w.val) (word out.val p.val w.val) (t - ends.from.val) false)
    have same : MachoLink.Reloc.store c s (pair p.val w.val from_ target explicit.val) (bytes out.val) (.number w.val) (word out.val p.val w.val) (t - ends.from.val) false =
      ((Form.number w.val).write (word out.val p.val w.val) s.address (t - ends.from.val) >>= fun n => .ok (.store [⟨p.val,w.val,n⟩])) := rfl
    rw [plain,same]
    unfold taken at fills
    have eights : (Form.number w.val == .number 8) = decide (w.val = 8) := by
      by_cases h : w.val = 8 <;> simp [h]
    rw [eights]
    by_cases fits : w.val = 8 ∨ MachoLink.Reloc.fits 32 (t - ends.from.val) = true
    · rw [ite_eq_left fits] at fills
      obtain ⟨done,_,put⟩ := fills
      have test : (false || decide (w.val = 8) || MachoLink.Reloc.fits 32 (t - ends.from.val)) = true := by simpa using fits
      have holds : MachoLink.Reloc.numberFits w.val (t - ends.from.val) = true := by
        rcases fits with h | h
        · rw [h]; rfl
        · rcases width with v | v
          · rw [v]; simp [MachoLink.Reloc.numberFits,MachoLink.Reloc.fits] at h ⊢; omega
          · rw [v]; rfl
      rw [test]
      simp only [Form.write,holds]
      exact ⟨done,(stores_one _ _ _ _).trans put⟩
    · rw [ite_eq_right fits] at fills
      have test : (false || decide (w.val = 8) || MachoLink.Reloc.fits 32 (t - ends.from.val)) = false := by simpa using fits
      rw [test]
      exact fills

/-- The difference from a symbol or a section to a symbol. -/
theorem difference_symbol {c : Context} {s : Site} {i : Nat} {out : Slice Std.U8} {p w : Std.Usize} {ends : difference.Ends}
    {explicit : Std.I64} {from_ : MachoLink.Target}
    (at_ : lift (IScalar.hcast .Usize one.r_address) = ok p) (wide : bald_macho_types.RelocationInfo.field_width one = ok w)
    (legal : MachoLink.Reloc.legal c.arch (pair p.val w.val from_ (.symbol i) explicit.val) = true)
    (room : p.val + w.val ≤ out.val.length) (second : Subtrahend c from_ ends.from ends.from_input)
    (first : Minuend find names asks link one two c i ends.to)
    (near : ∀ a : Std.I64, a.val = held out p.val w.val → -2 ^ 63 ≤ sum a explicit ends ∧ sum a explicit ends < 2 ^ 63) :
    ∃ x after, difference.store find asks out link one two ends explicit names = ok (x,after) ∧
      Does out after x (MachoLink.Reloc.apply c s (pair p.val w.val from_ (.symbol i) explicit.val) (bytes out.val)) :=
  follows at_ wide legal room second fun a va => ends_symbol first a explicit (near a va)

/-- The same to a place in a section. -/
theorem difference_section {c : Context} {s : Site} {i : Nat} {base : Std.U64} {out : Slice Std.U8} {p w : Std.Usize}
    {ends : difference.Ends} {explicit : Std.I64} {from_ : MachoLink.Target}
    (at_ : lift (IScalar.hcast .Usize one.r_address) = ok p) (wide : bald_macho_types.RelocationInfo.field_width one = ok w)
    (legal : MachoLink.Reloc.legal c.arch (pair p.val w.val from_ (.section_ i) explicit.val) = true)
    (room : p.val + w.val ≤ out.val.length) (second : Subtrahend c from_ ends.from ends.from_input)
    (first : Section find names c i base) (run : find.address names = ok (.Ok ends.to)) :
    ∃ x after, difference.store find asks out link one two ends explicit names = ok (x,after) ∧
      Does out after x (MachoLink.Reloc.apply c s (pair p.val w.val from_ (.section_ i) explicit.val) (bytes out.val)) :=
  follows at_ wide legal room second fun a _ => ends_section first run a explicit

#print axioms ends_symbol
#print axioms difference_symbol
#print axioms difference_section

end MachoRelocDifference
