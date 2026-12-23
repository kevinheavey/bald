import PeRelocApply

/-! The 8-bit, 16-bit and 32-bit types that GNU tools add to COFF. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocRule PeRelocApply
namespace PeRelocGnu
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

theorem fromI8 (b : Std.U8) : (core.convert.num.FromI64I8.from (UScalar.hcast .I8 b)).val = extend 8 b.val := by
  have e : (UScalar.hcast .I8 b).val = extend 8 b.val := by
    change (b.bv.setWidth 8).toInt = extend 8 b.bv.toNat
    rw [BitVec.setWidth_eq,extend_int]
  rw [← e]; simp

/-- The widths of these types. -/
def Width (n : Std.Usize) : Prop := n = 1#usize ∨ n = 2#usize ∨ n = 4#usize

theorem read_signed (file : Slice Std.U8) (p n : Std.Usize) (h : Width n) :
    if p.val + n.val ≤ file.val.length then ∃ v, gnu.read_signed file p n = ok (.Ok v) ∧
      v.val = extend (8 * n.val) (word file.val p.val n.val)
    else gnu.read_signed file p n = ok (.Err (.Outside n)) := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  by_cases start : p ≤ file.length
  swap
  · have : ¬p.val ≤ file.val.length := start
    rw [ite_eq_right (by omega)]
    follow [gnu.read_signed,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start]
  have start' : p.val ≤ file.val.length := start
  have len : (Slice.len (file.drop p)).val = file.val.length - p.val := by simp
  by_cases short : Slice.len (file.drop p) < n
  · have : (Slice.len (file.drop p)).val < n.val := short
    rw [ite_eq_right (by omega)]
    follow [gnu.read_signed,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start,short]
  have enough : ¬(Slice.len (file.drop p)).val < n.val := short
  rw [ite_eq_left (by omega)]
  have is : (file.drop p).val = file.val.drop p.val := by simp
  have at_ : ∀ (k : Std.Usize) (b : Std.U8), (file.val.drop p.val)[k.val]? = some b →
      Slice.index_usize (file.drop p) k = ok b := by
    intro k b h
    have : (file.drop p)[k]? = some b := by rw [← is] at h; exact h
    simp only [Slice.index_usize,this]
  have room : n.val ≤ (file.val.drop p.val).length := by simp; omega
  rcases h with rfl | rfl | rfl
  · match hl : file.val.drop p.val with
    | [] => rw [hl] at room; exact absurd room (by decide)
    | b0 :: rest =>
      refine ⟨core.convert.num.FromI64I8.from (UScalar.hcast .I8 b0),?_,?_⟩
      · follow [gnu.read_signed,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start,short,
          at_ 0#usize b0 (by rw [hl]; rfl)]
      · rw [fromI8,word,hl]; rfl
  · match hl : file.val.drop p.val with
    | [] => rw [hl] at room; exact absurd room (by decide)
    | [_] => rw [hl] at room; simp at room
    | b0 :: b1 :: rest =>
      refine ⟨core.convert.num.FromI64I16.from (core.num.I16.from_le_bytes (Array.make 2#usize [b0,b1])),?_,?_⟩
      · follow [gnu.read_signed,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start,short,
          at_ 0#usize b0 (by rw [hl]; rfl),at_ 1#usize b1 (by rw [hl]; rfl)]
      · rw [show ∀ x : Std.I16, (core.convert.num.FromI64I16.from x).val = x.val by intro x; simp,fromI16,word,hl]; rfl
  · match hl : file.val.drop p.val with
    | [] => rw [hl] at room; exact absurd room (by decide)
    | [_] => rw [hl] at room; simp at room
    | [_,_] => rw [hl] at room; simp at room
    | [_,_,_] => rw [hl] at room; simp at room
    | b0 :: b1 :: b2 :: b3 :: rest =>
      refine ⟨core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes (Array.make 4#usize [b0,b1,b2,b3])),?_,?_⟩
      · follow [gnu.read_signed,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,start,short,
          at_ 0#usize b0 (by rw [hl]; rfl),at_ 1#usize b1 (by rw [hl]; rfl),at_ 2#usize b2 (by rw [hl]; rfl),
          at_ 3#usize b3 (by rw [hl]; rfl)]
      · rw [show ∀ x : Std.I32, (core.convert.num.FromI64I32.from x).val = x.val by intro x; simp,fromI32,word,hl]; rfl

theorem write_low (file : Slice Std.U8) (p n : Std.Usize) (h : Width n) (v : Std.I128)
    (room : p.val + n.val ≤ file.val.length) : ∃ after, gnu.write_low file p n v = ok (.Ok (),after) ∧
      Stored file after p.val n.val (low (8 * n.val) v.val) := by
  rcases h with rfl | rfl | rfl
  · obtain ⟨a,back,run,_,_,put⟩ := inside 1#usize (n := 1) rfl file p room
    exact ⟨_,by follow [gnu.write_low,run],(put _).is ((to8 _).trans (cut8 v))⟩
  · obtain ⟨a,back,run,_,_,put⟩ := inside 2#usize (n := 2) rfl file p room
    exact ⟨_,by follow [gnu.write_low,run,show ¬(2#usize = 1#usize) by decide],(put _).is ((LeFields.value16 _).trans (cut16 v))⟩
  · obtain ⟨a,back,run,_,_,put⟩ := inside 4#usize (n := 4) rfl file p room
    exact ⟨_,by follow [gnu.write_low,run,show ¬(4#usize = 1#usize) by decide,show ¬(4#usize = 2#usize) by decide],
      (put _).is ((LeFields.value32 _).trans (cut32 v))⟩

/-- The number that the reference's formula gives for a zero addend. -/
def goal (i : RelocInput) (relative : Bool) : Int :=
  if relative then (PeRelocApply.target i).rva - (i.site_rva.val + 4) else i.image_base.val + (PeRelocApply.target i).rva

theorem distance (i : RelocInput) (relative : Bool) : ∃ v, gnu.distance i relative = ok v ∧ v.val = goal i relative ∧
    -2 ^ 70 < v.val ∧ v.val < 2 ^ 70 := by
  obtain ⟨b,b0,b1⟩ := nat64 i.image_base
  obtain ⟨s,s0,s1⟩ := nat64 i.site_rva
  obtain ⟨t,t0,t1⟩ := nat64 i.target_rva
  obtain ⟨u,u0,u1⟩ := int64 i.target_rva
  obtain ⟨z,p,p',v⟩ := plus _ _ b t (by omega)
  have whole : ∀ t' : Std.I128, (∀ f : Std.I128 → Result Std.I128, (do
        let target ← (if i.target_absolute then ok (core.convert.num.FromI128I64.from (UScalar.hcast .I64 i.target_rva)) else ok z)
        f target) = f t') → t'.val = i.image_base.val + (PeRelocApply.target i).rva → -2 ^ 65 < t'.val → t'.val < 2 ^ 66 →
      ∃ v, gnu.distance i relative = ok v ∧ v.val = goal i relative ∧ -2 ^ 70 < v.val ∧ v.val < 2 ^ 70 := by
    intro t' go vt lo hi
    cases relative with
    | false =>
      refine ⟨t',?_,by simp [goal,vt],by omega,by omega⟩
      simp only [gnu.distance,lift,bind_ok,bind_tc_ok,p,p',Bool.false_eq_true,ite_false]
      exact go ok
    | true =>
      obtain ⟨x,p1,p1',v1⟩ := minus _ _ vt b (by omega)
      obtain ⟨y,p2,p2',v2⟩ := minus _ _ v1 s (by omega)
      obtain ⟨z',p3,p3',v3⟩ := minus y 4#i128 v2 (show _ = (4 : Int) from rfl) (by omega)
      refine ⟨z',?_,by simp only [goal,ite_true]; omega,by omega,by omega⟩
      simp only [gnu.distance,lift,bind_ok,bind_tc_ok,p,p',ite_true]
      refine (go _).trans ?_
      follow [p1,p1',p2,p2',p3,p3']
  cases f : i.target_absolute with
  | true =>
    refine whole (core.convert.num.FromI128I64.from (UScalar.hcast .I64 i.target_rva)) (fun g => by simp only [f,ite_true,bind_ok,bind_tc_ok])
      ?_ (by omega) (by omega)
    simp only [PeRelocApply.target,f,ite_true,u]; omega
  | false =>
    refine whole z (fun g => by simp only [f,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]) ?_ (by omega) (by omega)
    simp [PeRelocApply.target,f,v]

theorem half (x y : Std.I128) (h : Int.tdiv x.val 2 = y.val) : x / 2#i128 = ok y := by
  have two : (2#i128).val = 2 := rfl
  obtain ⟨z,run,v⟩ := IScalar.div_spec (x := x) (y := 2#i128) (by rw [two]; decide) (by rw [two]; exact fun h => absurd h.2 (by decide))
  rw [run,IScalar.eq_of_val_eq (v.trans ((congrArg _ two).trans h))]

/-- How the reference checks a field. -/
def fit (relative wraps : Bool) : Fit := if wraps then .wrap else if relative then .signed else .bitfield

theorem fits (v : Std.I128) (n : Std.Usize) (h : Width n) (relative : Bool) :
    gnu.fits v n relative = ok ((fit relative false).holds (8 * n.val) v.val) := by
  have s1 : (1#i128 <<< 8#i32 : Result Std.I128) = ok 256#i128 := by rfl
  have s2 : (1#i128 <<< 16#i32 : Result Std.I128) = ok 65536#i128 := by rfl
  have s4 : (1#i128 <<< 32#i32 : Result Std.I128) = ok 4294967296#i128 := by rfl
  have t1 : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 8#i32) = 256#i128 := by rfl
  have t2 : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 16#i32) = 65536#i128 := by rfl
  have t4 : Std.I128.wrapping_shl 1#i128 (IScalar.hcast .U32 32#i32) = 4294967296#i128 := by rfl
  have h1 : (256#i128 / 2#i128 : Result Std.I128) = ok 128#i128 := half _ _ (by decide)
  have h2 : (65536#i128 / 2#i128 : Result Std.I128) = ok 32768#i128 := half _ _ (by decide)
  have h4 : (4294967296#i128 / 2#i128 : Result Std.I128) = ok 2147483648#i128 := half _ _ (by decide)
  have e1 : (1#usize).val = 1 := rfl
  have e2 : (2#usize).val = 2 := rfl
  have e4 : (4#usize).val = 4 := rfl
  have last : ∀ (l : Std.I128) (m : Int) (b : Bool), l.val = m → 0 < m → decide (-m ≤ v.val ∧ v.val < m) = b →
      ∃ y, -. l = ok y ∧ Std.I128.wrapping_neg l = y ∧ decide (y.val ≤ v.val ∧ v.val < l.val) = b := by
    intro l m b hl pos hb
    obtain ⟨y,neg,neg',vy⟩ := negate l (by omega)
    exact ⟨y,neg,neg',by rw [vy,hl]; exact hb⟩
  rcases h with rfl | rfl | rfl <;> cases relative
  · obtain ⟨y,neg,neg',is⟩ := last 256#i128 256 ((fit false false).holds (8 * 1) v.val) rfl (by decide) (by simp [fit,Fit.holds])
    follow [gnu.fits,e1,s1,t1,neg,neg',window,is,Bool.false_eq_true]
  · obtain ⟨y,neg,neg',is⟩ := last 128#i128 128 ((fit true false).holds (8 * 1) v.val) rfl (by decide) (by
      simp only [fit,Fit.holds,Bool.false_eq_true,ite_false,ite_true,decide_eq_decide]; omega)
    follow [gnu.fits,e1,s1,t1,h1,neg,neg',window,is]
  · obtain ⟨y,neg,neg',is⟩ := last 65536#i128 65536 ((fit false false).holds (8 * 2) v.val) rfl (by decide) (by simp [fit,Fit.holds])
    follow [gnu.fits,e2,s2,t2,neg,neg',window,is,Bool.false_eq_true]
  · obtain ⟨y,neg,neg',is⟩ := last 32768#i128 32768 ((fit true false).holds (8 * 2) v.val) rfl (by decide) (by
      simp only [fit,Fit.holds,Bool.false_eq_true,ite_false,ite_true,decide_eq_decide]; omega)
    follow [gnu.fits,e2,s2,t2,h2,neg,neg',window,is]
  · obtain ⟨y,neg,neg',is⟩ := last 4294967296#i128 4294967296 ((fit false false).holds (8 * 4) v.val) rfl (by decide) (by simp [fit,Fit.holds])
    follow [gnu.fits,e4,s4,t4,neg,neg',window,is,Bool.false_eq_true]
  · obtain ⟨y,neg,neg',is⟩ := last 2147483648#i128 2147483648 ((fit true false).holds (8 * 4) v.val) rfl (by decide) (by
      simp only [fit,Fit.holds,Bool.false_eq_true,ite_false,ite_true,decide_eq_decide]; omega)
    follow [gnu.fits,e4,s4,t4,h4,neg,neg',window,is]

/-- The rule of the reference for a field of `n` bytes. -/
def rule (n : Nat) (relative wraps : Bool) : Rule :=
  if relative then ⟨.relative 4,.bytes n .signed⟩ else ⟨.address,.bytes n (if wraps then .wrap else .bitfield)⟩

/-- Every type that `form` accepts is the reference's own, and the others are
none of GNU's. On i386 type 0x14 is the ordinary REL32. -/
theorem form_entry (rtype : Std.U16) (x86 : Bool) : ∃ o, gnu.form rtype x86 = ok o ∧ match o with
    | some (n,relative) => Width n ∧ entry .gnu (if x86 then .i386 else .x64) rtype.val =
        .rule (rule n.val relative (x86 && decide (n.val = 4))) ∧ (relative = true → (x86 && decide (n.val = 4)) = false)
    | none => 15 ≤ rtype.val ∧ rtype.val ≤ 20 → x86 = true ∧ rtype.val = 20 := by
  unfold gnu.form
  split
  · cases x86 <;> exact ⟨_,rfl,.inl rfl,rfl,by decide⟩
  · cases x86 <;> exact ⟨_,rfl,.inr (.inl rfl),rfl,by decide⟩
  · cases x86 <;> exact ⟨_,rfl,.inr (.inr rfl),rfl,by decide⟩
  · cases x86 <;> exact ⟨_,rfl,.inl rfl,rfl,by decide⟩
  · cases x86 <;> exact ⟨_,rfl,.inr (.inl rfl),rfl,by decide⟩
  · cases x86
    · exact ⟨_,rfl,.inr (.inr rfl),rfl,by decide⟩
    · exact ⟨_,rfl,fun _ => ⟨rfl,rfl⟩⟩
  · rename_i a b c d e f
    refine ⟨_,rfl,fun h => ?_⟩
    exfalso
    have : rtype.val = 15 ∨ rtype.val = 16 ∨ rtype.val = 17 ∨ rtype.val = 18 ∨ rtype.val = 19 ∨ rtype.val = 20 := by omega
    rcases this with h | h | h | h | h | h
    · exact a (type_is _ _ h)
    · exact b (type_is _ _ h)
    · exact c (type_is _ _ h)
    · exact d (type_is _ _ h)
    · exact e (type_is _ _ h)
    · exact f (type_is _ _ h)

/-- The loader can move the field, or need not. -/
def Movable (i : RelocInput) (n : Nat) (relative fixed : Bool) : Prop :=
  fixed = true ∨ relative = true ∨ i.target_absolute = true ∨ n ≠ 1

instance (i n r f) : Decidable (Movable i n r f) := inferInstanceAs (Decidable (_ ∨ _))

/-- An image that is not fixed is refused where the reference has no base
relocation. -/
theorem movable_rebase (i : RelocInput) (n : Std.Usize) (h : Width n) (relative wraps fixed : Bool) :
    Movable i n.val relative fixed ↔ fixed = true ∨ ((rule n.val relative wraps).rebase (PeRelocApply.target i)).toOption ≠ none := by
  rcases h with rfl | rfl | rfl <;> cases relative <;> cases fixed <;> cases f : i.target_absolute <;>
    simp [Movable,rule,Rule.rebase,PeRelocApply.target,f,Except.toOption]

theorem checked (i : RelocInput) (a : Std.I64) (n : Std.Usize) (h : Width n) (relative fixed : Bool) :
    ∃ r, gnu.checked i a n relative fixed = ok r ∧
      if (fit relative (decide (i.machine.val = 0x14c) && decide (n.val = 4))).holds (8 * n.val) (goal i relative + a.val) = true ∧
          Movable i n.val relative fixed
      then ∃ v, r = .Ok v ∧ v.val = goal i relative + a.val else ∃ e, r = .Err e := by
  obtain ⟨d,run,vd,lo,hi⟩ := distance i relative
  have va : (core.convert.num.FromI128I64.from a).val = a.val := by simp
  have small : -2 ^ 63 ≤ a.bv.toInt ∧ a.bv.toInt < 2 ^ 63 := ⟨BitVec.le_toInt a.bv,BitVec.toInt_lt⟩
  have small : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := small
  obtain ⟨v,p,p',vv⟩ := plus _ _ vd va (by omega)
  have check := fits v n h relative
  rw [vv] at check
  have one : n = 1#usize ↔ n.val = 1 := UScalar.eq_equiv n 1#usize
  have four : n = 4#usize ↔ n.val = 4 := UScalar.eq_equiv n 4#usize
  have x86 : i.machine = 332#u16 ↔ i.machine.val = 0x14c := UScalar.eq_equiv i.machine 332#u16
  generalize hw : (decide (i.machine.val = 0x14c) && decide (n.val = 4)) = wraps
  have pick : (if n = 4#usize then ok (i,decide (i.machine = 332#u16)) else ok (i,false) : Result (RelocInput × Bool)) =
      ok (i,wraps) := by
    subst hw
    by_cases h4 : n.val = 4 <;> simp [four,h4,x86]
  have tail : (if n = 1#usize then
        if fixed then ok (core.result.Result.Ok v)
        else if relative then ok (core.result.Result.Ok v)
        else if i.target_absolute then ok (core.result.Result.Ok v)
        else ok (core.result.Result.Err Failure.NotMovable)
      else ok (core.result.Result.Ok v)) =
      ok (if Movable i n.val relative fixed then core.result.Result.Ok v else .Err .NotMovable) := by
    by_cases h1 : n.val = 1 <;> cases fixed <;> cases relative <;> cases f : i.target_absolute <;> simp [Movable,one,h1,f]
  have go : gnu.checked i a n relative fixed = ok (if (fit relative wraps).holds (8 * n.val) (goal i relative + a.val) = true then
      if Movable i n.val relative fixed then core.result.Result.Ok v else .Err .NotMovable else .Err (.Overflow v)) := by
    simp only [gnu.checked,lift,bind_ok,bind_tc_ok,uncurry,run,p,p',bald_coff_types.IMAGE_FILE_MACHINE_I386]
    rw [pick]
    simp only [bind_ok,bind_tc_ok,uncurry,check]
    cases wraps with
    | true =>
      rw [ite_eq_left rfl,ite_eq_left (show (fit relative true).holds _ _ = true from rfl)]
      exact tail
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      by_cases f : (fit relative false).holds (8 * n.val) (goal i relative + a.val) = true
      · rw [ite_eq_left f,ite_eq_left f]; exact tail
      · rw [ite_eq_right f,ite_eq_right f]
  refine ⟨_,go,?_⟩
  by_cases f : (fit relative wraps).holds (8 * n.val) (goal i relative + a.val) = true <;>
    by_cases m : Movable i n.val relative fixed <;> simp [f,m,vv]

/-- What the reference stores for these types. -/
theorem goal_rule (i : RelocInput) (n : Nat) (relative wraps : Bool) (plainly : relative = true → wraps = false) (w : Nat) :
    new (rule n relative wraps) (place i) (PeRelocApply.target i) w =
      fitted (fit relative wraps) (8 * n) (goal i relative + extend (8 * n) w) := by
  cases relative with
  | false =>
    cases wraps <;> exact known (n := n) rfl
  | true =>
    rw [plainly rfl]
    refine known (n := n) ?_
    change Except.ok _ = Except.ok _
    congr 1; simp only [goal,place,ite_true]; omega

/-- GNU ld's result, except that an 8-bit address in an image that can move
is refused, since no base relocation fits it. -/
def Narrow (o : Option (Std.Usize × Bool)) (i : RelocInput) (file after : Slice Std.U8)
    (moves moved : alloc.vec.Vec (Std.U64 × Std.U16)) (fixed : Bool) (out : core.result.Result Bool Failure) : Prop :=
  match o with
  | none => out = .Ok false ∧ after = file ∧ moved = moves
  | some (n,relative) =>
    let u := rule n.val relative (decide (i.machine.val = 0x14c) && decide (n.val = 4))
    ∃ r : core.result.Result Unit Failure, out = (match r with | .Ok _ => .Ok true | .Err e => .Err e) ∧
      Moved moves moved r (movement u i) ∧
      Edited file after i.field.val n.val r fun w =>
        if fixed = true ∨ (u.rebase (PeRelocApply.target i)).toOption ≠ none then new u (place i) (PeRelocApply.target i) w else none

theorem move_address (i : RelocInput) (n : Std.Usize) (h : Width n) (wraps : Bool) (moving : i.target_absolute = false)
    (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (space : moves.val.length < Std.Usize.max) :
    ∃ moved, gnu.move_address moves i.site_rva n = ok moved ∧
      Moved moves moved (.Ok ()) (movement (rule n.val false wraps) i) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨moves,rfl,by simp [Moved,movement,rule,Rule.rebase,PeRelocApply.target,moving]⟩
  · obtain ⟨moved,push,added⟩ := pushed moves (i.site_rva,2#u16) space
    refine ⟨moved,by simp only [gnu.move_address,BASED_LOW]; exact push,?_⟩
    rw [show movement (rule (2#usize).val false wraps) i = [(i.site_rva,2#u16)] by
      simp [movement,rule,Rule.rebase,PeRelocApply.target,moving]; rfl]
    exact added
  · obtain ⟨moved,push,added⟩ := pushed moves (i.site_rva,3#u16) space
    refine ⟨moved,by simp only [gnu.move_address,BASED_HIGHLOW]; exact push,?_⟩
    rw [show movement (rule (4#usize).val false wraps) i = [(i.site_rva,3#u16)] by
      simp [movement,rule,Rule.rebase,PeRelocApply.target,moving]; rfl]
    exact added

/-- `gnu.apply` for the form of its type. -/
def steps (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (fixed : Bool) :
    Option (Std.Usize × Bool) → Result (core.result.Result Bool Failure × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))
  | none => ok (.Ok false,file,moves)
  | some (n,relative) => do
    let r ← gnu.read_signed file i.field n
    match r with
    | .Err e => ok (.Err e,file,moves)
    | .Ok a =>
      let r1 ← gnu.checked i a n relative fixed
      match r1 with
      | .Err e => ok (.Err e,file,moves)
      | .Ok v =>
        let (r,after) ← gnu.write_low file i.field n v
        match r with
        | .Err e => ok (.Err e,after,moves)
        | .Ok _ =>
          if relative then ok (.Ok true,after,moves)
          else if i.target_absolute then ok (.Ok true,after,moves)
          else do
            let moved ← gnu.move_address moves i.site_rva n
            ok (.Ok true,after,moved)

theorem after_same {α β} (x : Result α) (f g : α → Result β) (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) :=
  congrArg _ (funext h)

/-- Rust's `?` on a success. -/
theorem question {α ε} (a : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α ε) = ok (.Continue a) := rfl

theorem steps_are (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (fixed : Bool)
    (m : i.machine.val = 0x8664 ∨ i.machine.val = 0x14c) (o : Option (Std.Usize × Bool))
    (form : gnu.form i.rtype (decide (i.machine.val = 0x14c)) = ok o) :
    gnu.apply file i moves fixed = steps file i moves fixed o := by
  have x86 : (decide (i.machine = 332#u16)) = decide (i.machine.val = 0x14c) :=
    decide_eq_decide.mpr (UScalar.eq_equiv i.machine 332#u16)
  rcases m with m | m
  · have m' := type_is _ _ m
    have a : ¬i.machine = 332#u16 := by rw [m']; decide
    have b : (i.machine != 34404#u16) = false := by rw [m']; rfl
    simp only [gnu.apply,bald_coff_types.IMAGE_FILE_MACHINE_I386,bald_coff_types.IMAGE_FILE_MACHINE_AMD64,x86,form,
      bind_ok,bind_tc_ok]
    rw [ite_eq_right a,ite_eq_right (by rw [b]; decide)]
    cases o with
    | none => rfl
    | some q =>
      refine after_same _ _ _ fun r => ?_
      cases r with
      | Err e => follow [question]
      | Ok a =>
        follow [question]
        refine after_same _ _ _ fun r => ?_
        cases r with
        | Err e => follow [question]
        | Ok v =>
          follow [question]
          refine after_same _ _ _ fun ⟨r,after⟩ => ?_
          cases r <;> follow [question]
  · have m' := type_is _ _ m
    simp only [gnu.apply,bald_coff_types.IMAGE_FILE_MACHINE_I386,bald_coff_types.IMAGE_FILE_MACHINE_AMD64,x86,form,
      bind_ok,bind_tc_ok]
    rw [ite_eq_left (show i.machine = 332#u16 from m')]
    cases o with
    | none => rfl
    | some q =>
      refine after_same _ _ _ fun r => ?_
      cases r with
      | Err e => follow [question]
      | Ok a =>
        follow [question]
        refine after_same _ _ _ fun r => ?_
        cases r with
        | Err e => follow [question]
        | Ok v =>
          follow [question]
          refine after_same _ _ _ fun ⟨r,after⟩ => ?_
          cases r <;> follow [question]

theorem gnu_follows (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (fixed : Bool)
    (space : moves.val.length < Std.Usize.max) (m : i.machine.val = 0x8664 ∨ i.machine.val = 0x14c) :
    ∃ o out after moved, gnu.form i.rtype (decide (i.machine.val = 0x14c)) = ok o ∧
      gnu.apply file i moves fixed = ok (out,after,moved) ∧ Narrow o i file after moves moved fixed out := by
  obtain ⟨o,form,is⟩ := form_entry i.rtype (decide (i.machine.val = 0x14c))
  have body := steps_are file i moves fixed m o form
  refine ⟨o,?_⟩
  rw [body]
  clear body
  cases o with
  | none => exact ⟨_,_,_,form,rfl,rfl,rfl,rfl⟩
  | some q =>
    obtain ⟨n,relative⟩ := q
    obtain ⟨width,_,plainly⟩ := is
    have read := read_signed file i.field n width
    simp only [Narrow,steps]
    generalize hw : (decide (i.machine.val = 0x14c) && decide (n.val = 4)) = wraps at plainly ⊢
    by_cases room : i.field.val + n.val ≤ file.val.length
    swap
    · rw [ite_eq_right room] at read
      exact ⟨_,_,_,form,by simp only [read,bind_ok,bind_tc_ok],.Err (.Outside n),rfl,kept _ _ _,
        refused (fun h => absurd h room) rfl⟩
    rw [ite_eq_left room] at read
    obtain ⟨a,read,va⟩ := read
    obtain ⟨r,check,h⟩ := checked i a n width relative fixed
    rw [hw,va] at h
    simp only [movable_rebase i n width relative wraps fixed] at h
    have rules := goal_rule i n.val relative wraps plainly (word file.val i.field.val n.val)
    by_cases good : (fit relative wraps).holds (8 * n.val)
        (goal i relative + extend (8 * n.val) (word file.val i.field.val n.val)) = true ∧
        (fixed = true ∨ ((rule n.val relative wraps).rebase (PeRelocApply.target i)).toOption ≠ none)
    swap
    · rw [ite_eq_right good] at h
      obtain ⟨e,rfl⟩ := h
      refine ⟨_,_,_,form,by simp only [read,check,bind_ok,bind_tc_ok],.Err e,rfl,kept _ _ _,refused (fun _ => ?_) rfl⟩
      by_cases may : fixed = true ∨ ((rule n.val relative wraps).rebase (PeRelocApply.target i)).toOption ≠ none
      · rw [ite_eq_left may,rules,fitted,ite_eq_right (fun h => good ⟨h,may⟩)]
      · exact ite_eq_right may
    rw [ite_eq_left good] at h
    obtain ⟨v,rfl,vv⟩ := h
    obtain ⟨after,write,put⟩ := write_low file i.field n width v room
    have done : Edited file after i.field.val n.val (.Ok ()) fun w =>
        if fixed = true ∨ ((rule n.val relative wraps).rebase (PeRelocApply.target i)).toOption ≠ none then
          new (rule n.val relative wraps) (place i) (PeRelocApply.target i) w else none := by
      refine stored room ?_ (put.is rfl)
      rw [ite_eq_left good.2,rules,fitted,ite_eq_left good.1,vv]
    by_cases moving : relative = false ∧ i.target_absolute = false
    · obtain ⟨rfl,moving⟩ := moving
      obtain ⟨moved,push,added⟩ := move_address i n width wraps moving moves space
      exact ⟨_,_,_,form,by simp only [read,check,write,moving,push,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false],
        .Ok (),rfl,added,done⟩
    · have stay : movement (rule n.val relative wraps) i = [] := by
        cases relative with
        | true => exact away i _ (.inl nofun)
        | false => exact away i _ (.inr (by cases f : i.target_absolute <;> simp_all))
      refine ⟨_,after,moves,form,?_,.Ok (),rfl,stay ▸ unmoved moves _,done⟩
      simp only [read,check,write,bind_ok,bind_tc_ok,uncurry]
      cases relative <;> cases f : i.target_absolute <;> simp_all

#print axioms form_entry
#print axioms gnu_follows

end PeRelocGnu
