import LeFields
import OutputApplyI386

/-! What an i386 instruction addresses after its GOT32 field is applied: the target itself once it is rewritten, or its slot. -/
open Aeneas Aeneas.Std Result bald_output_apply_i386 bald_output_apply_i386.bald_elf_i386
set_option linter.unusedSimpArgs false
namespace Got32Write

private theorem stores (s : Slice Std.U8) (i : Std.Usize) (b : Std.U8) (h : i.val < s.val.length) :
    ∃ t, Slice.update s i b = ok t ∧ t.val = s.val.set i.val b := by
  obtain ⟨t,run,rfl⟩ := Straight.result (Slice.update_spec s i b h)
  exact ⟨_,run,by simp⟩

private theorem reads (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize
  rw [Slice.getElem?_Usize_eq,List.getElem?_eq_getElem h]

deriving instance DecidableEq for site.GotRewrite

private theorem call_eq (op : site.GotRewrite) : site.GotRewrite.Insts.CoreCmpPartialEqGotRewrite.eq op .Call = ok (decide (op = .Call)) := by
  cases op <;> simp [site.GotRewrite.Insts.CoreCmpPartialEqGotRewrite.eq,Discriminant.read_discriminant,site.GotRewrite.read_discriminant]

/-- Where the new field starts. The direct branch is a byte shorter, and a padded call fills up either end. -/
def start (op : site.GotRewrite) (suffix : Bool) (off : Nat) : Nat :=
  match op with
  | .Call => if suffix then off - 1 else off
  | .Jump => off - 1
  | _ => off

/-- What the new field is relative to. -/
def origin (op : site.GotRewrite) (suffix : Bool) (off base got : Nat) : Int :=
  match op with
  | .Lea => got
  | .Immediate => 0
  | _ => base + start op suffix off + 4

/-- The opcode of `op r/m32, imm32`, and its ModRM byte: the operation in the middle, then the register. -/
def immediate (op : Nat) : Nat := if op = 0x8b then 0xc7 else if op = 0x85 then 0xf7 else 0x81
def operand (op m : Nat) : Nat := 0xc0 + 8 * (if op = 0x8b ∨ op = 0x85 then 0 else op / 8 % 8) + m / 8 % 8

def Opcode (op : site.GotRewrite) (suffix : Bool) (pad : Std.U8) (off : Nat) (old new : List Std.U8) : Prop :=
  match op with
  | .Lea => new = old.set (off - 2) 0x8d#u8
  | .Immediate => ∃ a b c d : Std.U8, old[off - 2]? = some a ∧ old[off - 1]? = some b ∧ c.val = immediate a.val ∧ d.val = operand a.val b.val ∧
      new = (old.set (off - 2) c).set (off - 1) d
  | .Call => new = if suffix then (old.set (off - 2) 0xe8#u8).set (off + 3) pad else (old.set (off - 2) pad).set (off - 1) 0xe8#u8
  | .Jump => new = (old.set (off - 2) 0xe9#u8).set (off + 3) 0x90#u8

private theorem middle (b : Std.U8) : ∃ s : Std.U8, b >>> 3#i32 = ok s ∧ Std.U8.wrapping_shr b (IScalar.hcast .U32 3#i32) = s ∧
    (s &&& 7#u8).val = b.val / 8 % 8 := by
  refine ⟨⟨b.bv >>> 3⟩,Straight.shr b 3#i32 (by decide),rfl,?_⟩
  have all : ∀ b : BitVec 8, ((b >>> 3) &&& 7#8).toNat = b.toNat / 8 % 8 := by decide +kernel
  exact all b.bv

private theorem joined (g r : Std.U8) (hg : g.val < 8) (hr : r.val < 8) : ∃ s : Std.U8, g <<< 3#i32 = ok s ∧
    Std.U8.wrapping_shl g (IScalar.hcast .U32 3#i32) = s ∧ (192#u8 ||| s ||| r).val = 0xc0 + 8 * g.val + r.val := by
  refine ⟨⟨g.bv <<< 3⟩,Straight.shl g 3#i32 (by decide),rfl,?_⟩
  have all : ∀ g r : Fin 8, (192#8 ||| (BitVec.ofNat 8 g.val <<< 3) ||| BitVec.ofNat 8 r.val).toNat = 0xc0 + 8 * g.val + r.val := by decide +kernel
  have := all ⟨g.val,hg⟩ ⟨r.val,hr⟩
  rw [show BitVec.ofNat 8 g.val = g.bv from BitVec.ofNat_toNat ..,show BitVec.ofNat 8 r.val = r.bv from BitVec.ofNat_toNat ..] at this
  exact this

private theorem low (x : Std.I64) (t o : Int) (h : x.val = (t - o).bmod (2 ^ 64)) :
    ((IScalar.hcast .U32 x : Std.U32).val : Int) = (t - o) % 2 ^ 32 := by
  rw [show (IScalar.hcast .U32 x : Std.U32).val = (x.val % 2 ^ 32).toNat by rw [IScalar.hcast_val_eq]; rfl,h,Int.bmod_def]
  omega

private theorem minus (t : Std.I64) (o : Std.U64) :
    (core.num.I64.wrapping_sub t (UScalar.hcast .I64 o)).val = ((t.val : Int) - o.val).bmod (2 ^ 64) := by
  change (t.bv - o.bv.setWidth 64).toInt = _
  rw [BitVec.toInt_sub,BitVec.setWidth_eq,BitVec.toInt_eq_toNat_bmod (x := o.bv)]
  simp

/-- The last step writes the value in range. -/
private theorem field (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length) :
    ∃ m x back out, k + 4#usize = ok m ∧ Std.Usize.wrapping_add k 4#usize = m ∧
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := k, «end» := m } = ok (some x,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 x (Array.to_slice (core.num.U32.to_le_bytes v)) =
        ok (Array.to_slice (core.num.U32.to_le_bytes v)) ∧
      back (some (Array.to_slice (core.num.U32.to_le_bytes v))) = out ∧ out.val = LeFields.set s.val k.val v := by
  have top : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨m,add,wadd,is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is : m.val = k.val + 4 := is
  have four : (Array.to_slice (core.num.U32.to_le_bytes v)).val.length = 4 := LeFields.bytes_length v
  have cut : (Slice.from (s.val.slice k.val m.val) (by have := s.property; scalar_tac) : Slice Std.U8).val.length = 4 := by
    rw [Slice.from_val,List.slice]; simp; omega
  have borrow : ∃ x back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := k, «end» := m } =
      ok (some x,back) ∧ x.val.length = 4 ∧ ∀ y : Slice Std.U8, y.val.length = 4 → (back (some y)).val = s.val.setSlice! k.val y.val := by
    refine ⟨_,_,ite_eq_left ⟨by change k.val ≤ m.val; omega,by change m.val ≤ s.val.length; omega⟩,cut,?_⟩
    intro y len
    have fits : y.length = m.val - k.val := by change y.val.length = _; omega
    simp only [fits,↓reduceDIte,Slice.from_val]
  obtain ⟨x,back,cut,len,put⟩ := borrow
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 x
    (Array.to_slice (core.num.U32.to_le_bytes v)) (len.trans four.symm))
  subst same
  exact ⟨m,x,back,_,add,wadd,cut,copy,rfl,put _ four⟩

/-- Any rewrite changes only the opcode, the padding and the field, which holds the distance of the target from its origin. -/
theorem write_exact (op : site.GotRewrite) (dst : Slice Std.U8) (off : Std.Usize) (target : Std.I64) (base got : Std.U64)
    (suffix : Bool) (pad : Std.U8) (two : 2 ≤ off.val) (room : off.val + 4 ≤ dst.val.length)
    (place : base.val + off.val + 4 ≤ Std.U64.max) :
    ∃ out v mid, op.write dst off target (base,got) (suffix,pad) = ok (.Ok (),out) ∧ Opcode op suffix pad off.val dst.val mid ∧
      out.val = LeFields.set mid (start op suffix off.val) v ∧
      (v.val : Int) = (target.val - origin op suffix off.val base.val got.val) % 2 ^ 32 := by
  have top : dst.val.length ≤ Std.Usize.max := dst.property
  obtain ⟨a,suba,wsuba,isa⟩ := Straight.minusSize off 2#usize (by change 2 ≤ _; omega)
  obtain ⟨b,subb,wsubb,isb⟩ := Straight.minusSize off 1#usize (by change 1 ≤ _; omega)
  obtain ⟨c,addc,waddc,isc⟩ := Straight.plusSize off 3#usize (by change _ + 3 ≤ _; omega)
  have isa : a.val = off.val - 2 := isa
  have isb : b.val = off.val - 1 := isb
  have isc : c.val = off.val + 3 := isc
  have wide : (UScalar.cast .U64 off : Std.U64).val = off.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := off.hBounds; have := System.Platform.numBits_eq; scalar_tac)
  obtain ⟨d,addd,waddd,isd⟩ := Straight.plus64 base (UScalar.cast .U64 off) (by omega)
  obtain ⟨e,adde,wadde,ise⟩ := Straight.plus64 d 4#u64 (by change _ + 4 ≤ _; omega)
  obtain ⟨f,addf,waddf,isf⟩ := Straight.plus64 d 3#u64 (by change _ + 3 ≤ _; omega)
  have ise : e.val = d.val + 4 := ise
  have isf : f.val = d.val + 3 := isf
  have last (s : Slice Std.U8) (len : s.val.length = dst.val.length) (k : Std.Usize) (h : k.val ≤ off.val) (t : Std.I64) :=
    field s k (IScalar.hcast .U32 t) (by omega)
  unfold site.GotRewrite.write
  simp only [uncurry]
  cases op with
  | Lea =>
    obtain ⟨s,put,iss⟩ := stores dst a 141#u8 (by omega)
    obtain ⟨m,x,back,out,add,wadd,cut,copy,fin,is⟩ := last s (by rw [iss,List.length_set]) off (Nat.le_refl _)
      (core.num.I64.wrapping_sub target (UScalar.hcast .I64 got))
    refine ⟨out,_,s.val,?_,by rw [Opcode,iss,isa],is,low _ _ _ (minus target got)⟩
    simp only [uncurry,suba,wsuba,put,lift,add,wadd,cut,copy,fin,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,bind_ok,bind_tc_ok]
  | Immediate =>
    have ha : a.val < dst.val.length := by omega
    have hb : b.val < dst.val.length := by omega
    obtain ⟨r,shr,wshr,isr⟩ := middle dst.val[b.val]
    obtain ⟨g,shg,wshg,isg⟩ := middle dst.val[a.val]
    generalize ea : dst.val[a.val] = p at *
    generalize eb : dst.val[b.val] = q at *
    have small : ∀ n : Nat, n / 8 % 8 < 8 := fun n => Nat.mod_lt _ (by decide)
    have low7 : (q.val / 8 % 8) < 8 := small _
    obtain ⟨n,grp,new_,picked,isn,isg'⟩ : ∃ n grp : Std.U8,
        (if p = 139#u8 then ok 199#u8 else if p = 133#u8 then ok 247#u8 else ok 129#u8 : Result Std.U8) = ok n ∧
        (if decide (p = 139#u8 ∨ p = 133#u8) = true then ok 0#u8 else ok (g &&& 7#u8) : Result Std.U8) = ok grp ∧
        n.val = immediate p.val ∧ grp.val = if p.val = 0x8b ∨ p.val = 0x85 then 0 else p.val / 8 % 8 := by
      have v1 : p = 139#u8 ↔ p.val = 0x8b := UScalar.eq_equiv _ _
      have v2 : p = 133#u8 ↔ p.val = 0x85 := UScalar.eq_equiv _ _
      by_cases h1 : p.val = 0x8b
      · exact ⟨199#u8,0#u8,by simp only [v1,h1,ite_true],by simp only [v1,h1,true_or,decide_true,ite_true],by simp [immediate,h1],by simp [h1]⟩
      by_cases h2 : p.val = 0x85
      · exact ⟨247#u8,0#u8,by simp only [v1,v2,h1,h2,ite_true,ite_false,show ¬ (133 : Nat) = 139 by decide],by simp only [v2,h2,or_true,decide_true,ite_true],
          by simp [immediate,h2],by simp [h2]⟩
      · exact ⟨129#u8,g &&& 7#u8,by simp only [v1,v2,h1,h2,ite_false],
          by simp only [v1,v2,h1,h2,or_self,decide_false,Bool.false_eq_true,ite_false],by simp [immediate,h1,h2],by rw [isg]; simp [h1,h2]⟩
    obtain ⟨u,shl,wshl,isu⟩ := joined grp (r &&& 7#u8) (by rw [isg']; split; exacts [by decide,small _]) (by omega)
    obtain ⟨s,put,iss⟩ := stores dst a n ha
    obtain ⟨t,put',ist⟩ := stores s b (192#u8 ||| u ||| (r &&& 7#u8)) (by rw [iss,List.length_set]; exact hb)
    obtain ⟨m,x,back,out,add,wadd,cut,copy,fin,is⟩ := last t (by rw [ist,List.length_set,iss,List.length_set]) off (Nat.le_refl _) target
    refine ⟨out,_,t.val,?_,⟨p,q,n,_,by rw [← isa,List.getElem?_eq_getElem ha,ea],by rw [← isb,List.getElem?_eq_getElem hb,eb],isn,?_,
      by rw [ist,iss,isa,isb]⟩,is,?_⟩
    · have get := reads dst a ha
      have get' := reads dst b hb
      rw [ea] at get
      rw [eb] at get'
      simp only [uncurry,suba,wsuba,get,subb,wsubb,get',shr,wshr,new_,put,shg,wshg,lift,bind_ok,bind_tc_ok]
      have finish : ∀ v : Bool, v = decide (p = 139#u8 ∨ p = 133#u8) →
          (if v = true then ok 0#u8 else ok (g &&& 7#u8) : Result Std.U8) = ok grp := fun v h => by rw [h]; exact picked
      split
      · obtain rfl : 0#u8 = grp := by simpa using finish true rfl
        simp only [uncurry,ite_true,bind_ok,bind_tc_ok,shl,wshl,put',add,wadd,cut,copy,fin,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
      · obtain rfl : 0#u8 = grp := by simpa using finish true rfl
        simp only [uncurry,ite_true,bind_ok,bind_tc_ok,shl,wshl,put',add,wadd,cut,copy,fin,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
      · rename_i x y
        obtain rfl : g &&& 7#u8 = grp := by
          simpa using finish false (decide_eq_false (by rintro (h | h); exacts [x h,y h])).symm
        simp only [uncurry,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,shl,wshl,put',add,wadd,cut,copy,fin,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut]
    · rw [isu,isg',isr]; rfl
    · simp only [origin,Int.sub_zero]
      rw [IScalar.hcast_val_eq]
      change ((target.val % 2 ^ 32).toNat : Int) = _
      omega
  | Call =>
    cases suffix with
    | true =>
      obtain ⟨s,put,iss⟩ := stores dst a 232#u8 (by omega)
      obtain ⟨t,put',ist⟩ := stores s c pad (by rw [iss,List.length_set]; omega)
      obtain ⟨m,x,back,out,add,wadd,cut,copy,fin,is⟩ := last t (by rw [ist,List.length_set,iss,List.length_set]) b (by omega)
        (core.num.I64.wrapping_sub target (UScalar.hcast .I64 f))
      refine ⟨out,_,t.val,?_,by rw [Opcode,ite_eq_left rfl,ist,iss,isa,isc],by rw [is,isb]; rfl,?_⟩
      · simp only [uncurry,call_eq,decide_true,ite_true,suba,wsuba,put,subb,wsubb,addc,waddc,put',addd,waddd,addf,waddf,lift,add,wadd,cut,copy,fin,
          core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,bind_ok,bind_tc_ok]
      · rw [low _ _ _ (minus target f)]
        simp only [origin,start,ite_true]
        congr 1; omega
    | false =>
      obtain ⟨s,put,iss⟩ := stores dst a pad (by omega)
      obtain ⟨t,put',ist⟩ := stores s b 232#u8 (by rw [iss,List.length_set]; omega)
      obtain ⟨m,x,back,out,add,wadd,cut,copy,fin,is⟩ := last t (by rw [ist,List.length_set,iss,List.length_set]) off (Nat.le_refl _)
        (core.num.I64.wrapping_sub target (UScalar.hcast .I64 e))
      refine ⟨out,_,t.val,?_,by simp only [Opcode,Bool.false_eq_true,ite_false]; rw [ist,iss,isa,isb],is,?_⟩
      · simp only [uncurry,Bool.false_eq_true,ite_false,suba,wsuba,put,subb,wsubb,put',addd,waddd,adde,wadde,lift,add,wadd,cut,copy,fin,
          core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,bind_ok,bind_tc_ok]
      · rw [low _ _ _ (minus target e)]
        simp only [origin,start,Bool.false_eq_true,ite_false]
        congr 1; omega
  | Jump =>
    obtain ⟨s,put,iss⟩ := stores dst a 233#u8 (by omega)
    obtain ⟨t,put',ist⟩ := stores s c 144#u8 (by rw [iss,List.length_set]; omega)
    obtain ⟨m,x,back,out,add,wadd,cut,copy,fin,is⟩ := last t (by rw [ist,List.length_set,iss,List.length_set]) b (by omega)
      (core.num.I64.wrapping_sub target (UScalar.hcast .I64 f))
    refine ⟨out,_,t.val,?_,by rw [Opcode,ist,iss,isa,isc],by rw [is,isb]; rfl,?_⟩
    · simp only [uncurry,call_eq,reduceCtorEq,decide_false,Bool.false_eq_true,ite_false,suba,wsuba,put,subb,wsubb,addc,waddc,put',addd,waddd,addf,waddf,
        lift,add,wadd,cut,copy,fin,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,bind_ok,bind_tc_ok]
    · rw [low _ _ _ (minus target f)]
      simp only [origin,start]
      congr 1; omega

/-- No outcome of this computation is a direct branch. -/
private def Indirect (r : Result Got32Use) : Prop := ∀ f, r = ok f → f ≠ .Call ∧ f ≠ .Jump

private theorem Indirect.step {α} (r : Result α) (k : α → Result Got32Use) (h : ∀ x, Indirect (k x)) : Indirect (r >>= k) := by
  intro f run
  cases r with
  | ret x => exact h x f (by simpa using run)
  | vis e c => simp at run
  | div => simp at run

/-- In an image that can move, a branch to a target that cannot is never a direct one. -/
private theorem kept (bytes : Slice Std.U8) (offset : Std.U64) (kind : Std.U32) (addend : Std.I64) :
    Indirect (got32_use bytes offset (true,false) kind addend) := by
  have leaf (f : Got32Use) (h : f ≠ .Call ∧ f ≠ .Jump) : Indirect (ok f) := fun g run => by
    simp only [ok.injEq] at run; exact run ▸ h
  unfold got32_use
  simp only [uncurry,Bool.false_eq_true,ite_true,ite_false]
  repeat' first
    | exact leaf _ (by constructor <;> nofun)
    | (apply Indirect.step; intro _)
    | split

/-- Load the image at any address. If the instruction became a direct branch, it reaches its target there, whether or not the
target moves with the image. Its opcode is that of the branch and its last byte is in front of the next instruction. -/
theorem branches_reach (dst : Slice Std.U8) (off : Std.Usize) (offset : Std.U64) (kind : Std.U32) (addend target : Std.I64) (page got : Std.U64)
    (pic moves suffix : Bool) (pad : Std.U8) (f : Got32Use) (op : site.GotRewrite) (bias : Nat)
    (use : got32_use dst offset (pic,moves) kind addend = ok f) (rewrite : site.GotRewrite.from_use f = ok (some op))
    (branch : op = .Call ∨ op = .Jump) (fixed : pic = false → bias = 0)
    (two : 2 ≤ off.val) (room : off.val + 4 ≤ dst.val.length) (place : page.val + off.val + 4 ≤ Std.U64.max) :
    ∃ out at_, op.write dst off target (page,got) (suffix,pad) = ok (.Ok (),out) ∧
      off.val - 1 ≤ at_ ∧ at_ ≤ off.val ∧ out.val.length = dst.val.length ∧
      out.val[at_ - 1]? = some (if op = .Call then 0xe8#u8 else 0xe9#u8) ∧
      ((page.val + bias + at_ + 4 + LeFields.word out.val at_ : Nat) : Int) % 2 ^ 32 = (target.val + if moves then bias else 0) % 2 ^ 32 ∧
      ∀ i, i < off.val - 2 ∨ off.val + 4 ≤ i → out.val[i]? = dst.val[i]? := by
  obtain ⟨out,v,mid,run,shape,is,val⟩ := write_exact op dst off target page got suffix pad two room place
  have same : (if moves then bias else 0 : Nat) = bias := by
    cases moves with
    | true => rfl
    | false =>
      cases pic with
      | false => exact (fixed rfl).symm
      | true =>
        have := kept dst offset kind addend f use
        rcases branch with rfl | rfl <;> cases f <;> simp_all [site.GotRewrite.from_use]
  have len : mid.length = dst.val.length := by
    rcases branch with rfl | rfl <;> simp only [Opcode] at shape
    · rw [shape]; split <;> simp
    · rw [shape]; simp
  have low : off.val - 1 ≤ start op suffix off.val ∧ start op suffix off.val ≤ off.val := by
    rcases branch with rfl | rfl <;> cases suffix <;> simp only [start,Bool.false_eq_true,ite_false,ite_true] <;> omega
  refine ⟨out,_,run,low.1,low.2,by rw [is,LeFields.set_length,len],?_,?_,?_⟩
  · rw [is,LeFields.set_other _ _ _ _ (by omega) (by omega)]
    rcases branch with rfl | rfl <;> simp only [Opcode] at shape
    · cases suffix
      · simp only [shape,start,Bool.false_eq_true,ite_false,ite_true]
        rw [List.getElem?_set_self (by simp; omega)]
      · simp only [shape,start,ite_true,Nat.sub_sub]
        rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by omega)]
    · simp only [shape,start,Nat.sub_sub,reduceCtorEq,ite_false]
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by omega)]
  · rw [is,LeFields.word_self _ _ _ (by omega)]
    have from_ : origin op suffix off.val page.val got.val = page.val + start op suffix off.val + 4 := by
      rcases branch with rfl | rfl <;> rfl
    rw [from_] at val
    rw [same]
    push_cast
    omega
  · intro i away
    rw [is,LeFields.set_other _ _ _ _ (by omega) (by omega)]
    rcases branch with rfl | rfl <;> simp only [Opcode] at shape
    · cases suffix <;> simp only [shape,Bool.false_eq_true,ite_false,ite_true] <;>
        rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]
    · rw [shape,List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega)]

/-- The instruction has a base register, which holds the address of the GOT. The displacement alone is mode 0 with register 5. -/
def Based (l : List Std.U8) (off : Nat) : Prop := 1 ≤ off → ∀ m ∈ l[off - 1]?, ¬ (m.val / 64 = 0 ∧ m.val % 8 = 5)

open Classical in
/-- An instruction that keeps its slot addresses the slot plus the addend. -/
theorem slot_exact (dst : Slice Std.U8) (off : Std.Usize) (slot got addend : Std.I64) (base : Int)
    (register : (Based dst.val off.val ∧ base = got.val) ∨ (¬ Based dst.val off.val ∧ base = 0))
    (s : 0 ≤ slot.val ∧ slot.val < 2 ^ 32) (g : 0 ≤ got.val ∧ got.val < 2 ^ 32) (a : -2 ^ 32 ≤ addend.val ∧ addend.val < 2 ^ 32) :
    ∃ w, got32_field dst off slot got addend = ok w ∧ (base + w.val) % 2 ^ 32 = (slot.val + addend.val) % 2 ^ 32 := by
  have wide : (UScalar.cast .Usize (UScalar.cast .U64 off : Std.U64) : Std.Usize) = off := by
    apply UScalar.eq_of_val_eq
    have size : off.val < 2 ^ System.Platform.numBits := off.bv.isLt
    have bits : off.val < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] at size <;> omega
    have back : (UScalar.cast .U64 off : Std.U64).val = off.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt bits
    rw [UScalar.cast_val_eq,back]
    exact Nat.mod_eq_of_lt size
  have which : got32_has_base dst (UScalar.cast .U64 off) = ok (decide (Based dst.val off.val)) := by
    unfold got32_has_base
    simp only [lift,bind_ok,wide]
    have down := Usize.checked_sub_bv_spec off 1#usize
    have one : (1#usize).val = 1 := rfl
    cases d : Usize.checked_sub off 1#usize with
    | none =>
      rw [d] at down
      simp only [one] at down
      simp only [Based,show ¬ 1 ≤ off.val by omega,false_imp_iff,decide_true]
    | some z =>
      rw [d] at down
      simp only [one] at down
      have isz : z.val = off.val - 1 := by omega
      simp only [Based,show 1 ≤ off.val by omega,true_imp_iff,← isz]
      by_cases h : z.val < dst.val.length
      · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) dst z = ok (some dst.val[z.val]) := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
        have all : ∀ b : BitVec 8, ((b &&& 199#8) = 5#8 ↔ b.toNat / 64 = 0 ∧ b.toNat % 8 = 5) := by decide +kernel
        have byte := all dst.val[z.val].bv
        simp only [get,bind_ok,core.option.Option.is_none_or,got32_has_base.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,
          core.ops.bit.BitAndSharedU8.bitand]
        refine congrArg ok ?_
        have same : (dst.val[z.val] &&& 199#u8 = 5#u8) ↔ dst.val[z.val].val / 64 = 0 ∧ dst.val[z.val].val % 8 = 5 :=
          (UScalar.eq_equiv_bv_eq _ _).trans byte
        rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,same,decide_eq_true_iff,List.getElem?_eq_getElem h]
        simp only [Option.mem_def,Option.some.injEq,forall_eq']
      · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) dst z = ok none := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
        rw [List.getElem?_eq_none (by omega)]
        simp [get,core.option.Option.is_none_or]
  have go (b : Std.I64) (hb : b.val = base) : ∃ x y : Std.I64, slot - b = ok x ∧ Std.I64.wrapping_sub slot b = x ∧
      x + addend = ok y ∧ Std.I64.wrapping_add x addend = y ∧
      (base + (IScalar.hcast .U32 y : Std.U32).val) % 2 ^ 32 = (slot.val + addend.val) % 2 ^ 32 := by
    have range : 0 ≤ b.val ∧ b.val < 2 ^ 32 := by
      rcases register with ⟨-,r⟩ | ⟨-,r⟩ <;> omega
    obtain ⟨x,sub,wsub,isx⟩ := Straight.minusI64 slot b (by omega) (by omega)
    obtain ⟨y,add,wadd,isy⟩ := Straight.plusI64 x addend (by omega) (by omega)
    refine ⟨x,y,sub,wsub,add,wadd,?_⟩
    have v : ((IScalar.hcast .U32 y : Std.U32).val : Int) = y.val % 2 ^ 32 := by
      rw [IScalar.hcast_val_eq]
      change ((y.val % 2 ^ 32).toNat : Int) = _
      omega
    omega
  unfold got32_field
  simp only [lift,bind_ok,which]
  rcases register with ⟨yes,is⟩ | ⟨no,is⟩
  · obtain ⟨x,y,sub,wsub,add,wadd,val⟩ := go got is.symm
    exact ⟨_,by simp only [yes,decide_true,ite_true,bind_ok,sub,wsub,add,wadd],val⟩
  · obtain ⟨x,y,sub,wsub,add,wadd,val⟩ := go 0#i64 is.symm
    exact ⟨_,by simp only [no,decide_false,Bool.false_eq_true,ite_false,bind_ok,sub,wsub,add,wadd],val⟩

#print axioms write_exact
#print axioms branches_reach
#print axioms slot_exact

end Got32Write
