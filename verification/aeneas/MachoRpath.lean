import MachoWriteAt
import MachoCore
import MachoLinkWriteCommand

/-! The load command of a run path. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoOctets (octets)
open MachoWriteAt
open bald_macho_core
namespace MachoRpath
set_option linter.unusedSimpArgs false

theorem put_exact {out : Slice Std.U8} {off : Std.Usize} {pre rest : List UInt8} (at_ : At out off pre rest) (b : Slice Std.U8)
    (room : b.val.length ≤ rest.length) : ∃ out' off', put out off b = ok (out',off') ∧ At out' off' (pre ++ octets b.val) (rest.drop b.val.length) := by
  obtain ⟨e,add,wadd,s,back,z,cut,copied,done_⟩ := copy at_ b room
  exact ⟨_,e,by simp only [put,add,wadd,lift,bind_ok,cut,uncurry,copied],done_⟩

/-- The size of a command with `n` bytes of a name behind `head` bytes, a zero, and zeros up to a multiple of eight. -/
def padded (head n : Nat) : Nat := (head+n+1+7)/8*8

private theorem added (x y : Std.U32) : (∃ z, U32.checked_add x y = some z ∧ z.val = x.val + y.val) ∨ (U32.checked_add x y = none ∧ 2^32 ≤ x.val + y.val) := by
  have spec := Std.U32.checked_add_bv_spec x y
  cases e : Std.U32.checked_add x y with
  | none => rw [e] at spec; exact .inr ⟨rfl,by have : Std.U32.max < _ := spec; scalar_tac⟩
  | some z => rw [e] at spec; exact .inl ⟨z,rfl,spec.2.1⟩

/-- The size is refused exactly if it needs more than 32 bits. -/
theorem size_exact (head n : Std.U32) : ∃ r, padded_string_size head n = ok r ∧ match r with
    | some z => z.val = padded head.val n.val
    | none => 2^32 ≤ padded head.val n.val := by
  unfold padded_string_size padded
  simp only [lift,bind_ok]
  rcases added head n with ⟨a,h1,a_⟩ | ⟨h1,a_⟩
  swap
  · simp only [h1,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    exact ⟨_,rfl,by dsimp only; omega⟩
  simp only [h1,core.option.Try.branch,bind_ok]
  rcases added a 1#u32 with ⟨b,h2,b_⟩ | ⟨h2,b_⟩ <;> have b_ := b_
  swap
  · have b_ : 2^32 ≤ a.val + 1 := b_
    simp only [h2,core.option.FromResidual.from_residual,bind_ok]
    exact ⟨_,rfl,by dsimp only; omega⟩
  have b_ : b.val = a.val + 1 := b_
  simp only [h2,bind_ok]
  refine ⟨_,rfl,?_⟩
  have spec := UScalar.checked_next_multiple_of_spec b 8#u32
  change match UScalar.checked_next_multiple_of b 8#u32 with | some z => z.val = _ | none => _
  cases e : UScalar.checked_next_multiple_of b 8#u32 with
  | none =>
    rw [e] at spec
    have : 2^32 ≤ 8*((b.val+8-1)/8) := by
      rcases spec with h | h
      · exact absurd h (by decide)
      · have h : UScalar.max .U32 < 8*((b.val+8-1)/8) := h; scalar_tac
    dsimp only; omega
  | some z =>
    rw [e] at spec
    have : z.val = 8*((b.val+8-1)/8) := spec.2
    dsimp only; omega

private theorem eights (x : BitVec 32) : (x &&& ~~~7#32).toNat = x.toNat/8*8 := by
  have cut : x &&& ~~~7#32 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have seven : (7#32).getLsbD i = decide (i < 3) := by
      have : 7#32 = BitVec.ofNat 32 (2^3-1) := rfl
      rw [this,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]; simp [hi]
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,seven,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,hi,decide_true,Bool.true_and]
    by_cases low : i < 3
    · simp [low]
    · simp [low,show 3+(i-3) = i by omega]
  have := x.isLt
  rw [cut,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem align_exact (n : Std.U32) (h : n.val + 8 < 2^32) : ∃ r, align_command_size n = ok r ∧ r.val = (n.val+7)/8*8 := by
  obtain ⟨a,add,wadd,a_⟩ := Straight.plus32 n 8#u32 (by change _+8 ≤ _; scalar_tac)
  have a_ : a.val = n.val+8 := a_
  obtain ⟨b,sub,wsub,b_⟩ := Straight.minus32 a 1#u32 (by change 1 ≤ _; omega)
  have b_ : b.val = a.val-1 := b_
  refine ⟨b &&& ~~~7#u32,by simp only [align_command_size,add,wadd,sub,wsub,lift,bind_ok],?_⟩
  refine (eights b.bv).trans ?_
  have b_ : b.bv.toNat = a.val-1 := b_
  rw [b_,a_]
  omega

theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem zeros_run (hi : Std.Usize) : ∀ (left : Nat) (lo off : Std.Usize) (out : Slice Std.U8) (pre rest : List UInt8), hi.val - lo.val = left →
    left ≤ rest.length → At out off pre rest → ∃ out' off', put_rpath_loop ⟨lo,hi⟩ out off = ok (out',off') ∧
      At out' off' (pre ++ List.replicate left 0) (rest.drop left) := by
  intro left
  induction left with
  | zero =>
    intro lo off out pre rest all _ at_
    refine ⟨out,off,?_,by simpa using at_⟩
    unfold put_rpath_loop
    rw [loop.eq_def]
    simp only [put_rpath_loop.body,stop lo hi (by omega),bind_ok,uncurry]
  | succ left ih =>
    intro lo off out pre rest all room at_
    have less : lo.val < hi.val := by omega
    obtain ⟨j,j_,next⟩ := advance lo hi less
    have long : out.val.length = pre.length + rest.length := by simpa using congrArg List.length at_.1
    have top : out.val.length ≤ Std.Usize.max := out.property
    have off_ := at_.2
    obtain ⟨o1,set_,o1_⟩ := Straight.result (Slice.update_spec out off 0#u8 (by change off.val < out.val.length; omega))
    obtain ⟨e,add,wadd,e_⟩ := Straight.plusSize off 1#usize (by change _+1 ≤ _; omega)
    have e_ : e.val = off.val+1 := e_
    match rest, room with
    | r :: rest, room =>
      have at1 : At o1 e (pre ++ [0]) rest := by
        refine ⟨?_,by simp; omega⟩
        rw [o1_,Slice.set_val_eq,octets,List.map_set,show out.val.map MachoOctets.octet = _ from at_.1,off_,List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self]
        simp; rfl
      obtain ⟨out',off',run,done_⟩ := ih j e o1 (pre ++ [0]) rest (by omega) (by simpa using room) at1
      refine ⟨out',off',?_,by simpa [List.replicate_succ] using done_⟩
      have body : put_rpath_loop.body ⟨lo,hi⟩ out off = ok (.cont (⟨j,hi⟩,o1,e)) := by
        simp only [put_rpath_loop.body,next,bind_ok,uncurry,set_,add,wadd,lift]
      unfold put_rpath_loop at run ⊢
      rw [loop.eq_def]
      exact (Straight.pass body _).trans run

/-- LC_RPATH for a path. -/
def command (path : List UInt8) : List UInt8 :=
  fields [(4,0x8000001c),(4,padded 12 path.length),(4,12)] ++ path ++ List.replicate (padded 12 path.length-12-path.length) 0

/-- `put_rpath` writes the command at the cursor and nothing else, and moves the cursor behind it. -/
theorem rpath_exact {out n : Slice Std.U8} {off : Std.Usize} {pre rest : List UInt8} (at_ : At out off pre rest)
    (small : n.val.length + 21 < 2^32) (room : padded 12 n.val.length ≤ rest.length) :
    ∃ out' off', put_rpath out off n = ok (out',off') ∧ At out' off' (pre ++ command (octets n.val)) (rest.drop (padded 12 n.val.length)) := by
  have p_ : padded 12 n.val.length = (12+n.val.length+1+7)/8*8 := rfl
  have len : (Slice.len n).val = n.val.length := by simp
  have cast_ : (UScalar.cast .U32 (Slice.len n) : Std.U32).val = n.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt (by change _ < 2^32; omega)
  obtain ⟨a,add1,wadd1,a_⟩ := Straight.plus32 12#u32 (UScalar.cast .U32 (Slice.len n)) (by rw [cast_]; change 12+_ ≤ _; scalar_tac)
  have a_ : a.val = 12 + n.val.length := by rw [a_,cast_]; rfl
  obtain ⟨b,add2,wadd2,b_⟩ := Straight.plus32 a 1#u32 (by change _+1 ≤ _; scalar_tac)
  have b_ : b.val = 12 + n.val.length + 1 := by rw [b_,a_]; rfl
  obtain ⟨c,align,c_⟩ := align_exact b (by omega)
  have c_ : c.val = padded 12 n.val.length := by rw [c_,b_,p_]
  have wide : (UScalar.cast .Usize c : Std.Usize).val = padded 12 n.val.length := by simpa using c_
  obtain ⟨d,sub1,wsub1,d_⟩ := Straight.minusSize (UScalar.cast .Usize c) 12#usize (by rw [wide]; change 12 ≤ _; omega)
  have d_ : d.val = padded 12 n.val.length - 12 := by rw [d_,wide]; rfl
  obtain ⟨e,sub2,wsub2,e_⟩ := Straight.minusSize d (Slice.len n) (by omega)
  rw [d_,len] at e_
  obtain ⟨o1,f1,w1,at1⟩ := put_exact at_ (Array.to_slice (core.num.U32.to_le_bytes bald_macho_types.LC_RPATH)) (by rw [size32]; omega)
  rw [word32,size32] at at1
  obtain ⟨o2,f2,w2,at2⟩ := put_exact at1 (Array.to_slice (core.num.U32.to_le_bytes c)) (by rw [size32,List.length_drop]; omega)
  rw [word32,size32,List.drop_drop] at at2
  obtain ⟨o3,f3,w3,at3⟩ := put_exact at2 (Array.to_slice (core.num.U32.to_le_bytes 12#u32)) (by rw [size32,List.length_drop]; omega)
  rw [word32,size32,List.drop_drop] at at3
  obtain ⟨o4,f4,w4,at4⟩ := put_exact at3 n (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at at4
  obtain ⟨o5,f5,w5,at5⟩ := zeros_run e e.val 0#usize f4 o4 _ _ (by simp) (by rw [List.length_drop]; omega) at4
  refine ⟨o5,f5,?_,?_⟩
  · simp only [put_rpath,lift,bind_ok,add1,wadd1,add2,wadd2,align,w1,w2,w3,w4,sub1,wsub1,sub2,wsub2,uncurry]
    exact w5
  · have code : bald_macho_types.LC_RPATH.val = 0x8000001c := by
      simp only [bald_macho_types.LC_RPATH,bald_macho_types.LC_REQ_DYLD]; decide
    rw [List.drop_drop,code,c_,e_] at at5
    have : 4+4+4+n.val.length+(padded 12 n.val.length-12-n.val.length) = padded 12 n.val.length := by omega
    rw [this] at at5
    have twelve : (12#u32 : Std.U32).val = 12 := rfl
    rw [twelve] at at5
    simpa [command,fields,List.append_assoc] using at5

/-- That is the reference's command for the same path. -/
theorem rpath_reference (path : String) (b : List UInt8) (spelled : MachoLink.Tables.nameBytes path = .ok b) (small : b.length + 21 < 2^32) :
    MachoLink.Write.namedCommand 0x8000001c [] path = .ok (command b) := by
  have p_ : padded 12 b.length = (12+b.length+1+7)/8*8 := rfl
  have h1 : MachoLink.Tables.record [] = .ok [] := rfl
  have h2 : MachoLink.Tables.record [(4,12)] = .ok (fields [(4,12)]) := fields_record (by simp)
  have rest : (fields [(4,12)] ++ [] ++ b ++ List.replicate (padded 12 b.length-12-b.length) 0).length = padded 12 b.length - 8 := by
    simp [fields]; omega
  have h3 : MachoLink.Tables.record [(4,0x8000001c),(4,padded 12 b.length)] = .ok (fields [(4,0x8000001c),(4,padded 12 b.length)]) :=
    fields_record (by simp; omega)
  have open_ : MachoLink.Write.namedCommand 0x8000001c [] path = MachoLink.Write.command 0x8000001c
      (fields [(4,12)] ++ [] ++ b ++ List.replicate (padded 12 b.length-12-b.length) 0) := by
    unfold MachoLink.Write.namedCommand
    rw [h1,spelled]
    change (MachoLink.Tables.record [(4,12)] >>= fun x => _) = _
    rw [h2]; rfl
  rw [open_,MachoLink.Write.command,rest,show 8+(padded 12 b.length-8) = padded 12 b.length by omega,h3]
  change Except.ok _ = Except.ok _
  simp [command,fields]

#print axioms size_exact
#print axioms rpath_exact
#print axioms rpath_reference

end MachoRpath
