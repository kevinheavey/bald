import MachoWriteAt
import MachoCommands
import MachoLinkWriteCommand

/-! The load command of a run path. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoOctets (octets)
open MachoWriteAt
open bald_macho_commands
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

private theorem zeros_run {out : Slice Std.U8} {off n : Std.Usize} {pre rest : List UInt8} (at_ : At out off pre rest) (room : n.val ≤ rest.length) :
    ∃ out' off', put_zeros out off n = ok (out',off') ∧ At out' off' (pre ++ List.replicate n.val 0) (rest.drop n.val) := by
  have long : out.val.length = pre.length + rest.length := by simpa using congrArg List.length at_.1
  have top : out.val.length ≤ Std.Usize.max := out.property
  have off_ := at_.2
  obtain ⟨e,add,wadd,e_⟩ := Straight.plusSize off n (by omega)
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨off,e⟩ out
      (by change off.val ≤ e.val; omega) (by change e.val ≤ out.val.length; omega))
  have len : s.val.length = e.val-off.val := len
  obtain ⟨w,fill,_,w_⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp [core.clone.CloneU8]))
  have w_ : w.val = List.replicate n.val 0#u8 := by rw [w_]; congr 1; change s.val.length = _; omega
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = ok (s,back) := cut
  refine ⟨back w,e,by simp only [put_zeros,add,wadd,lift,bind_ok,cut,uncurry,fill],?_,by simp; omega⟩
  rw [put,Slice.setSlice!_val]
  change octets (List.setSlice! out.val off.val w.val) = _
  have fits : min w.val.length (out.val.length-off.val) = w.val.length := by rw [w_]; simp; omega
  simp only [List.setSlice!,fits,List.take_length,octets,List.map_append,List.map_take,List.map_drop]
  rw [show out.val.map MachoOctets.octet = pre ++ rest from at_.1,off_,List.take_left' rfl,List.drop_append,w_,List.map_replicate,show MachoOctets.octet 0#u8 = 0 from rfl]
  simp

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
  obtain ⟨o5,f5,w5,at5⟩ := zeros_run (n := e) at4 (by rw [List.length_drop]; omega)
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
