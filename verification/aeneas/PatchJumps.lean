import ElfReplaceArch
import StubBytes

/-! The x86-64 jumps that a patch writes or reads. A stub jumps through its slot, and a moved function leaves a jump to
its body. Both are refused exactly if no 32-bit displacement reaches. A PLT entry names the slot that it loads. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_arch
set_option linter.unusedSimpArgs false

/-- An instruction that ends at `next` reaches `target` with displacement `d`. -/
def Reaches (next : Nat) (d : Int) (target : Nat) : Prop := ((next : Int) + d) % 2^64 = target

/-- The four bytes of a displacement. -/
def disp (d : Std.I32) : List Std.U8 := (core.num.I32.to_le_bytes d).val

private theorem displacement (next target : Std.U64) :
    (∃ d : Std.I32, core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 (core.num.U64.wrapping_sub target next)) = ok (.Ok d) ∧
      Reaches next.val d.val target.val) ∨
    (core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 (core.num.U64.wrapping_sub target next)) = ok (.Err ()) ∧
      ∀ d : Std.I32, ¬ Reaches next.val d.val target.val) := by
  have value : (UScalar.hcast .I64 (core.num.U64.wrapping_sub target next)).val =
      (((2^64 - next.val + target.val) % 2^64 : Nat) : Int).bmod (2^64) := by
    change ((target.bv - next.bv).setWidth 64).toInt = _
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_bmod,BitVec.toNat_sub]
    rfl
  have hn : next.val < 2^64 := next.bv.isLt
  have ht : target.val < 2^64 := target.bv.isLt
  have split := Int.bmod_def (((2^64 - next.val + target.val) % 2^64 : Nat) : Int) (2^64)
  rw [← value] at split
  unfold core.convert.num.TryFromI32I64.try_from Reaches
  generalize UScalar.hcast .I64 (core.num.U64.wrapping_sub target next) = x at split ⊢
  by_cases fits : -2^31 ≤ x.val ∧ x.val < 2^31
  · left
    refine ⟨.ofIntCore x.val fits,by simp only [fits,and_self,_root_.dite_true],?_⟩
    have : (I32.ofIntCore x.val fits).val = x.val := by simp
    rw [this]
    split_ifs at split <;> omega
  · right
    refine ⟨by simp only [fits,_root_.dite_false],fun d h => fits ?_⟩
    have lo : -2^31 ≤ d.val := by scalar_tac
    have hi : d.val < 2^31 := by scalar_tac
    split_ifs at split <;> omega

private theorem after_ (at_ n : Std.U64) (d : Std.I32) (target : Nat) :
    Reaches (core.num.U64.wrapping_add at_ n).val d.val target ↔ Reaches (at_.val + n.val) d.val target := by
  have : (core.num.U64.wrapping_add at_ n).val = (at_.val + n.val) % 2^64 := by
    change (at_.bv + n.bv).toNat = _
    rw [BitVec.toNat_add]; rfl
  unfold Reaches
  rw [this]; omega

private theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (small : v.val.length + s.val.length ≤ 100) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧ r.val = v.val ++ s.val := by
  have room : v.length + s.length ≤ Std.Usize.max := by
    change v.val.length + s.val.length ≤ _
    have : 100 ≤ Std.Usize.max := by scalar_tac
    omega
  obtain ⟨c,run,same⟩ := Straight.result (List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (fun _ _ => rfl))
  unfold alloc.vec.Vec.extend_from_slice
  rw [_root_.dite_eq_left room]
  refine ⟨_,by rw [run]; simp only [bind_ok,bind_tc_ok]; rfl,?_⟩
  simp [same]

private theorem bytes_of {n : Std.Usize} (a : Std.Array Std.U8 n) : a.to_slice.val = a.val := by simp [Array.to_slice]

private theorem vec_of {n : Std.Usize} (a : Std.Array Std.U8 n) : (alloc.slice.Slice.into_vec a.to_slice).val = a.val := by
  simp only [alloc.slice.Slice.into_vec]; exact bytes_of a

private theorem disp_length (d : Std.I32) : (disp d).length = 4 := by simp [disp]

set_option maxRecDepth 4096 in
private theorem stubMessage : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "a stub is out of range") =
    ok "a stub is out of range" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "a stub is out of range" := by rw [← he]; decide +kernel
  rw [h]

set_option maxRecDepth 4096 in
private theorem thunkMessage : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "a thunk is out of range") =
    ok "a thunk is out of range" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "a thunk is out of range" := by rw [← he]; decide +kernel
  rw [h]

/-- `jmp *slot(%rip)` and two bytes of padding. -/
theorem stub_exact (at_ slot : Std.U64) :
    ∃ r, Machine.stub .X86_64 at_ slot = ok r ∧ match r with
      | .Ok code => ∃ d : Std.I32, code.val = [0xff#u8,0x25#u8] ++ disp d ++ [0xcc#u8,0xcc#u8] ∧
          Machine.stub_size .X86_64 = ok 8#u64 ∧ Reaches (at_.val + 6) d.val slot.val
      | .Err _ => ∀ d : Std.I32, ¬ Reaches (at_.val + 6) d.val slot.val := by
  simp only [Machine.stub,lift,bind_ok,bind_tc_ok]
  rcases displacement (core.num.U64.wrapping_add at_ 6#u64) slot with ⟨d,run,hit⟩ | ⟨run,miss⟩
  · obtain ⟨a,first,av⟩ := extend (alloc.slice.Slice.into_vec (Std.Array.make 2#usize [0xff#u8,0x25#u8]).to_slice)
      (core.num.I32.to_le_bytes d).to_slice (by rw [vec_of,bytes_of]; simp)
    obtain ⟨b,second,bv⟩ := extend a (Std.Array.repeat 2#usize 0xcc#u8).to_slice (by rw [av,vec_of,bytes_of,bytes_of]; simp)
    simp only [run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,first,second,bind_ok,bind_tc_ok]
    refine ⟨_,rfl,d,?_,rfl,(after_ at_ 6#u64 d _).mp hit⟩
    rw [bv,av,vec_of,bytes_of,bytes_of]; rfl
  · simp only [run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      Machine.stub.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorShared0Str.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,stubMessage,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,fun d h => miss d ((after_ at_ 6#u64 d _).mpr h)⟩

/-- The jump left behind by a function, after `endbr64` if indirect branches are tracked. -/
theorem thunk_exact (guarded : Bool) (at_ body : Std.U64) :
    ∃ r, Machine.thunk .X86_64 guarded at_ body = ok r ∧ match r with
      | .Ok code => ∃ d : Std.I32, code.val = (if guarded then [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8] else []) ++ [0xe9#u8] ++ disp d ∧
          (∃ n, Machine.thunk_size .X86_64 guarded = ok n ∧ n.val = code.val.length) ∧
          Reaches (at_.val + code.val.length) d.val body.val
      | .Err _ => ∀ d : Std.I32, ¬ Reaches (at_.val + if guarded then 9 else 5) d.val body.val := by
  obtain ⟨n,size,nv⟩ : ∃ n, Machine.thunk_size .X86_64 guarded = ok n ∧ n.val = if guarded then 9 else 5 := by
    cases guarded
    · exact ⟨5#u64,rfl,rfl⟩
    · exact ⟨9#u64,rfl,rfl⟩
  obtain ⟨p,pad,pv⟩ : ∃ p : alloc.vec.Vec Std.U8, (if guarded then
        (do let y ← lift (Std.Array.to_slice (Array.make 4#usize [243#u8,15#u8,30#u8,250#u8] : Std.Array Std.U8 4#usize))
            ok (alloc.slice.Slice.into_vec y))
      else ok (alloc.vec.Vec.new Std.U8) : Result (alloc.vec.Vec Std.U8)) = ok p ∧
      p.val = if guarded then [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8] else [] := by
    cases guarded
    · exact ⟨_,rfl,rfl⟩
    · exact ⟨alloc.slice.Slice.into_vec (Array.make 4#usize [243#u8,15#u8,30#u8,250#u8]).to_slice,by simp only [ite_true,lift,bind_ok,bind_tc_ok],by rw [vec_of]; rfl⟩
  have small : p.val.length ≤ 4 := by rw [pv]; cases guarded <;> simp
  have big : 100 ≤ Std.Usize.max := by scalar_tac
  simp only [Machine.thunk,size,lift,bind_ok,bind_tc_ok]
  rcases displacement (core.num.U64.wrapping_add at_ n) body with ⟨d,run,hit⟩ | ⟨run,miss⟩
  · obtain ⟨a,first,av⟩ := Straight.result (alloc.vec.Vec.push_spec p 0xe9#u8 (by omega))
    obtain ⟨b,second,bv⟩ := extend a (core.num.I32.to_le_bytes d).to_slice (by rw [av,bytes_of]; simp; omega)
    have bytes : b.val = (if guarded then [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8] else []) ++ [0xe9#u8] ++ disp d := by
      rw [bv,av,pv,bytes_of]; rfl
    have len : n.val = b.val.length := by
      rw [nv,bytes,List.length_append,List.length_append,disp_length]; cases guarded <;> rfl
    simp only [lift,bind_ok,bind_tc_ok] at pad
    simp only [run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,pad,first,second,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,d,bytes,⟨n,rfl,len⟩,by rw [← len]; exact (after_ at_ n d _).mp hit⟩
  · simp only [run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      Machine.thunk.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorShared0Str.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,thunkMessage,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,fun d h => miss d ((after_ at_ n d _).mpr (by rw [nv]; exact h))⟩

/-- Where the displacement of an entry's jump is. Both long forms start with `endbr64`, and the longest then loads the
index of a lazily bound entry into r11. -/
def operand (l : List Std.U8) : Option Nat :=
  if [0xff#u8,0x25#u8] <+: l then some 2
  else if [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0xff#u8,0x25#u8] <+: l then some 6
  else if [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0x41#u8,0xbb#u8] <+: l ∧ (l.drop 10).take 2 = [0xff#u8,0x25#u8] then some 12
  else none

private theorem prefixed (s : Slice Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 s a.to_slice = ok (decide (a.val <+: s.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) :=
    List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)
  refine List.isPrefixOf_iff_prefix.trans (Iff.trans ?_ decide_eq_true_iff.symm)
  rw [bytes_of]
  refine List.prefix_iff_eq_take.trans (Iff.trans ?_ List.prefix_iff_eq_take.symm)
  rw [List.length_map,← List.map_take]
  exact inj.eq_iff

/-- The two bytes at `j` are compared with the opcode. -/
private theorem opcode (entry : Std.Array Std.U8 16#usize) (j i : Std.Usize) (next : i.val = j.val + 2) (fit : i.val ≤ 16) :
    ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) entry.to_slice ⟨j,i⟩ = ok o ∧
      core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared
        (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))) o (some (Array.make 2#usize [255#u8,37#u8]).to_slice) =
        ok (decide ((entry.val.drop j.val).take 2 ≠ [0xff#u8,0x25#u8])) := by
  have len : entry.to_slice.val.length = 16 := by rw [bytes_of]; simp
  have in_ : j ≤ i ∧ i ≤ entry.to_slice.length := ⟨by scalar_tac,by change i.val ≤ entry.to_slice.val.length; omega⟩
  refine ⟨some (.from (entry.to_slice.val.slice j.val i.val) (by scalar_tac)),?_,?_⟩
  · simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,in_,and_self,ite_true]
  · have same := core.slice.cmp.PartialEqSlice.eq_u8 (.from (entry.to_slice.val.slice j.val i.val) (by scalar_tac))
      (Array.make 2#usize [255#u8,37#u8]).to_slice
    simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,same,bind_ok,bind_tc_ok]
    simp only [core.cmp.impls.PartialEqShared.eq,same,bind_ok,bind_tc_ok]
    refine congrArg ok (decide_eq_decide.mpr (not_congr (beq_iff_eq.trans ?_)))
    have inj : Function.Injective (List.map (UScalar.val (ty := .U8))) :=
      List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)
    refine inj.eq_iff.trans ?_
    simp only [bytes_of,Slice.from_val,List.slice,next,Nat.add_sub_cancel_left]
    exact Iff.rfl

/-- The displacement at `i` and the sum that follows it. -/
private theorem loaded (entry : Std.Array Std.U8 16#usize) (at_ : Std.U64) (i k : Std.Usize) (next : k.val = i.val + 4) (fit : k.val ≤ 16) :
    ∃ s a, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) entry ⟨i,k⟩ = ok s ∧
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok a) ∧
      Reaches (at_.val + i.val + 4) (Stub.signed ((entry.val.drop i.val).take 4)) (core.num.U64.wrapping_add
        (core.num.U64.wrapping_add at_ (UScalar.cast .U64 k)) (IScalar.hcast .U64 (IScalar.cast .I64 (core.num.I32.from_le_bytes a)))).val := by
  have len : entry.to_slice.val.length = 16 := by rw [bytes_of]; simp
  obtain ⟨s,cut,sv⟩ := Stub.middle entry.to_slice i k (by omega) (by omega)
  have four : k.val - i.val = 4 := by omega
  rw [bytes_of,four] at sv
  obtain ⟨a,copy,av⟩ := Stub.four s (by rw [sv]; simp; omega)
  refine ⟨s,a,cut,copy,?_⟩
  have value : (core.num.I32.from_le_bytes a).val = Stub.signed ((entry.val.drop i.val).take 4) := by rw [Stub.offset32,av,sv]
  rw [← value]
  generalize core.num.I32.from_le_bytes a = d
  have wide : (UScalar.cast .U64 k).val = k.val := by
    change (k.bv.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by change k.val < _; omega)
  unfold Reaches
  simp [wide,U64.size,U64.numBits]
  omega

/-- An entry names the slot which its jump loads, and any other bytes name none. -/
theorem entry_slot_exact (entry : Std.Array Std.U8 16#usize) (at_ : Std.U64) :
    ∃ r, Machine.entry_slot .X86_64 entry at_ = ok r ∧ match operand entry.val with
      | none => r = none
      | some k => ∃ slot, r = some slot ∧ Reaches (at_.val + k + 4) (Stub.signed ((entry.val.drop k).take 4)) slot.val := by
  obtain ⟨n12,a12,w12,v12⟩ := Straight.plusSize 10#usize 2#usize (by scalar_tac)
  obtain ⟨n16,a16,w16,v16⟩ := Straight.plusSize 10#usize 6#usize (by scalar_tac)
  obtain ⟨n6,a6,w6,v6⟩ := Straight.plusSize 4#usize 2#usize (by scalar_tac)
  obtain ⟨n10,a10,w10,v10⟩ := Straight.plusSize 4#usize 6#usize (by scalar_tac)
  obtain ⟨n2,a2,w2,v2⟩ := Straight.plusSize 0#usize 2#usize (by scalar_tac)
  obtain ⟨m6,b6,x6,y6⟩ := Straight.plusSize 0#usize 6#usize (by scalar_tac)
  change n12.val = 12 at v12
  change n16.val = 16 at v16
  change n6.val = 6 at v6
  change n10.val = 10 at v10
  change n2.val = 2 at v2
  change m6.val = 6 at y6
  obtain ⟨o1,get1,ne1⟩ := opcode entry 10#usize n12 v12 (by omega)
  obtain ⟨o2,get2,ne2⟩ := opcode entry 4#usize n6 v6 (by omega)
  obtain ⟨o3,get3,ne3⟩ := opcode entry 0#usize n2 v2 (by omega)
  obtain ⟨s1,d1,cut1,copy1,hit1⟩ := loaded entry at_ n12 n16 (by omega) (by omega)
  obtain ⟨s2,d2,cut2,copy2,hit2⟩ := loaded entry at_ n6 n10 (by omega) (by omega)
  obtain ⟨s3,d3,cut3,copy3,hit3⟩ := loaded entry at_ n2 m6 (by omega) (by omega)
  change _ = ok (decide ((entry.val.drop 10).take 2 ≠ _)) at ne1
  change _ = ok (decide ((entry.val.drop 4).take 2 ≠ _)) at ne2
  change _ = ok (decide ((entry.val.drop 0).take 2 ≠ _)) at ne3
  have p1 := prefixed entry.to_slice (Array.make 6#usize [243#u8,15#u8,30#u8,250#u8,65#u8,187#u8])
  have p2 := prefixed entry.to_slice (Array.make 6#usize [243#u8,15#u8,30#u8,250#u8,255#u8,37#u8])
  have p3 := prefixed entry.to_slice (Array.make 2#usize [255#u8,37#u8])
  simp only [bytes_of] at p1 p2 p3
  change _ = ok (decide ([0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0x41#u8,0xbb#u8] <+: entry.val)) at p1
  change _ = ok (decide ([0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0xff#u8,0x25#u8] <+: entry.val)) at p2
  change _ = ok (decide ([0xff#u8,0x25#u8] <+: entry.val)) at p3
  simp only [Machine.entry_slot,lift,bind_ok,bind_tc_ok,p1,p2,p3,a12,w12,a16,w16,a6,w6,a10,w10,a2,w2,b6,x6,
    get1,ne1,get2,ne2,get3,ne3,cut1,copy1,cut2,copy2,cut3,copy3,core.result.Result.ok,core.option.Try.branch]
  unfold operand
  rw [v12] at hit1; rw [v6] at hit2; rw [v2] at hit3
  by_cases long : [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0x41#u8,0xbb#u8] <+: entry.val
  · have a : ¬ [0xff#u8,0x25#u8] <+: entry.val := by
      intro h; obtain ⟨x,e⟩ := long; obtain ⟨y,f⟩ := h; rw [← e] at f; simp at f
    have b : ¬ [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0xff#u8,0x25#u8] <+: entry.val := by
      intro h; obtain ⟨x,e⟩ := long; obtain ⟨y,f⟩ := h; rw [← e] at f; simp at f
    by_cases jump : (entry.val.drop 10).take 2 = [0xff#u8,0x25#u8]
    · simp only [decide_true,decide_false,ite_true,ite_false,ne_eq,not_true,not_false_eq_true,Bool.false_eq_true,and_self,and_true,and_false,false_and,long,a,b,jump]
      exact ⟨_,rfl,_,rfl,hit1⟩
    · simp only [decide_true,decide_false,ite_true,ite_false,ne_eq,not_true,not_false_eq_true,Bool.false_eq_true,and_self,and_true,and_false,false_and,long,a,b,jump]
      exact ⟨_,rfl,rfl⟩
  by_cases mid : [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0xff#u8,0x25#u8] <+: entry.val
  · have a : ¬ [0xff#u8,0x25#u8] <+: entry.val := by
      intro h; obtain ⟨x,e⟩ := mid; obtain ⟨y,f⟩ := h; rw [← e] at f; simp at f
    have jump : (entry.val.drop 4).take 2 = [0xff#u8,0x25#u8] := by obtain ⟨x,e⟩ := mid; rw [← e]; rfl
    simp only [decide_true,decide_false,ite_true,ite_false,ne_eq,not_true,not_false_eq_true,Bool.false_eq_true,and_self,and_true,and_false,false_and,long,mid,a,jump]
    exact ⟨_,rfl,_,rfl,hit2⟩
  by_cases near : [0xff#u8,0x25#u8] <+: entry.val
  · have jump : (entry.val.drop 0).take 2 = [0xff#u8,0x25#u8] := by obtain ⟨x,e⟩ := near; rw [← e]; rfl
    simp only [decide_true,decide_false,ite_true,ite_false,ne_eq,not_true,not_false_eq_true,Bool.false_eq_true,and_self,and_true,and_false,false_and,long,mid,near,jump]
    exact ⟨_,rfl,_,rfl,hit3⟩
  · simp only [decide_true,decide_false,ite_true,ite_false,ne_eq,not_true,not_false_eq_true,Bool.false_eq_true,and_self,and_true,and_false,false_and,long,mid,near]
    exact ⟨_,rfl,rfl⟩

#print axioms stub_exact
#print axioms thunk_exact
#print axioms entry_slot_exact
end bald_elf_replace_arch
