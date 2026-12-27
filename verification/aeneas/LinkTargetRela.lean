import RelaInput.Funs
import Control_bald_elf_abi
import RelrInput

/-! Cargo translation of the replacement linker's RELA reader and
per-symbol lookup. Check the memory model against rustc's layout. -/
open Aeneas Aeneas.Std Result Relr.Extracted
open bald_elf_replace_elf
namespace LinkReference.Binding
open Reader
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem rela_layout : Control_bald_elf_abi.layout_Rela =
    ⟨"bald_elf_abi::Rela","x86_64-unknown-linux-gnu",24,1,
      [("r_offset",0),("r_info",8),("r_addend",16)]⟩ := by decide +kernel

theorem pod_copy (s : Slice Std.U8) (len : s.val.length = 24) :
    let offsets := Control_bald_elf_abi.layout_Rela.fields.map Prod.snd
    let word := fun i => nativeWord s (offsets[i]?.getD s.val.length)
    bald_elf_replace_elf.core.mem.size_of bald_elf_abi.Rela =
      ok 24#usize ∧ (24#usize).val = Control_bald_elf_abi.layout_Rela.size ∧
    bytemuck.pod_read_unaligned
      (bytemuck.anybitpattern.AnyBitPattern.Blanket bald_elf_abi.Rela.Insts.BytemuckPodPod) s =
      ok ⟨⟨word 0⟩,⟨word 1⟩,⟨word 2⟩⟩ := by
  simp only [bald_elf_replace_elf.core.mem.size_of,bytemuck.pod_read_unaligned,rela_layout,
    _root_.dite_true, _root_.ite_true,len]
  exact ⟨trivial, by simp, rfl⟩

private theorem nativeField (s : Slice Std.U8) (p : Nat) :
    (nativeWord s p).toNat = field s p 8 := by
  rw [nativeWord, BitVec.toNat_setWidth, Reader.little, Nat.mod_eq_of_lt]
  · simp [field,Function.comp_def]
  · simpa [field,Function.comp_def] using
      (show field s p 8 < 2^64 from fieldBound s p 8)

private theorem symEq (r : bald_elf_abi.Rela) : bald_elf_abi.Rela.impl.sym r = ok (scalar (r.r_info.val / 2^32)) := by
  let x : Std.U64 := ⟨r.r_info.bv >>> 32⟩
  have eq : x.val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hi : r.r_info.val < 2^64 := r.r_info.bv.isLt
  -- The shift count is strictly below the ELF64 word width in both translations.
  have shift : (r.r_info >>> 32#i32 : Result Std.U64) = ok x ∧
      lift (Std.U64.wrapping_shr r.r_info (IScalar.hcast .U32 32#i32)) = ok x := ⟨rfl,rfl⟩
  simp [bald_elf_abi.Rela.impl.sym, shift, narrow32 x (by omega), eq, core.result.Result.expect]

private theorem typeEq (r : bald_elf_abi.Rela) : bald_elf_abi.Rela.impl.rtype r = ok (scalar (r.r_info.val % 2^32)) := by
  let x := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX
  have eq : x.val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have h : x.val < 2^32 := by omega
  simp only [bald_elf_abi.Rela.impl.rtype, lift, bind_ok]
  rw [narrow32 x h, bind_ok, eq]
  rfl

private theorem sliceEq (s : Slice Std.U8) (p : Std.Usize) :
    bald_binary_read.slice s p 24#usize = ok (Reader.window s p.val 24) := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec p 24#usize
  cases h : Std.Usize.checked_add p 24#usize with
  | none =>
    rw [h] at add
    simp at add
    simp [bald_binary_read.slice, bald_binary_read.range_end, lift, h, core.option.Option.filter, core.option.Try.branch,
      core.option.FromResidual.from_residual, Reader.window, show ¬p.val + 24 ≤ s.val.length by omega]
  | some x =>
    rw [h] at add
    have e : x.val = p.val + 24 := by simpa using add.2.1
    simp [bald_binary_read.slice, bald_binary_read.range_end, lift, h, core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch, core.option.FromResidual.from_residual, Reader.window, e,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, List.slice]
    split_ifs <;> simp_all

def rowValues (s : Slice Std.U8) (p : Nat) : Rela :=
  { offset := scalar (field s p 8)
    kind := scalar (field s (p+8) 4)
    sym := scalar (field s (p+12) 4)
    addend := ⟨BitVec.ofNat 64 (field s (p+16) 8)⟩ }

theorem unpack (s : Slice Std.U8) (len : s.val.length = 24) :
    Rela.impl.from_le (copyRela s) = ok (rowValues s 0) := by
  have unpacked : field s 8 8 = field s 8 4 + 2^32 * field s 12 4 := split64 s 8 (by omega)
  have first : field s 8 4 < 2^32 := fieldBound _ _ 4
  have infoEq : (copyRela s).r_info.val = field s 8 8 := nativeField s 8
  have kind : (copyRela s).r_info.val % 2^32 = field s 8 4 := by omega
  have sym : (copyRela s).r_info.val / 2^32 = field s 12 4 := by omega
  have word (pos : Nat) : nativeWord s pos = BitVec.ofNat 64 (field s pos 8) := by
    rw [← nativeField,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have native : Rela.impl.from_le (copyRela s) =
      Rela.Insts.CoreConvertFromRela.from (copyRela s) := by
    simp [Rela.impl.from_le, core.num.U64.native_identity, core.num.I64.native_identity,lift]
  simp only [native,Rela.Insts.CoreConvertFromRela.from,symEq,typeEq,bind_ok,kind,sym]
  simp only [rowValues,copyRela,word,Nat.zero_add,scalar]
  rfl

theorem read_rela (s : Slice Std.U8) (p : Std.Usize) :
    Rela.impl.read s p = ok (if p.val + 24 ≤ s.val.length then some (rowValues s p.val) else none) := by
  have size : bald_elf_replace_elf.core.mem.size_of bald_elf_abi.Rela = ok 24#usize := by
    simp [bald_elf_replace_elf.core.mem.size_of]
  simp only [Rela.impl.read,bald_binary_read.pod,size,bind_ok,sliceEq,Reader.window]
  split
  · rename_i h
    let part := (s.val.drop p.val).take 24
    have len : part.length = 24 := by simp [part]; omega
    let data : Slice Std.U8 := Slice.from part (by rw [len]; scalar_tac)
    have eq : rowValues data 0 = rowValues s p.val := by
      have fields (i n : Nat) (fits : i + n ≤ 24) :
          field data i n = field s (p.val+i) n := by
        simp [field,data,part,List.drop_take,List.drop_drop,List.take_take,
          show n ≤ 24 - i by omega]
      simp [rowValues,fields 0 8 (by decide),fields 8 4 (by decide),fields 12 4 (by decide),
        fields 16 8 (by decide)]
    have raw : bytemuck.pod_read_unaligned (bytemuck.anybitpattern.AnyBitPattern.Blanket
        bald_elf_abi.Rela.Insts.BytemuckPodPod) data = ok (copyRela data) :=
      (pod_copy data (by simp [data,len])).2.2
    have conv := unpack data (by simp [data,len])
    unfold data part at raw conv eq
    simp [core.option.Try.branch,raw,core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleRelaRela.call_once,conv,eq]
  · simp [core.option.Try.branch,core.option.FromResidual.from_residual,core.option.Option.map]

/-- Resolution includes out-of-range and explicitly missing targets. -/
theorem rela_resolve {T : Type} (copy : core.marker.Copy T) (r : Rela)
    (ts : Slice (Option T)) :
    Rela.impl.resolve copy r ts = ok ((ts.val[r.sym.val]?.join).map fun t =>
      ((r.kind,r.offset,r.addend),t)) := by
  have idx : (UScalar.cast .Usize r.sym).val = r.sym.val := by scalar_tac
  simp [Rela.impl.resolve,lift,core.slice.Slice.get,core.slice.index.Usize.get,
    idx,core.option.Option.copied,core.option.OptionOption.flatten,core.option.Try.branch,
    core.option.FromResidual.from_residual]
  cases h : ts.val[r.sym.val]? with
  | none => simp
  | some t => cases t <;> simp

end LinkReference.Binding
