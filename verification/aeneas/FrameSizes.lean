import FrameMixed
import FrameParsed
import FramePc

/-! What the walk of `bald-eh-frame-collect` learns from a header and a frame description of any encoding: the encoding that the output
gets, whether the described code is empty, and the relocation at its address. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
open SystemLink.Frames (pointerSize)
open FrameParsed (Shipped offsets targets)
namespace FrameSizes
set_option maxRecDepth 4000

/-! ## The size of the code -/

private theorem none_there (s : Slice Std.U8) (i n : Std.Usize) (out : s.val.length < i.val+n.val) :
    _root_.bald_eh_frame_pc_begin.bald_binary_read.slice s i n = ok none := by
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => simp [_root_.bald_eh_frame_pc_begin.bald_binary_read.slice,_root_.bald_eh_frame_pc_begin.bald_binary_read.range_end,lift,h,core.option.Try.branch,
      core.option.Option.filter,core.option.FromResidual.from_residual]
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    simp [_root_.bald_eh_frame_pc_begin.bald_binary_read.slice,_root_.bald_eh_frame_pc_begin.bald_binary_read.range_end,lift,h,core.option.Option.filter,
      _root_.bald_eh_frame_pc_begin.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch,core.option.FromResidual.from_residual,eq,show ¬(i.val+n.val ≤ s.val.length) by omega]

private theorem word64 (s : Slice Std.U8) (i : Std.Usize) : ∃ v, _root_.bald_eh_frame_pc_begin.bald_binary_read.read_u64_le s i = ok v ∧ (s.val.length < i.val+8 → v = none) := by
  by_cases fit : i.val+8 ≤ s.val.length
  · obtain ⟨v,run,_⟩ := FramePc.read64 s i fit
    exact ⟨_,run,by omega⟩
  · refine ⟨none,?_,fun _ => rfl⟩
    simp [_root_.bald_eh_frame_pc_begin.bald_binary_read.read_u64_le,none_there s i 8#usize (by simp; omega),core.option.Try.branch,core.option.FromResidual.from_residual]

private theorem word32 (s : Slice Std.U8) (i : Std.Usize) : ∃ v, _root_.bald_eh_frame_pc_begin.bald_binary_read.read_u32_le s i = ok v ∧ (s.val.length < i.val+4 → v = none) := by
  by_cases fit : i.val+4 ≤ s.val.length
  · obtain ⟨v,run,_⟩ := FramePc.read32 s i fit
    exact ⟨_,run,by omega⟩
  · refine ⟨none,?_,fun _ => rfl⟩
    simp [_root_.bald_eh_frame_pc_begin.bald_binary_read.read_u32_le,none_there s i 4#usize (by simp; omega),core.option.Try.branch,core.option.FromResidual.from_residual]

private theorem word16 (s : Slice Std.U8) (i : Std.Usize) : ∃ v, _root_.bald_eh_frame_pc_begin.bald_binary_read.read_u16_le s i = ok v ∧ (s.val.length < i.val+2 → v = none) := by
  by_cases fit : i.val+2 ≤ s.val.length
  · obtain ⟨v,run,_⟩ := FramePc.read16 s i fit
    exact ⟨_,run,by omega⟩
  · refine ⟨none,?_,fun _ => rfl⟩
    simp [_root_.bald_eh_frame_pc_begin.bald_binary_read.read_u16_le,none_there s i 2#usize (by simp; omega),core.option.Try.branch,core.option.FromResidual.from_residual]

theorem low (enc : Std.U8) : (enc &&& 15#u8).val = enc.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod enc.val 4

open _root_.bald_eh_frame_pc_begin in
/-- The size of the code can be read or not. If the Lean linker reads one, only an empty size is empty here. -/
theorem ranged (s : Slice Std.U8) (record : Std.Usize) (enc : Std.U8) (room : record.val+16 ≤ Std.Usize.max) :
    ∃ v, range_extent s record enc false false = ok v ∧
      ∀ size, SystemLink.Frames.extent (LinkBytes.bytes s.val) enc.val (record.val+8) = .ok size → v = some 0#u64 → size = 0 := by
  obtain ⟨p,plus,wrap,pis⟩ := Straight.plusSize record 8#usize (by change _+8 ≤ _; omega)
  change p.val = record.val+8 at pis
  have ends (k : Std.Usize) (h : k.val ≤ 8) : ∃ q, p+k = ok q ∧ Std.Usize.wrapping_add p k = q ∧ q.val = record.val+8+k.val := by
    obtain ⟨q,a,b,c⟩ := Straight.plusSize p k (by omega)
    exact ⟨q,a,b,by omega⟩
  obtain ⟨q8,plus8,wrap8,is8⟩ := ends 8#usize (by simp)
  obtain ⟨q4,plus4,wrap4,is4⟩ := ends 4#usize (by simp)
  obtain ⟨q2,plus2,wrap2,is2⟩ := ends 2#usize (by simp)
  simp only [show (8#usize : Std.Usize).val = 8 from rfl] at is8
  simp only [show (4#usize : Std.Usize).val = 4 from rfl] at is4
  simp only [show (2#usize : Std.Usize).val = 2 from rfl] at is2
  obtain ⟨v8,run8,none8⟩ := word64 s q8
  obtain ⟨v4,run4,none4⟩ := word32 s q4
  obtain ⟨v2,run2,none2⟩ := word16 s q2
  have both := And.intro (And.intro plus wrap) (And.intro (And.intro plus8 wrap8) (And.intro (And.intro plus4 wrap4) (And.intro plus2 wrap2)))
  have total : ∃ v, range_extent s record enc false false = ok v ∧ ∀ n, pointerSize .x86 enc.val = some n → s.val.length < record.val+8+2*n → v = none := by
    have is := low enc
    have small : (enc &&& 15#u8).val < 16 := by rw [is]; omega
    simp only [range_extent,lift,bind_ok,both,Bool.false_eq_true,ite_false]
    generalize enc &&& 15#u8 = i at is small
    obtain ⟨k,isk⟩ : ∃ k, i.val = k := ⟨_,rfl⟩
    have at_ (m : Std.U8) (e : k = m.val) : i = m := UScalar.eq_of_val_eq (isk.trans e)
    have mod : enc.val%16 = k := by omega
    rw [isk] at small
    clear is
    have got8 : ∃ v, core.option.Option.map range_extent.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 v8 false = ok v ∧ (v8 = none → v = none) := by
      cases v8 <;> simp [core.option.Option.map,range_extent.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
    have got4 : ∃ v, core.option.Option.map range_extent.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 v4 false = ok v ∧ (v4 = none → v = none) := by
      cases v4 <;> simp [core.option.Option.map,range_extent.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once]
    have got2 : ∃ v, core.option.Option.map range_extent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64 v2 false = ok v ∧ (v2 = none → v = none) := by
      cases v2 <;> simp [core.option.Option.map,range_extent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once]
    obtain ⟨w8,map8,out8⟩ := got8
    obtain ⟨w4,map4,out4⟩ := got4
    obtain ⟨w2,map2,out2⟩ := got2
    have word_ : SystemLink.Machine.x86.word = 8 := rfl
    have got8 : (do let o ← bald_binary_read.read_u64_le s q8; core.option.Option.map range_extent.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 o false) = ok w8 := by simp only [run8,bind_ok,map8]
    have got4 : (do let o ← bald_binary_read.read_u32_le s q4; core.option.Option.map range_extent.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 o false) = ok w4 := by simp only [run4,bind_ok,map4]
    have got2 : (do let o ← bald_binary_read.read_u16_le s q2; core.option.Option.map range_extent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64 o false) = ok w2 := by simp only [run2,bind_ok,map2]
    interval_cases k
    · rw [at_ 0#u8 rfl]
      refine ⟨w8,got8,fun n w l => out8 (none8 ?_)⟩
      simp [pointerSize,mod,word_] at w; omega
    · rw [at_ 1#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 2#u8 rfl]
      refine ⟨w2,got2,fun n w l => out2 (none2 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 3#u8 rfl]
      refine ⟨w4,got4,fun n w l => out4 (none4 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 4#u8 rfl]
      refine ⟨w8,got8,fun n w l => out8 (none8 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 5#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 6#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 7#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 8#u8 rfl]
      refine ⟨w8,got8,fun n w l => out8 (none8 ?_)⟩
      simp [pointerSize,mod] at w
    · rw [at_ 9#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 10#u8 rfl]
      refine ⟨w2,got2,fun n w l => out2 (none2 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 11#u8 rfl]
      refine ⟨w4,got4,fun n w l => out4 (none4 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 12#u8 rfl]
      refine ⟨w8,got8,fun n w l => out8 (none8 ?_)⟩
      simp [pointerSize,mod] at w; omega
    · rw [at_ 13#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 14#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
    · rw [at_ 15#u8 rfl]
      exact ⟨none,rfl,fun _ _ _ => rfl⟩
  obtain ⟨v,run,out⟩ := total
  refine ⟨v,run,fun size read zero => ?_⟩
  cases width : pointerSize .x86 enc.val with
  | none => simp [SystemLink.Frames.extent,width,throw,throwThe,MonadExceptOf.throw] at read
  | some n =>
    by_cases fit : record.val+8+2*n ≤ s.val.length
    · obtain ⟨w,run',is⟩ := FramePc.covers s record enc size n read width fit
      rw [run] at run'
      simp only [ok.injEq] at run'
      rw [zero] at run'
      cases run'
      simpa using is.symm
    · rw [out n width (by omega)] at zero; cases zero

/-! ## Encodings -/

/-- An address of eight bytes, which GNU ld converts to a distance in position-independent output. -/
def native (raw : Std.U8) : Bool := raw.val%16 = 0 ∨ raw.val%16 = 8 ∨ raw.val%16 = 4 ∨ raw.val%16 = 12

/-- The encoding of the output, and whether it differs from that of the input. -/
def converted (pic : Bool) (raw : Std.U8) : Std.U8 × Bool :=
  if pic = true ∧ raw &&& 112#u8 = 0#u8 ∧ native raw = true then (if raw &&& 127#u8 = 0#u8 then (raw &&& 128#u8) ||| 28#u8 else raw ||| 16#u8,true)
  else (raw,false)

private theorem step {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β} (one : x = ok a) (rest : f a = r) : (do let b ← x; f b) = r := by
  rw [one,bind_ok]; exact rest

theorem pointers_ok (b : Slice Std.U8) (raw : Std.U8) (read : _root_.bald_eh_frame_read.augmentation.fde_encoding b 8#usize .All = ok (.Ok raw))
    (glob : Std.Usize) (p : bald_eh_frame_policy.Policy) (gnu : p.lld = false) (found : Found) :
    ∃ found', walk.pointers (σ := Shipped) b ⟨false,false,glob⟩ p found = ok (.Ok (converted p.pic raw),found') ∧
      FrameMixed.Marks (converted p.pic raw).2 found found' := by
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain rfl : lld = false := gnu
  refine ⟨{found with relative := found.relative || (converted pic raw).2},?_,rfl,rfl,rfl⟩
  have run : bald_eh_frame_collect.bald_eh_frame_read.augmentation.fde_encoding (σ := Shipped) b 8#usize .All = ok (.Ok raw) := read
  have is := low raw
  have small : (raw &&& 15#u8).val < 16 := by rw [is]; omega
  have wide : native raw = decide ((raw &&& 15#u8).val ∈ [0,8,4,12]) := by simp [native,is]
  simp only [walk.pointers,Bool.false_eq_true,ite_false,run,bind_ok,lift,converted,wide]
  clear wide
  generalize raw &&& 15#u8 = i at is small ⊢
  obtain ⟨k,isk⟩ : ∃ k, i.val = k := ⟨_,rfl⟩
  have at_ (m : Std.U8) (e : k = m.val) : i = m := UScalar.eq_of_val_eq (isk.trans e)
  rw [isk] at small ⊢
  clear is isk
  cases pic <;> by_cases mode : raw &&& 112#u8 = 0#u8 <;> by_cases none_ : raw &&& 127#u8 = 0#u8 <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,mode,none_,bind_ok,true_and,false_and]
  all_goals interval_cases k
  all_goals try (obtain rfl := at_ 0#u8 rfl; exact step (a := true) rfl (step (a := true) rfl rfl))
  all_goals try (obtain rfl := at_ 1#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 2#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 3#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 4#u8 rfl; exact step (a := false) rfl (step (a := true) rfl rfl))
  all_goals try (obtain rfl := at_ 5#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 6#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 7#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 8#u8 rfl; exact step (a := true) rfl (step (a := true) rfl rfl))
  all_goals try (obtain rfl := at_ 9#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 10#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 11#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 12#u8 rfl; exact step (a := false) rfl (step (a := true) rfl rfl))
  all_goals try (obtain rfl := at_ 13#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals try (obtain rfl := at_ 14#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))
  all_goals (obtain rfl := at_ 15#u8 rfl; exact step (a := false) rfl (step (a := false) rfl rfl))

theorem pointers_err (b : Slice Std.U8) (e : _root_.bald_eh_frame_read.augmentation.CieError)
    (read : _root_.bald_eh_frame_read.augmentation.fde_encoding b 8#usize .All = ok (.Err e))
    (glob : Std.Usize) (p : bald_eh_frame_policy.Policy) (gnu : p.lld = false) (found : Found) :
    ∃ err found', walk.pointers (σ := Shipped) b ⟨false,false,glob⟩ p found = ok (.Err err,found') := by
  obtain ⟨lld,pic,header,implied⟩ := p
  obtain rfl : lld = false := gnu
  have run : bald_eh_frame_collect.bald_eh_frame_read.augmentation.fde_encoding (σ := Shipped) b 8#usize .All = ok (.Err e) := read
  have error : cie_error (σ := Shipped) e = ok () := rfl
  simp only [walk.pointers,Bool.false_eq_true,ite_false,run,bind_ok,error]
  exact ⟨_,_,rfl⟩

/-- The conversion keeps the width, so the Lean linker reads the same size with either encoding. -/
theorem same_size (pic : Bool) (raw : Std.U8) (b : ByteArray) (p size : Nat) (read : SystemLink.Frames.extent b raw.val p = .ok size) :
    SystemLink.Frames.extent b (converted pic raw).1.val p = .ok size := by
  have word_ : SystemLink.Machine.x86.word = 8 := rfl
  have or_ : ∀ b : BitVec 8, (b ||| 16#8) &&& 15#8 = b &&& 15#8 := by decide
  have full : ∀ b : BitVec 8, ((b &&& 128#8) ||| 28#8) &&& 15#8 = 12#8 := by decide
  have zero : ∀ b : BitVec 8, b &&& 127#8 = 0#8 → b &&& 15#8 = 0#8 := by decide
  have same : pointerSize .x86 (converted pic raw).1.val = pointerSize .x86 raw.val := by
    unfold converted
    split
    · split
      · rename_i none_
        have a : raw.val%16 = 0 := by
          rw [← low]; exact congrArg BitVec.toNat (zero raw.bv (congrArg (·.bv) none_))
        have b : ((raw &&& 128#u8) ||| 28#u8 : Std.U8).val%16 = 12 := by
          rw [← low]; exact congrArg BitVec.toNat (full raw.bv)
        simp only [pointerSize,a,b,word_]
      · have : (raw ||| 16#u8 : Std.U8).val%16 = raw.val%16 := by
          rw [← low,← low]; exact congrArg BitVec.toNat (or_ raw.bv)
        simp only [pointerSize,this]
    · rfl
  unfold SystemLink.Frames.extent at read ⊢
  rw [same]; exact read

/-! ## Relocations -/

variable {I K : Type} {inst : walk.Input I K} {input : I} {relas : List bald_elf_abi.Rela}

/-- The rows of the table, from `row` to before `next`. -/
def between (relas : List bald_elf_abi.Rela) (row next : Nat) : List bald_elf_abi.Rela := (relas.drop row).take (next-row)

theorem between_cons {row next : Nat} {r : bald_elf_abi.Rela} (here : relas[row]? = some r) (order : row < next) :
    between relas row next = r :: between relas (row+1) next := by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp here
  unfold between
  rw [List.drop_eq_getElem_cons low,show next-row = (next-(row+1))+1 by omega,List.take_succ_cons]

/-- A loop over the rows ends. It only says yes for a row between `a` and `b`. -/
theorem relocated_ends (rows : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r) (last : Std.Usize) (a b : Std.U64)
    (upto : last.val ≤ relas.length) : ∀ (n : Nat) (row : Std.Usize), last.val-row.val = n → ∃ v, walk.relocated inst input row last a b = ok v ∧
      (v = true → ∃ r ∈ between relas row.val last.val, a.val ≤ r.r_offset.val ∧ r.r_offset.val < b.val) := by
  intro n
  induction n with
  | zero =>
    intro row left
    have : ¬row < last := by rw [UScalar.lt_equiv]; omega
    exact ⟨false,LoopRounds.last (by simp only [walk.relocated_loop.body,this,ite_false]),by simp⟩
  | succ n ih =>
    intro row left
    have less : row < last := by rw [UScalar.lt_equiv]; omega
    obtain ⟨k,kind,_⟩ := FrameParsed.kind_exact (relas[row.val]'(by omega))
    have here := rows row _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨next,plus,wrap,is⟩ := Straight.plusSize row 1#usize (by have := last.hBounds; simp at this ⊢; scalar_tac)
    have is : next.val = row.val+1 := is
    obtain ⟨v,rest,found⟩ := ih next (by omega)
    have cut := between_cons (next := last.val) (List.getElem?_eq_getElem (show row.val < relas.length by omega)) (by omega)
    rw [← is] at cut
    have pure_ {α : Type} (x : α) : lift x = ok x := rfl
    have both := And.intro (And.intro plus wrap) @pure_
    have go (h : walk.relocated_loop.body inst input last a b row = ok (.cont next)) : ∃ v, walk.relocated inst input row last a b = ok v ∧
        (v = true → ∃ r ∈ between relas row.val last.val, a.val ≤ r.r_offset.val ∧ r.r_offset.val < b.val) :=
      ⟨v,(LoopRounds.more h).trans rest,fun yes => by obtain ⟨r,m,x⟩ := found yes; exact ⟨r,by rw [cut]; exact List.mem_cons_of_mem _ m,x⟩⟩
    by_cases one : k = 0#u32
    · exact go (by simp only [walk.relocated_loop.body,less,ite_true,ite_false,here,bind_ok,kind,bne_iff_ne,ne_eq,one,not_true_eq_false,both])
    · by_cases two : (relas[row.val]'(by omega)).r_offset ≥ a
      · by_cases three : (relas[row.val]'(by omega)).r_offset < b
        · exact ⟨true,LoopRounds.last (by simp only [walk.relocated_loop.body,less,ite_true,here,bind_ok,kind,bne_iff_ne,ne_eq,one,not_false_eq_true,two,three]),
          fun _ => ⟨_,by rw [cut]; exact List.mem_cons_self,two,three⟩⟩
        · exact go (by simp only [walk.relocated_loop.body,less,ite_true,ite_false,here,bind_ok,kind,bne_iff_ne,ne_eq,one,not_false_eq_true,two,three,both])
      · exact go (by simp only [walk.relocated_loop.body,less,ite_true,ite_false,here,bind_ok,kind,bne_iff_ne,ne_eq,one,not_false_eq_true,two,both])

/-- In the usual encoding, a placeholder has a relocation for the size. -/
theorem placeholder_usual (rows : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r) (pos row last : Std.Usize)
    (upto : last.val ≤ relas.length) (room : pos.val+24 ≤ Std.Usize.max) : ∃ v, walk.placeholder inst input pos 0x1b#u8 false row last = ok v ∧
      (v = true → ∃ r ∈ between relas row.val last.val, pos.val+12 ≤ r.r_offset.val ∧ r.r_offset.val < pos.val+16) := by
  obtain ⟨a,plus₁,wrap₁,is₁⟩ := Straight.plusSize pos 8#usize (by change _+8 ≤ _; omega)
  change a.val = pos.val+8 at is₁
  obtain ⟨b,plus₂,wrap₂,is₂⟩ := Straight.plusSize a 4#usize (by change _+4 ≤ _; omega)
  change b.val = a.val+4 at is₂
  obtain ⟨d,plus₃,wrap₃,is₃⟩ := Straight.plusSize b 4#usize (by change _+4 ≤ _; omega)
  change d.val = b.val+4 at is₃
  obtain ⟨v,run,found⟩ := relocated_ends rows last (UScalar.cast .U64 b) (UScalar.cast .U64 d) upto _ row rfl
  have wide (x : Std.Usize) : (UScalar.cast .U64 x : Std.U64).val = x.val := by
    rw [UScalar.cast_val_eq]; 
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by decide) ?_))
    simp only [UScalarTy.numBits]; have := System.Platform.numBits_eq; omega
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro plus₁ wrap₁) (And.intro (And.intro plus₂ wrap₂) (And.intro (And.intro plus₃ wrap₃) @pure_))
  refine ⟨v,?_,fun yes => ?_⟩
  · unfold walk.placeholder
    exact step (a := 0x1b#u8 &&& 15#u8) rfl (step (a := 4#usize) (by rw [show (0x1b#u8 &&& 15#u8 : Std.U8) = 11#u8 from by decide]; rfl) (by simp only [both,bind_ok,run]))
  · obtain ⟨r,m,x,y⟩ := found yes
    rw [wide] at x y
    exact ⟨r,m,by omega,by omega⟩

/-- **A description of no code goes**, unless its size has a relocation. -/
theorem empty_usual {data : Slice Std.U8} (rows : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r) (pos row last : Std.Usize)
    (upto : last.val ≤ relas.length) (room : pos.val+24 ≤ Std.Usize.max) (fit : pos.val+16 ≤ data.val.length)
    (zero : SystemLink.Frames.extent (LinkBytes.bytes data.val) 0x1b (pos.val+8) = .ok 0) {v : Option Std.U64}
    (extent : _root_.bald_eh_frame_pc_begin.range_extent data pos 0x1b#u8 false false = ok v) (ran : walk.empty inst input v pos 0x1b#u8 false row last = ok false) :
    ∃ r ∈ between relas row.val last.val, pos.val+12 ≤ r.r_offset.val ∧ r.r_offset.val < pos.val+16 := by
  obtain ⟨w,run,is⟩ := FramePc.covers data pos 0x1b#u8 0 4 zero rfl (by omega)
  rw [extent] at run
  simp only [ok.injEq] at run
  subst run
  obtain rfl : w = 0#u64 := UScalar.eq_of_val_eq (by simpa using is)
  obtain ⟨b,ends,found⟩ := placeholder_usual (inst := inst) (input := input) rows pos row last upto room
  have same : core.option.PartialEqOption.eq core.cmp.PartialEqU64 (some 0#u64) (some 0#u64) = ok true := by simp [core.option.PartialEqOption.eq]
  simp only [walk.empty,same,bind_ok,ite_true,ends,ok.injEq] at ran
  exact found (by simpa using ran)

theorem placeholder_ends (rows : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r) (pos row last : Std.Usize) (enc : Std.U8)
    (upto : last.val ≤ relas.length) (room : pos.val+24 ≤ Std.Usize.max) : ∃ v, walk.placeholder inst input pos enc false row last = ok v := by
  have is := low enc
  have small : (enc &&& 15#u8).val < 16 := by rw [is]; omega
  obtain ⟨a,plus₁,wrap₁,is₁⟩ := Straight.plusSize pos 8#usize (by change _+8 ≤ _; omega)
  change a.val = pos.val+8 at is₁
  have go (w : Std.Usize) (h : w.val ≤ 8) : ∃ b d v, (a+w = ok b ∧ Std.Usize.wrapping_add a w = b) ∧ (b+w = ok d ∧ Std.Usize.wrapping_add b w = d) ∧
      walk.relocated inst input row last (UScalar.cast .U64 b) (UScalar.cast .U64 d) = ok v := by
    obtain ⟨b,plus₂,wrap₂,is₂⟩ := Straight.plusSize a w (by omega)
    obtain ⟨d,plus₃,wrap₃,is₃⟩ := Straight.plusSize b w (by omega)
    obtain ⟨v,run,_⟩ := relocated_ends rows last (UScalar.cast .U64 b) (UScalar.cast .U64 d) upto _ row rfl
    exact ⟨b,d,v,⟨plus₂,wrap₂⟩,⟨plus₃,wrap₃⟩,run⟩
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have both := And.intro (And.intro plus₁ wrap₁) @pure_
  obtain ⟨k,isk⟩ : ∃ k, (enc &&& 15#u8).val = k := ⟨_,rfl⟩
  have at_ (m : Std.U8) (e : k = m.val) : enc &&& 15#u8 = m := UScalar.eq_of_val_eq (isk.trans e)
  rw [isk] at small
  unfold walk.placeholder
  interval_cases k
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 0#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 1#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 2#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 2#usize) (by rw [at_ 2#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 4#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 4#usize) (by rw [at_ 3#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 4#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 5#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 6#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 7#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 8#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 9#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 2#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 2#usize) (by rw [at_ 10#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 4#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 4#usize) (by rw [at_ 11#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 12#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 13#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 14#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩
  · obtain ⟨b,d,v,x,y,run⟩ := go 8#usize (by simp)
    exact ⟨v,step (a := enc &&& 15#u8) rfl (step (a := 8#usize) (by rw [at_ 15#u8 rfl]; rfl) (by simp only [both,x,y,bind_ok,run]))⟩

/-- The walk finds the first relocation at an offset. -/
theorem at_first (rows : ∀ (i : Std.Usize) r, relas[i.val]? = some r → inst.rela input i = ok r) (next at_ : Std.Usize)
    (upto : next.val ≤ relas.length) (fits : ∀ r ∈ relas, r.r_offset.val ≤ Std.Usize.max) : ∀ (n : Nat) (row : Std.Usize), next.val-row.val = n →
    walk.at_offset inst input row next at_ = ok ((between relas row.val next.val).find? fun r => r.r_offset.val == at_.val) := by
  intro n
  induction n with
  | zero =>
    intro row left
    have : ¬row < next := by rw [UScalar.lt_equiv]; omega
    have none_ : between relas row.val next.val = [] := by unfold between; simp [left]
    rw [none_]
    exact LoopRounds.last (by simp only [walk.at_offset_loop.body,this,ite_false,List.find?_nil])
  | succ n ih =>
    intro row left
    have less : row < next := by rw [UScalar.lt_equiv]; omega
    have there := List.getElem?_eq_getElem (show row.val < relas.length by omega)
    have here := rows row _ there
    obtain ⟨after,plus,wrap,is⟩ := Straight.plusSize row 1#usize (by have := next.hBounds; simp at this ⊢; scalar_tac)
    have is : after.val = row.val+1 := is
    have both := And.intro plus wrap
    rw [between_cons there (by omega),List.find?_cons]
    have cast : (UScalar.cast .Usize (relas[row.val]'(by omega)).r_offset : Std.Usize).val = (relas[row.val]'(by omega)).r_offset.val := by
      have := fits _ (List.getElem_mem (show row.val < relas.length by omega))
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    by_cases found : (UScalar.cast .Usize (relas[row.val]'(by omega)).r_offset : Std.Usize) = at_
    · have : (relas[row.val]'(by omega)).r_offset.val = at_.val := by rw [← cast,found]
      simp only [this,beq_self_eq_true]
      exact LoopRounds.last (by simp only [walk.at_offset_loop.body,less,ite_true,here,bind_ok,lift,found])
    · have : ¬(relas[row.val]'(by omega)).r_offset.val = at_.val := fun h => found (UScalar.eq_of_val_eq (cast.trans h))
      simp only [show ((relas[row.val]'(by omega)).r_offset.val == at_.val) = false by simpa using this]
      rw [← is]
      exact (LoopRounds.more (by simp only [walk.at_offset_loop.body,less,ite_true,here,bind_ok,lift,found,ite_false,both])).trans (ih after (by omega))

#print axioms ranged
#print axioms pointers_ok
#print axioms same_size
#print axioms at_first
end FrameSizes
