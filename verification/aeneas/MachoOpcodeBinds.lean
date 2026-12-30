import MachoOpcodeRebase

/-! The stream of opcodes that Bald writes for the pointers to bind. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes MachoOpcodeWrite MachoOpcodeRebase
open CoreLink (single putUnsigned putSigned)
open _root_.Aeneas.Std.core.result.Result (Ok Err)
namespace MachoOpcodeBinds
set_option linter.unusedSimpArgs false

/-- The library that the next names come from. -/
def library (n : Int) : ByteArray := if 0 ≤ n then op 2 0 ++ putUnsigned n.toNat else op 3 (n+16).toNat

/-- The name that the next pointers bind to. -/
def symbol (text : List Std.U8) (flags : Nat) : ByteArray := op 4 flags ++ (bytes text ++ single 0)

/-- Bind one pointer. `old` is the addend from before. -/
def pointer (segment offset : Nat) (old new : Int) : ByteArray :=
  (if new = old then .empty else op 6 0 ++ putSigned new) ++ (place 7 segment offset ++ op 9 0)

theorem put_symbol (out : Buffer) (text : Slice Std.U8) (flags : Std.U8) (few : flags.val ≤ 15) :
    Puts out (symbol text.val flags.val) (bald_macho_opcodes.put_symbol out text flags) := by
  unfold bald_macho_opcodes.put_symbol symbol
  simp only [lift,bind_ok]
  exact (put out 4 flags.val (low_bits _ _ 4 (by simp [bald_macho_types.BIND_OPCODE_SET_SYMBOL_TRAILING_FLAGS_IMM]) few)).bind
    fun w => (Puts.extend w text).bind fun w => Puts.push w 0#u8

theorem put_library (out : Buffer) (n : Std.I64) (low : -15 ≤ n.val) :
    Takes out (library n.val) (bald_macho_opcodes.put_library out n) := by
  unfold bald_macho_opcodes.put_library library
  by_cases up : 0 ≤ n.val
  · rw [ite_eq_left up,ite_eq_left (by scalar_tac)]
    have same : (IScalar.hcast .U64 n).val = n.val.toNat := by
      rw [IScalar.hcast_val_eq]
      have := n.hBounds
      rw [Int.emod_eq_of_lt up (by scalar_tac)]
    rw [← same]
    simp only [lift,bind_ok]
    exact Takes.after (put out 2 0 (by simp [bald_macho_types.BIND_OPCODE_SET_DYLIB_ORDINAL_ULEB])) fun w => Takes.end (number w _)
  · rw [ite_eq_right up,ite_eq_right (by scalar_tac),ite_eq_left (by scalar_tac)]
    simp only [lift,bind_ok]
    refine Takes.end (put out 3 (n.val+16).toNat ?_)
    have low4 : ∀ b : BitVec 8, (48#8 ||| (b &&& 15#8)).toNat = 48 + b.toNat % 16 := by decide
    have cast : (IScalar.hcast .U8 n).val = (n.val % 256).toNat := by rw [IScalar.hcast_val_eq]; rfl
    have := low4 (IScalar.hcast .U8 n).bv
    change _ = 48 + (IScalar.hcast .U8 n).val % 16 at this
    rw [cast] at this
    have : (bald_macho_types.BIND_OPCODE_SET_DYLIB_SPECIAL_IMM ||| (IScalar.hcast .U8 n &&& 15#u8)).val = 48 + (n.val % 256).toNat % 16 := by
      rw [bald_macho_types.BIND_OPCODE_SET_DYLIB_SPECIAL_IMM]; exact this
    rw [this]; omega

/-- A library number below -15 is refused. -/
theorem refuses_library {out : Buffer} {n : Std.I64} (low : n.val < -15) :
    bald_macho_opcodes.put_library out n = ok (Err (.Library n),out) := by
  unfold bald_macho_opcodes.put_library
  rw [ite_eq_right (by scalar_tac),ite_eq_right (by scalar_tac)]

theorem put_pointer (out : Buffer) (seg : Std.U8) (offset : Std.U64) (old new : Std.I64) (few : seg.val ≤ 15) :
    Takes out (pointer seg.val offset.val old.val new.val) (bald_macho_opcodes.put_pointer out seg offset old new) := by
  have rest (w : Buffer) : Takes w (place 7 seg.val offset.val ++ op 9 0) (do
      let (r,out2) ← put_place w bald_macho_types.BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB seg offset
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let out3 ← alloc.vec.Vec.push out2 bald_macho_types.BIND_OPCODE_DO_BIND
        ok (Ok (),out3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame Unencodable) residual
        ok (r1,out2)) := by
    refine Takes.then (MachoOpcodeWrite.put_place (code := 7) (by simp [bald_macho_types.BIND_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB]) few) fun x => ?_
    simp only [uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    exact Takes.end (put x 9 0 (by simp [bald_macho_types.BIND_OPCODE_DO_BIND]))
  unfold bald_macho_opcodes.put_pointer pointer
  by_cases same : new = old
  · subst same
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,bind_ok,ByteArray.empty_append]
    exact rest out
  · rw [ite_eq_right (fun e => same (IScalar.eq_of_val_eq e)),ite_eq_left (bne_iff_ne.mpr same)]
    exact Takes.after ((put out 6 0 (by simp [bald_macho_types.BIND_OPCODE_SET_ADDEND_SLEB])).bind fun w => addend w new) rest

/-- The opcodes for `l` after a pointer from the library `lib` with the addend `old`. -/
def binds : List Bind → Option Int → Int → ByteArray
  | [], _, _ => .empty
  | b :: l, lib, old =>
    (if lib = some b.dylib_ordinal.val then .empty else library b.dylib_ordinal.val) ++
      (symbol b.name.val (if b.weak then 1 else 0) ++ (pointer b.seg.val b.seg_off.val old b.addend.val ++
        binds l (some b.dylib_ordinal.val) b.addend.val))

/-- The whole stream, without the padding. -/
def stream (l : List Bind) : ByteArray := op 5 1 ++ (binds l none 0 ++ op 0 0)

private theorem turn (it : core.slice.iter.Iter Bind) (out : Buffer) (lib : Option Std.I64) (old : Std.I64) :
    put_binds_loop it out lib old = (do
      let turn ← put_binds_loop.body it out lib old
      match turn with
      | ControlFlow.cont (a,b,c,d) => put_binds_loop a b c d
      | ControlFlow.done r => ok r) := by
  rw [put_binds_loop,loop.eq_def]
  dsimp only
  congr 1; funext c
  rcases c with ⟨a,b,c,d⟩ | r <;> rfl

/-- The end of the stream. -/
theorem finish (out : Buffer) (room : out.val.length + 9 ≤ Std.Usize.max) :
    ∃ x w n, alloc.vec.Vec.push out bald_macho_types.BIND_OPCODE_DONE = ok x ∧ bald_macho_opcodes.pad x = ok w ∧
      n < 8 ∧ w.val.length % 8 = 0 ∧ bytes w.val = bytes out.val ++ op 0 0 ++ zeros n := by
  obtain ⟨x,h3,h4⟩ := put out (b := bald_macho_types.BIND_OPCODE_DONE) 0 0 (by simp [bald_macho_types.BIND_OPCODE_DONE]) (by simp; omega)
  obtain ⟨y,n,h5,h6,h7,h8⟩ := pad x (by have := grown h4; simp only [op_size] at *; omega)
  exact ⟨x,y,n,h3,h5,h6,h7,by rw [h8,h4]⟩

theorem same_library (lib : Option Std.I64) (n : Std.I64) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqI64) lib (some n) =
      ok (decide (lib.map (·.val) ≠ some n.val)) := by
  cases lib with
  | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEqOption,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
  | some m =>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEqOption,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,
      core.cmp.PartialEqI64,core.cmp.impls.PartialEqI64.eq,liftFun2]
    exact ⟨congrArg _,IScalar.eq_of_val_eq⟩

/-- The name and the place of one pointer. -/
private theorem pair {out : Buffer} {b : Bind} (old : Std.I64) (few : b.seg.val ≤ 15)
    (room : out.val.length + (symbol b.name.val (if b.weak then 1 else 0) ++
      pointer b.seg.val b.seg_off.val old b.addend.val).size ≤ Std.Usize.max) :
    ∃ (f : Std.U8) (x y : Buffer), (if b.weak then ok bald_macho_types.BIND_SYMBOL_FLAGS_WEAK_IMPORT else ok 0#u8) = ok f ∧
      bald_macho_opcodes.put_symbol out (alloc.vec.Vec.deref b.name) f = ok x ∧
      bald_macho_opcodes.put_pointer x b.seg b.seg_off old b.addend = ok (Ok (),y) ∧
      bytes y.val = bytes out.val ++ (symbol b.name.val (if b.weak then 1 else 0) ++ pointer b.seg.val b.seg_off.val old b.addend.val) := by
  rw [ByteArray.size_append] at room
  obtain ⟨f,f1,f2,f3⟩ : ∃ f : Std.U8, (if b.weak then ok bald_macho_types.BIND_SYMBOL_FLAGS_WEAK_IMPORT else ok 0#u8) = ok f ∧
      f.val = (if b.weak then 1 else 0) ∧ f.val ≤ 15 := by
    cases b.weak
    · exact ⟨0#u8,rfl,rfl,by decide⟩
    · exact ⟨1#u8,by simp [bald_macho_types.BIND_SYMBOL_FLAGS_WEAK_IMPORT],rfl,by decide⟩
  have named := put_symbol out (alloc.vec.Vec.deref b.name) f f3
  rw [f2,show (alloc.vec.Vec.deref b.name).val = b.name.val from deref_val _] at named
  obtain ⟨x,x1,x2⟩ := named (by omega)
  obtain ⟨y,y1,y2⟩ := put_pointer x b.seg b.seg_off old b.addend few (by have := grown x2; omega)
  exact ⟨f,x,y,f1,x1,y1,by rw [y2,x2,ByteArray.append_assoc]⟩

private theorem loop_ok (s : Slice Bind) : ∀ (l : List Bind) (i : Nat) (out : Buffer) (lib : Option Std.I64) (old : Std.I64),
    s.val.drop i = l → (∀ b ∈ l, b.seg.val ≤ 15 ∧ -15 ≤ b.dylib_ordinal.val) →
    Ends out (binds l (lib.map (·.val)) old.val ++ op 0 0) (put_binds_loop ⟨s,i⟩ out lib old)
  | [], i, out, lib, old, left, _ => by
    intro room
    rw [binds,ByteArray.empty_append] at room ⊢
    rw [op_size] at room
    obtain ⟨x,w,n,h1,h2,h3⟩ := finish out (by omega)
    refine ⟨w,n,?_,h3⟩
    rw [turn]
    simp only [put_binds_loop.body,MachoOctets.next_none left,bind_ok,uncurry_apply_pair,h1,h2]
  | b :: l, i, out, lib, old, left, few => by
    have ⟨take,rest⟩ := MachoOctets.next_some left
    have ⟨low,known⟩ := few b (List.mem_cons_self ..)
    have more := fun w lib => loop_ok s l (i+1) w lib b.addend rest fun r m => few r (List.mem_cons_of_mem _ m)
    intro room
    by_cases same : lib.map (·.val) = some b.dylib_ordinal.val
    · rw [binds,ite_eq_left same,ByteArray.empty_append,ByteArray.append_assoc,ByteArray.append_assoc] at room ⊢
      obtain ⟨f,x,y,f1,x1,y1,wrote⟩ := pair (out := out) (b := b) old low (by simp only [ByteArray.size_append] at *; omega)
      have go := more y lib
      rw [same] at go
      have go := Ends.after wrote go
      rw [ByteArray.append_assoc] at go
      have go := go room
      rw [turn]
      simpa only [put_binds_loop.body,take,bind_ok,uncurry_apply_pair,bald_macho_ids.DylibOrdinal.raw,same_library,same,
        ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,f1,x1,y1,
        core.result.Result.Insts.CoreOpsTry.branch] using go
    · rw [binds,ite_eq_right same,ByteArray.append_assoc,ByteArray.append_assoc,ByteArray.append_assoc] at room ⊢
      obtain ⟨w,w1,w2⟩ := put_library out b.dylib_ordinal known (by simp only [ByteArray.size_append] at *; omega)
      obtain ⟨f,x,y,f1,x1,y1,wrote⟩ := pair (out := w) (b := b) old low
        (by have := grown w2; simp only [ByteArray.size_append] at *; omega)
      have go := Ends.after wrote (more y (some b.dylib_ordinal))
      rw [ByteArray.append_assoc] at go
      have go := Ends.after w2 go room
      rw [turn]
      simpa only [put_binds_loop.body,take,bind_ok,uncurry_apply_pair,bald_macho_ids.DylibOrdinal.raw,same_library,same,
        ne_eq,not_false_eq_true,decide_true,ite_true,w1,f1,x1,y1,
        core.result.Result.Insts.CoreOpsTry.branch,Option.map_some] using go

/-- For any pointers in the first 16 segments, the writer appends `stream`. -/
theorem put_binds {out : Buffer} {l : Slice Bind} (few : ∀ b ∈ l.val, b.seg.val ≤ 15 ∧ -15 ≤ b.dylib_ordinal.val) :
    Ends out (stream l.val) (bald_macho_opcodes.put_binds out l) := by
  intro room
  simp only [stream,ByteArray.size_append,op_size] at room
  obtain ⟨w,h1,h2⟩ := put out (b := 81#u8) 5 1 rfl (by simp only [op_size]; omega)
  have go := Ends.after h2 (loop_ok l l.val 0 w none 0#i64 rfl few) (by
    simp only [ByteArray.size_append,op_size,Option.map_none,show (0#i64).val = 0 from rfl]; omega)
  have tag : bald_macho_types.BIND_OPCODE_SET_TYPE_IMM ||| bald_macho_types.BIND_TYPE_POINTER = 81#u8 := by
    simp only [bald_macho_types.BIND_OPCODE_SET_TYPE_IMM,bald_macho_types.BIND_TYPE_POINTER]; rfl
  unfold bald_macho_opcodes.put_binds
  simpa only [lift,bind_ok,tag,h1,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,stream,
    Option.map_none,show (0#i64).val = 0 from rfl] using go

#print axioms put_symbol
#print axioms put_library
#print axioms refuses_library
#print axioms put_pointer
#print axioms put_binds

end MachoOpcodeBinds
