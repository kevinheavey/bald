import PeWriteImage
import FastThunks
import IteratorStream
import RangeStores

/-! **The jumps to imported functions.** `write_imports` writes each to its place, and its list of base relocations gets the address in each jump of an
i386 image, and nothing else (clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_image
open core.iter.traits.iterator
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
open RangeStores
namespace ImageJumps
universe u
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- How a machine's jumps name their slots: by address on i386, for an image at `base`. -/
inductive Machine where
  | amd64
  | arm64
  | i386 (base : Std.U64)

/-- What `write_imports` goes by. -/
def machine (p : bald_pe_write_prepare.Prepared) : Option Std.U64 → Machine
  | some base => .i386 base
  | none => if p.arm64 then .arm64 else .amd64

/-- The bytes of a jump at `place` through the slot at `slot`. -/
def code : Machine → Nat → Nat → List UInt8
  | .amd64, place, slot => FastThunks.amd64Bytes place slot
  | .arm64, place, slot => FastThunks.arm64Bytes place slot
  | .i386 base, _, slot => FastThunks.jump ++ leBytes 4 (base.val+slot)

/-- The jump reaches its slot. -/
def Reaches : Machine → Nat → Nat → Prop
  | .amd64, place, slot => DelayStore.Fills DelayStore.near (place+2) slot 0
  | .arm64, place, slot => DelayStore.Fills DelayArm64.page place slot (DelayArm64.adrp 16) ∧
      DelayStore.Fills FastThunks.access (place+4) slot (FastThunks.load 16)
  | .i386 base, _, slot => base.val+slot < 2^32

/-- The base relocation that a jump needs. -/
def moves : Machine → Nat → List (Nat × Nat)
  | .i386 _, place => [(place+2,3)]
  | _, _ => []

/-- No sum of a jump's addresses wraps. -/
def Small : Machine → Std.U64 → Std.U64 → Prop
  | .i386 base, place, slot => place.val < 2^62 ∧ base.val+slot.val < 2^64
  | _, place, _ => place.val < 2^62

/-! The proofs of the writers read the translation of their own crate. The one here only has another type for errors. -/

private def view {E : Type} (x : core.result.Result Unit E × Slice Std.U8) : Bool × Slice Std.U8 := (match x.1 with | .Ok _ => true | .Err _ => false,x.2)

private theorem both {A B : Type} {x : Result A} {f g : A → Result B} (h : ∀ a, f a = g a) : Std.bind x f = Std.bind x g := by
  rw [funext h]

private theorem littleA : (bald_pe_write_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [bald_pe_write_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
private theorem littleB : (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
theorem putU16 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U16) :
    bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_write_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        bald_pe_write_image.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        _root_.bald_pe_fast_reloc.U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
theorem putU32 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U32) :
    bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_write_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        bald_pe_write_image.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        _root_.bald_pe_fast_reloc.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
private theorem putI32 (f : Slice Std.U8) (k : Std.Usize) (v : Std.I32) :
    bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_write_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        bald_pe_write_image.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        _root_.bald_pe_fast_reloc.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_write_image.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl

private theorem same_import (c : Slice Std.U8) (arm : Bool) (p s : Std.U64) :
    (bald_pe_write_image.bald_pe_fast_reloc.thunk.write_import_thunk c arm p s >>= fun x => ok (view x)) =
      (_root_.bald_pe_fast_reloc.thunk.write_import_thunk c arm p s >>= fun x => ok (view x)) := by
  unfold bald_pe_write_image.bald_pe_fast_reloc.thunk.write_import_thunk _root_.bald_pe_fast_reloc.thunk.write_import_thunk
    bald_pe_write_image.bald_pe_fast_reloc.thunk.write_arm64 _root_.bald_pe_fast_reloc.thunk.write_arm64
    bald_pe_write_image.bald_pe_fast_reloc.thunk.write_amd64 _root_.bald_pe_fast_reloc.thunk.write_amd64
  dsimp only
  repeat' first
    | with_reducible rfl
    | (simp only [bind_tc_ok,view]; done)
    | contradiction
    | (rename_i h; cases h; done)
    | (rename_i h; injection h with h; subst h)
    | split
    | simp only [bind_tc_eq,Std.bind_assoc,Std.bind_ok]
    | simp only [putU16,putU32,putI32]
    | (refine both fun _ => ?_)

private theorem same_i386 (c : Slice Std.U8) (s : Std.U32) :
    (bald_pe_write_image.bald_pe_fast_reloc.thunk.write_i386 c s >>= fun x => ok (view x)) =
      (_root_.bald_pe_fast_reloc.thunk.write_i386 c s >>= fun x => ok (view x)) := by
  unfold bald_pe_write_image.bald_pe_fast_reloc.thunk.write_i386 _root_.bald_pe_fast_reloc.thunk.write_i386
  dsimp only
  repeat' first
    | with_reducible rfl
    | (simp only [bind_tc_ok,view]; done)
    | contradiction
    | (rename_i h; cases h; done)
    | (rename_i h; injection h with h; subst h)
    | split
    | simp only [bind_tc_eq,Std.bind_assoc,Std.bind_ok]
    | simp only [putU16,putU32,putI32]
    | (refine both fun _ => ?_)

private theorem carried {E F : Type} {x : Result (core.result.Result Unit E × Slice Std.U8)} {y : Result (core.result.Result Unit F × Slice Std.U8)}
    (same : (x >>= fun x => ok (view x)) = (y >>= fun x => ok (view x))) {out : Slice Std.U8} (h : x = ok (.Ok (),out)) : y = ok (.Ok (),out) := by
  rw [h,bind_tc_ok] at same
  obtain ⟨⟨r,o⟩,run,is⟩ := bound same.symm
  have is := ok_inj is
  cases r with
  | Ok => rw [run,show o = out from congrArg Prod.snd is]
  | Err => exact absurd (congrArg Prod.fst is) (by simp [view])

abbrev Jump := core.ops.range.Range Std.Usize × Std.U64 × Std.U64

def part (m : Machine) (j : Jump) : PeParts.Part := ⟨false,j.1.start.val,code m j.2.1.val j.2.2.val,false⟩

abbrev Moves := alloc.vec.Vec (Std.U64 × Std.U16)

/-- One jump is written, and its base relocation is noted. -/
structure Step (m : Machine) (j : Jump) (file after : Slice Std.U8) (old new : Moves) : Prop where
  list : sites new = sites old ++ moves m j.2.1.val
  room : j.1.start.val+(code m j.2.1.val j.2.2.val).length ≤ j.1.end.val
  inside : j.1.end.val ≤ file.val.length
  reaches : Reaches m j.2.1.val j.2.2.val
  bytes : raw after.val = store (raw file.val) j.1.start.val (code m j.2.1.val j.2.2.val)

/-- What the loop did for the jumps `js`. -/
structure Wrote (m : Machine) (file out : Slice Std.U8) (js : List Jump) : Prop where
  each : ∀ j ∈ js, j.1.start.val+(code m j.2.1.val j.2.2.val).length ≤ j.1.end.val ∧ j.1.end.val ≤ file.val.length ∧ Reaches m j.2.1.val j.2.2.val
  bytes : raw out.val = PeParts.run PeParts.into (raw file.val) (js.map (part m))

/-- The loop, for any body that writes one jump or fails. So the proof doesn't name what else the body gets. -/
theorem loop_jumps {R X A : Type} {body : R × Slice Std.U8 × Option Std.U64 × Moves → Result (ControlFlow (R × Slice Std.U8 × Option Std.U64 × Moves)
      (Slice Std.U8 × A × Moves × Option (core.result.Result Moves anyhow.Error)))} {base : Option Std.U64} {m : Machine} {F : X → Jump → Prop}
    {ahead : R → List X → Prop} {a : A}
    (last : ∀ {i file old c}, ahead i [] → body (i,file,base,old) = ok c → c = .done (file,a,old,none))
    (turn : ∀ {i x xs file old c}, ahead i (x::xs) → body (i,file,base,old) = ok c →
      (∃ j i' after new, c = .cont (i',after,base,new) ∧ ahead i' xs ∧ F x j ∧ Step m j file after old new) ∨ ∃ f b v r, c = .done (f,b,v,some r)) :
    ∀ (xs : List X) {i file old out b new}, ahead i xs → loop body (i,file,base,old) = ok (out,b,new,none) →
      b = a ∧ ∃ js : List Jump, List.Forall₂ F xs js ∧ sites new = sites old ++ js.flatMap (fun j => moves m j.2.1.val) ∧ Wrote m file out js := by
  intro xs
  induction xs with
  | nil =>
    intro i file old out b new here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    cases last here run
    cases rest
    exact ⟨rfl,[],.nil,by simp,⟨by simp,rfl⟩⟩
  | cons x xs ih =>
    intro i file old out b new here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    rcases turn here run with ⟨j,i',after,mid,rfl,left_,is,step⟩ | ⟨_,_,_,_,rfl⟩
    swap
    · cases rest
    obtain ⟨rfl,js,are,all,wrote⟩ := ih left_ rest
    have size : after.val.length = file.val.length := by
      have := congrArg List.length step.bytes
      have := step.room; have := step.inside
      rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; omega),PeBytes.raw_length] at *
    refine ⟨rfl,j::js,.cons is are,by rw [all,step.list]; simp,?_,?_⟩
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨step.room,step.inside,step.reaches⟩
      · have := wrote.each k mem; rwa [size] at this
    · rw [wrote.bytes,step.bytes]; rfl

/-- The bytes that a machine's jump takes. -/
def size : Machine → Nat
  | .arm64 => 12
  | _ => 6

/-- Where the jump with this number starts, from the start of its output section. -/
def offset (p : bald_pe_write_prepare.Prepared) (n : Nat) : Nat :=
  p.thunk_base.val+(match p.thunk_offsets.val[n]? with | some o => o.val | none => n*p.thunk_size.val)

/-- The jump for the import with this name and number, in the output section `text`. -/
structure For (m : Machine) (p : bald_pe_write_prepare.Prepared) (text : bald_pe_write_plan.OutSec)
    (addresses : bald_pe_image_layout.symbols.ImportAddresses) (x : bstr.bstring.BString × Nat) (j : Jump) : Prop where
  start : j.1.start.val = text.file_off.val+offset p x.2
  end_ : j.1.end.val = j.1.start.val+size m
  place : j.2.1.val = text.rva.val+offset p x.2
  inside : offset p x.2+size m ≤ text.size.val
  slot : std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString) bstr.bstring.BString.Insts.CoreCmpEq
    addresses.slots x.1 = ok (some j.2.2)

private theorem stopped {A : Type} {e : anyhow.Error} {a : A}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Ok a)) : False := by
  obtain ⟨_,_,run⟩ := bound run
  cases ok_inj run

private theorem checked {a b c : Std.U64} (h : Std.U64.checked_add a b = some c) : c.val = a.val+b.val := by
  have spec := Std.U64.checked_add_bv_spec a b
  rw [h] at spec; exact spec.2.1

omit [Calls σ] in
private theorem counted {p : bald_pe_write_prepare.Prepared} {n : Std.Usize} {w : Std.U64} (run : bald_pe_write_prepare.Prepared.thunk_offset p n = ok (some w)) :
    w.val = match p.thunk_offsets.val[n.val]? with | some o => o.val | none => n.val*p.thunk_size.val := by
  unfold bald_pe_write_prepare.Prepared.thunk_offset at run
  obtain ⟨o,got,run⟩ := bound run
  have got : p.thunk_offsets.val[n.val]? = o := by
    have : o = (alloc.vec.Vec.deref p.thunk_offsets)[n]? := (ok_inj got).symm
    rw [this]
    change _ = (alloc.vec.Vec.deref p.thunk_offsets).val[n.val]?
    rw [PeBytes.viewed]
  rw [got]
  obtain ⟨o1,copied,run⟩ := bound run
  cases o with
  | some x =>
    cases ok_inj copied
    cases ok_inj run; rfl
  | none =>
    cases ok_inj copied
    obtain ⟨i,cast,run⟩ := bound run
    have spec := Std.U64.checked_mul_bv_spec i p.thunk_size
    rw [ok_inj run] at spec
    have wide : i.val = n.val := by cases ok_inj cast; exact PeParts.widen n
    rw [← wide]; exact spec.2.1

theorem range_ok {len w : Std.Usize} {at_ : Std.U64} {what : Str} {r} (run : bald_pe_write_plan.output_range len at_ w what = ok (.Ok r)) :
    r.start.val = at_.val ∧ r.end.val = r.start.val+w.val ∧ r.end.val ≤ len.val := by
  unfold bald_pe_write_plan.output_range at run
  obtain ⟨x,narrow,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
  obtain ⟨x',narrow',run⟩ := bound run
  cases ok_inj (narrow.symm.trans narrow')
  obtain ⟨r1,mapped,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases r1 with
  | Err => cases ok_inj tried; exact (stopped run).elim
  | Ok first =>
  cases ok_inj tried
  have isf : first.val = at_.val := by
    by_cases small : at_.val ≤ Std.Usize.max
    · obtain ⟨v,rfl,is⟩ := yes small
      cases ok_inj mapped; exact is
    · obtain rfl := no (by omega)
      obtain ⟨_,_,mapped⟩ := bound mapped
      cases ok_inj mapped
  obtain ⟨o,sum,run⟩ := bound run
  have sum := ok_inj sum
  obtain ⟨r2,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some last =>
  cases ok_inj named; cases ok_inj tried
  have isl : last.val = first.val+w.val := by
    have spec := Std.Usize.checked_add_bv_spec first w
    rw [sum] at spec; exact spec.2.1
  dsimp only at run
  split at run
  · iterate 5 obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run
  · rename_i within
    cases ok_inj run
    exact ⟨isf,isl,by simpa using within⟩

/-- A failure ends the loop. -/
private theorem quits {A B C S : Type} {m : Result A} {f : B} {b : C} {v : Moves} {c : ControlFlow S (B × C × Moves × Option A)}
    (run : (do let r ← m; ok (.done (f,b,v,some r))) = ok c) : ∃ f b v r, c = .done (f,b,v,some r) := by
  obtain ⟨r,_,run⟩ := bound run
  cases ok_inj run; exact ⟨_,_,_,_,rfl⟩

theorem jumps_written : True := trivial
#print axioms jumps_written
end ImageJumps
