import PeWriteImage
import FastThunks
import IteratorStream
import RangeStores

/-! **The jumps to imported functions.** Each is written to its place, and the list of base relocations gets the address in each jump of an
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

/-- The bytes of a jump at `place` through the slot at `slot`. -/
def code : jumps.Machine → Nat → Nat → List UInt8
  | .Amd64, place, slot => FastThunks.amd64Bytes place slot
  | .Arm64, place, slot => FastThunks.arm64Bytes place slot
  | .I386 base, _, slot => FastThunks.jump ++ leBytes 4 (base.val+slot)

/-- The jump reaches its slot. -/
def Reaches : jumps.Machine → Nat → Nat → Prop
  | .Amd64, place, slot => DelayStore.Fills DelayStore.near (place+2) slot 0
  | .Arm64, place, slot => DelayStore.Fills DelayArm64.page place slot (DelayArm64.adrp 16) ∧
      DelayStore.Fills FastThunks.access (place+4) slot (FastThunks.load 16)
  | .I386 base, _, slot => base.val+slot < 2^32

/-- The base relocation that a jump needs. -/
def moves : jumps.Machine → Nat → List (Nat × Nat)
  | .I386 _, place => [(place+2,3)]
  | _, _ => []

/-- No sum of a jump's addresses wraps. -/
def Small : jumps.Machine → Std.U64 → Std.U64 → Prop
  | .I386 base, place, slot => place.val < 2^62 ∧ base.val+slot.val < 2^64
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

/-- A failure is handed on. -/
theorem failed {A E : Type} {from_ : core.convert.From anyhow.Error E} {e : E} {a : A} {c out : Slice Std.U8}
    (run : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A from_ (.Err e)
      ok (r,c)) = ok (.Ok a,out)) : False := by
  obtain ⟨r,made,run⟩ := bound run
  obtain ⟨_,_,made⟩ := bound made
  cases ok_inj made
  cases ok_inj run

theorem put_ok {m : jumps.Machine} {c out : Slice Std.U8} {place slot : Std.U64} {b : Bool} (small : Small m place slot)
    (run : jumps.put c m place slot = ok (.Ok b,out)) :
    (b = true ↔ ∃ base, m = .I386 base) ∧ (code m place.val slot.val).length ≤ c.val.length ∧
      raw out.val = store (raw c.val) 0 (code m place.val slot.val) ∧ Reaches m place.val slot.val := by
  unfold jumps.put at run
  cases m with
  | Amd64 =>
    obtain ⟨⟨r,c1⟩,wrote,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err => cases ok_inj tried; exact (failed run).elim
    | Ok =>
      cases ok_inj tried
      cases ok_inj run
      obtain ⟨r',c1',wrote',_,did⟩ := FastThunks.import_writes c false place slot small
      cases ok_inj (wrote'.symm.trans (carried (same_import ..) wrote))
      exact ⟨by simp,did rfl⟩
  | Arm64 =>
    obtain ⟨⟨r,c1⟩,wrote,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err => cases ok_inj tried; exact (failed run).elim
    | Ok =>
      cases ok_inj tried
      cases ok_inj run
      obtain ⟨r',c1',wrote',_,did⟩ := FastThunks.import_writes c true place slot small
      cases ok_inj (wrote'.symm.trans (carried (same_import ..) wrote))
      exact ⟨by simp,did rfl⟩
  | I386 base =>
    obtain ⟨sum,added,run⟩ := bound run
    have is : sum.val = base.val+slot.val := by
      first | exact sum64 added small.2 | (cases ok_inj added; exact wrapped64 small.2)
    obtain ⟨n,narrow,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec sum)
    obtain ⟨n',narrow',run⟩ := bound run
    cases ok_inj (narrow.symm.trans narrow')
    obtain ⟨r1,mapped,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    by_cases low : sum.val ≤ Std.U32.max
    swap
    · obtain rfl := wide (by omega)
      obtain ⟨e,_,mapped⟩ := bound mapped
      cases ok_inj mapped
      cases ok_inj tried
      exact (failed run).elim
    obtain ⟨v,rfl,same⟩ := fits low
    cases ok_inj mapped
    cases ok_inj tried
    obtain ⟨⟨r,c1⟩,wrote,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err => cases ok_inj tried; exact (failed run).elim
    | Ok =>
      cases ok_inj tried
      cases ok_inj run
      obtain ⟨r',c1',wrote',_,did⟩ := FastThunks.i386_writes c v
      cases ok_inj (wrote'.symm.trans (carried (same_i386 ..) wrote))
      obtain ⟨room,are,_⟩ := did rfl
      rw [same,is] at room are
      exact ⟨by simp,room,are,by have := v.hmax; rw [same,is] at this; exact this⟩

abbrev Jump := core.ops.range.Range Std.Usize × Std.U64 × Std.U64

def part (m : jumps.Machine) (j : Jump) : PeParts.Part := ⟨false,j.1.start.val,code m j.2.1.val j.2.2.val,false⟩

variable {R : Type u} {X : Type} (it : Iterator R (core.result.Result Jump anyhow.Error)) {F : X → core.result.Result Jump anyhow.Error → Prop}
  {ahead : R → List X → Prop}

/-- What the loop did for the jumps `js`. -/
structure Wrote (m : jumps.Machine) (file out : Slice Std.U8) (js : List Jump) : Prop where
  each : ∀ j ∈ js, j.1.start.val+(code m j.2.1.val j.2.2.val).length ≤ j.1.end.val ∧ j.1.end.val ≤ file.val.length ∧ Reaches m j.2.1.val j.2.2.val
  bytes : raw out.val = PeParts.run PeParts.into (raw file.val) (js.map (part m))

private theorem loop_jumps (yields : Yields it.next F ahead) (m : jumps.Machine) (xs : List X) : ∀ {i : R} {file out : Slice Std.U8} {old new},
      ahead i xs → (∀ x ∈ xs, ∀ j : Jump, F x (.Ok j) → Small m j.2.1 j.2.2) → jumps.write_all_loop it i file m old = ok (.Ok new,out) →
      ∃ js : List Jump, List.Forall₂ (fun x j => F x (.Ok j)) xs js ∧ sites new = sites old ++ js.flatMap (fun j => moves m j.2.1.val) ∧
        Wrote m file out js := by
  induction xs with
  | nil =>
    intro i file out old new at_ _ run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,j⟩,next,run⟩ := bound run
    obtain rfl := yields.stop at_ next
    cases ok_inj run
    cases rest
    exact ⟨[],.nil,by simp,⟨by simp,rfl⟩⟩
  | cons x xs ih =>
    intro i file out old new at_ small run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,j⟩,next,run⟩ := bound run
    obtain ⟨r,rfl,came,left_⟩ := yields.step at_ next
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err =>
      cases ok_inj tried
      obtain ⟨_,made,run⟩ := bound run
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      cases ok_inj run
      cases rest
    | Ok w =>
    obtain ⟨range,place,slot⟩ := w
    cases ok_inj tried
    have low := small _ (.head _) _ came
    obtain ⟨⟨a,back⟩,cut,run⟩ := bound run
    obtain ⟨first,inside,len,stored⟩ := ranged cut
    obtain ⟨⟨r,c1⟩,put,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err =>
      cases ok_inj tried
      obtain ⟨_,made,run⟩ := bound run
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      cases ok_inj run
      cases rest
    | Ok b =>
    cases ok_inj tried
    obtain ⟨which,room,are,reaches⟩ := put_ok low put
    have room : (code m place.val slot.val).length ≤ a.val.length := room
    have wrote := stored c1 _ room are
    have size : (back c1).val.length = file.val.length := by
      have := congrArg List.length wrote
      rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; omega),PeBytes.raw_length] at this
    have go : ∃ mid, c = .cont (j,back c1,mid) ∧ sites mid = sites old ++ moves m place.val := by
      cases b with
      | true =>
        obtain ⟨base,is_⟩ := which.mp rfl
        obtain ⟨p,sum,run⟩ := bound run
        have is : p.val = place.val+2 := by
          have fits : place.val+(2#u64 : Std.U64).val < 2^64 := by have := (is_ ▸ low : Small (.I386 base) place slot).1; change place.val+2 < _; omega
          first | exact sum64 sum fits | (cases ok_inj sum; exact wrapped64 fits)
        obtain ⟨mid,grown,run⟩ := bound run
        cases ok_inj run
        exact ⟨mid,rfl,by simp [sites,pushed grown,moves,is_,is,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW]⟩
      | false =>
        cases ok_inj run
        refine ⟨old,rfl,?_⟩
        cases m with
        | I386 base => exact absurd (which.mpr ⟨base,rfl⟩) (by simp)
        | Amd64 | Arm64 => simp [moves]
    obtain ⟨mid,rfl,grown⟩ := go
    obtain ⟨js,are,all,each,bytes⟩ := ih left_ (fun x mem => small x (.tail _ mem)) rest
    refine ⟨(range,place,slot)::js,.cons came are,by rw [all,grown]; simp,?_,?_⟩
    · intro j mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨by change range.start.val+(code m place.val slot.val).length ≤ range.end.val; omega,inside,reaches⟩
      · have := each j mem; rwa [size] at this
    · rw [bytes,wrote]; rfl

/-! ## Where they go -/

/-- The bytes that a machine's jump takes. -/
def size : jumps.Machine → Nat
  | .Arm64 => 12
  | _ => 6

/-- Where the jump with this number starts, from the start of its output section. -/
def offset (p : bald_pe_write_prepare.Prepared) (n : Nat) : Nat :=
  p.thunk_base.val+(match p.thunk_offsets.val[n]? with | some o => o.val | none => n*p.thunk_size.val)

/-- The jump for the import with this name and number. -/
structure For (m : jumps.Machine) (p : bald_pe_write_prepare.Prepared) (text : bald_pe_write_plan.OutSec)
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

theorem place_ok {len n : Std.Usize} {m : jumps.Machine} {who : bstr.bstring.BString} {p : bald_pe_write_prepare.Prepared} {text : bald_pe_write_plan.OutSec}
    {addresses : bald_pe_image_layout.symbols.ImportAddresses} {j : Jump} (run : jumps.place len m n who p text addresses = ok (.Ok j)) :
    For m p text addresses (who,n.val) j := by
  unfold jumps.place at run
  obtain ⟨o,first,run⟩ := bound run
  obtain ⟨o1,second,run⟩ := bound run
  obtain ⟨r,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o1 with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some v =>
  cases ok_inj named; cases ok_inj tried
  have isv : v.val = offset p n.val := by
    cases o with
    | none => cases ok_inj second
    | some w =>
      have sum : Std.U64.checked_add p.thunk_base w = some v := ok_inj second
      rw [checked sum]
      unfold offset
      congr 1
      exact counted first
  obtain ⟨o,sum,run⟩ := bound run
  have sum := ok_inj sum
  obtain ⟨r,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some a =>
  cases ok_inj named; cases ok_inj tried
  have isa := checked sum
  obtain ⟨z,wide,run⟩ := bound run
  have isz : z.val = size m := by cases m <;> cases ok_inj wide <;> rfl
  obtain ⟨z64,is64,run⟩ := bound run
  have is64 : z64.val = z.val := by cases ok_inj is64; simp
  obtain ⟨o,sum,run⟩ := bound run
  have sum := ok_inj sum
  obtain ⟨b,within,run⟩ := bound run
  obtain ⟨b1,no,run⟩ := bound run
  cases ok_inj no
  cases b with
  | false =>
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run
  | true =>
  have fits : offset p n.val+size m ≤ text.size.val := by
    cases o with
    | none => cases ok_inj within
    | some e =>
      have le : decide (e ≤ text.size) = true := ok_inj within
      have := of_decide_eq_true le
      have is := checked sum
      have : e.val ≤ text.size.val := this
      omega
  obtain ⟨zs,iss,run⟩ := bound run
  have iss : zs.val = z.val := by cases ok_inj iss; simp
  obtain ⟨r,ranged_,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases r with
  | Err => cases ok_inj tried; exact (stopped run).elim
  | Ok range =>
  cases ok_inj tried
  obtain ⟨start,end_,_⟩ := range_ok ranged_
  obtain ⟨o,sum,run⟩ := bound run
  have sum := ok_inj sum
  obtain ⟨r,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some place =>
  cases ok_inj named; cases ok_inj tried
  have isp := checked sum
  obtain ⟨o,found,run⟩ := bound run
  obtain ⟨r,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some slot =>
  cases ok_inj named; cases ok_inj tried
  cases ok_inj run
  exact ⟨by rw [start,isa,isv],by rw [end_,iss,isz],by rw [isp,isv],fits,found⟩

/-- **Every import with a jump gets it,** in the place that the layout has for it and to the slot of its name. The list of base relocations has the
address in each jump of an i386 image, and nothing else. -/
theorem jumps_written {file out : Slice Std.U8} {m : jumps.Machine} {p : bald_pe_write_prepare.Prepared} {text : bald_pe_write_plan.OutSec}
    {addresses : bald_pe_image_layout.symbols.ImportAddresses} {new} (low : text.rva.val+text.size.val < 2^62)
    (slots : ∀ base who slot, m = .I386 base → who ∈ p.thunk_syms.val → std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bstr.bstring.BString)
      bstr.bstring.BString.Insts.CoreCmpEq addresses.slots who = ok (some slot) → base.val+slot.val < 2^64)
    (run : jumps.write file m p text addresses = ok (.Ok new,out)) :
    ∃ js : List Jump, List.Forall₂ (For m p text addresses) p.thunk_syms.val.zipIdx js ∧ sites new = js.flatMap (fun j => moves m j.2.1.val) ∧
      Wrote m file out js := by
  unfold jumps.write at run
  obtain ⟨_,made,run⟩ := bound run
  cases ok_inj made
  obtain ⟨_,made,run⟩ := bound run
  cases ok_inj made
  obtain ⟨_,made,run⟩ := bound run
  cases ok_inj made
  let c : jumps.write.closure := (Slice.len file,m,p,text,addresses)
  have hands : ∀ {a b d}, jumps.write.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5BStringResultTupleRangeUsizeU64U64Error.call_mut c a = ok (b,d) →
      d = c := by
    rintro ⟨n,who⟩ b d run
    obtain ⟨r,_,run⟩ := bound run
    cases ok_inj run; rfl
  have yields := Yields.numbered jumps.write.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5BStringResultTupleRangeUsizeU64U64Error c hands
    p.thunk_syms.deref
  have each : ∀ (x : bstr.bstring.BString × Nat) (j : Jump), (∃ n : Std.Usize, n.val = x.2 ∧
      jumps.write.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared5BStringResultTupleRangeUsizeU64U64Error.call_mut c (n,x.1) = ok (.Ok j,c)) →
      For m p text addresses x j := by
    rintro ⟨who,k⟩ j ⟨n,rfl,run⟩
    obtain ⟨r,placed,run⟩ := bound run
    cases ok_inj run
    exact place_ok placed
  obtain ⟨js,are,all,wrote⟩ := loop_jumps _ yields m _ (i := ⟨⟨⟨p.thunk_syms.deref,0⟩,0#usize⟩,c⟩) (old := alloc.vec.Vec.new _) ⟨rfl,0,rfl,rfl,rfl⟩
    (fun x mem j got => by
      have h := each x j got
      have mem : x.1 ∈ p.thunk_syms.val := by
        rw [← PeBytes.viewed]; exact List.fst_mem_of_mem_zipIdx (by simpa using mem)
      have small : j.2.1.val < 2^62 := by have := h.place; have := h.inside; omega
      cases m with
      | I386 base => exact ⟨small,slots base x.1 _ rfl mem h.slot⟩
      | Amd64 | Arm64 => exact small) run
  have view : (alloc.vec.Vec.deref p.thunk_syms).val = p.thunk_syms.val := PeBytes.viewed _
  exact ⟨js,by simpa [view] using are.imp each,by simpa [sites] using all,wrote⟩

#print axioms jumps_written
end ImageJumps
