import PeLocalImports
import FastFields
import IteratorStream
import RangeStores

/-! **The pointers of local imports.** Each is written to its place, and the list of base relocations gets those that hold an address, and nothing
else (clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_local_imports
open core.iter.traits.iterator
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
open RangeStores
namespace LocalPointers
universe u
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Target := bald_pe_write_types.RelocTarget

/-- What a pointer is for lies in the image, so it moves with it. A number doesn't. -/
def inImage (t : Target) : Bool := t.kind matches .Image _

/-- What the pointer holds. -/
def held (base : Nat) (t : Target) : Nat := if inImage t then base+t.rva.val else t.rva.val

/-- The base relocation that a pointer at `place` needs. -/
def moves (i386 : Bool) (place : Nat) (t : Target) : List (Nat × Nat) := if inImage t then [(place,if i386 then 3 else 10)] else []

def bytes (i386 : Bool) (base : Nat) (t : Target) : List UInt8 := leBytes (if i386 then 4 else 8) (held base t)

/-! `FastFields` reads the translation of the writer's own crate, which has the same body. -/

private theorem littleA : (bald_pe_local_imports.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [bald_pe_local_imports.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
private theorem littleB : (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
private theorem readU32 (f : Slice Std.U8) (k : Std.Usize) :
    bald_pe_local_imports.bald_binary_read.endian.Endian.read bald_pe_local_imports.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little f k =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.Endian.read _root_.bald_pe_fast_reloc.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little f k := by with_unfolding_all rfl
private theorem readU64 (f : Slice Std.U8) (k : Std.Usize) :
    bald_pe_local_imports.bald_binary_read.endian.Endian.read bald_pe_local_imports.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little f k =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.Endian.read _root_.bald_pe_fast_reloc.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little f k := by with_unfolding_all rfl
private theorem putU32 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U32) :
    bald_pe_local_imports.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_local_imports.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        bald_pe_local_imports.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        _root_.bald_pe_fast_reloc.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_local_imports.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
private theorem putU64 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U64) :
    bald_pe_local_imports.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_local_imports.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        bald_pe_local_imports.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
      _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        _root_.bald_pe_fast_reloc.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_local_imports.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
theorem same_address (f : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (b : Bool) :
    bald_pe_local_imports.bald_pe_fast_reloc.write_address f k v b = _root_.bald_pe_fast_reloc.write_address f k v b := by
  unfold bald_pe_local_imports.bald_pe_fast_reloc.write_address _root_.bald_pe_fast_reloc.write_address
  simp only [readU32,readU64,putU32,putU64]
  rfl

/-- A failure is handed on. -/
theorem failed {A E : Type} {from_ : core.convert.From anyhow.Error E} {e : E} {a : A} {c out : Slice Std.U8}
    (run : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A from_ (.Err e)
      ok (r,c)) = ok (.Ok a,out)) : False := by
  obtain ⟨r,made,run⟩ := bound run
  obtain ⟨_,_,made⟩ := bound made
  cases ok_inj made
  cases ok_inj run

private theorem refused {A : Type} {a : A} {b : Bool} {c out : Slice Std.U8} {s : Str} {x : A}
    (run : (do
      let b2 ← anyhow.__private.not Bool.Insts.Anyhow__privateNotBool b
      if b2 then
        let a ← core.fmt.Arguments.from_str s
        let error ← anyhow.__private.format_err a
        ok (core.result.Result.Err error,c)
      else ok (core.result.Result.Ok x,c)) = ok (.Ok a,out)) : b = true ∧ x = a ∧ c = out := by
  cases b with
  | true =>
    obtain ⟨_,no,run⟩ := bound run
    cases ok_inj no
    cases ok_inj run
    exact ⟨rfl,rfl,rfl⟩
  | false =>
    exfalso
    obtain ⟨_,no,run⟩ := bound run
    cases ok_inj no
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run

theorem put_ok {file out : Slice Std.U8} {at_ base : Std.U64} {t : Target} {i386 b : Bool} (small : base.val+t.rva.val < 2^64)
    (run : pointers.put file at_ t base i386 = ok (.Ok b,out)) :
    b = inImage t ∧ at_.val+(bytes i386 base.val t).length ≤ file.val.length ∧ raw out.val = store (raw file.val) at_.val (bytes i386 base.val t) ∧
      held base.val t < 2^(if i386 then 32 else 64) := by
  unfold pointers.put at run
  simp only [same_address] at run
  obtain ⟨n,kind,run⟩ := bound run
  have n_ : n = !inImage t := by
    unfold bald_pe_write_types.RelocTarget.absolute at kind
    obtain ⟨y,which,kind⟩ := bound kind
    cases ok_inj kind
    cases h : t.kind <;> rw [h] at which <;> cases ok_inj which <;> simp [inImage,h]
  obtain ⟨address,sum,run⟩ := bound run
  have is : address.val = held base.val t := by
    unfold held
    subst n_
    cases h : inImage t with
    | true =>
      simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,not_false_eq_true,ite_true] at sum ⊢
      first | exact sum64 sum small | (cases ok_inj sum; exact wrapped64 small)
    | false =>
      simp only [h,Bool.not_false,not_true_eq_false,ite_false,Bool.false_eq_true] at sum ⊢
      cases ok_inj sum; rfl
  obtain ⟨r,narrow,yes,no⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec at_)
  obtain ⟨r',narrow',run⟩ := bound run
  cases ok_inj (narrow.symm.trans narrow')
  obtain ⟨cf,tried,run⟩ := bound run
  by_cases fits : at_.val ≤ Std.Usize.max
  swap
  · obtain rfl := no (by omega)
    cases ok_inj tried
    exact (failed run).elim
  obtain ⟨k,rfl,isk⟩ := yes fits
  cases ok_inj tried
  obtain ⟨stored,file1,wrote,_,when_,then_⟩ := FastFields.address_stored file k address i386
  have done_ : stored = true ∧ (!n) = b ∧ file1 = out := by
    cases i386 with
    | false =>
      obtain ⟨⟨_,_⟩,wrote',run⟩ := bound run
      cases ok_inj (wrote.symm.trans wrote')
      exact refused run
    | true =>
      obtain ⟨r1,_,run⟩ := bound run
      obtain ⟨r2,mapped,run⟩ := bound run
      obtain ⟨cf,tried,run⟩ := bound run
      cases r2 with
      | Err => cases ok_inj tried; exact (failed run).elim
      | Ok =>
        cases ok_inj tried
        obtain ⟨⟨_,_⟩,wrote',run⟩ := bound run
        cases ok_inj (wrote.symm.trans wrote')
        exact refused run
  obtain ⟨rfl,rfl,rfl⟩ := done_
  obtain ⟨room,low⟩ := when_.mp rfl
  have are := then_ rfl
  rw [is,isk] at are
  refine ⟨by simp [n_],by simpa [bytes,isk] using room,are,?_⟩
  cases i386 with
  | true => have := low rfl; rw [is] at this; exact this
  | false => rw [← is]; exact address.hmax

/-- A pointer in the output section `s`. -/
def part (s : bald_pe_write_plan.OutSec) (i386 : Bool) (base : Nat) (p : Std.U64 × Target) : PeParts.Part :=
  ⟨false,s.file_off.val+p.1.val,bytes i386 base p.2,false⟩

/-- No sum of a pointer's addresses wraps. -/
def Small (s : bald_pe_write_plan.OutSec) (base : Std.U64) (p : Std.U64 × Target) : Prop :=
  s.file_off.val+p.1.val < 2^64 ∧ s.rva.val+p.1.val < 2^64 ∧ base.val+p.2.rva.val < 2^64

variable {R : Type u} {X : Type} (it : Iterator R (core.result.Result (Std.U64 × Target) anyhow.Error))
  {F : X → core.result.Result (Std.U64 × Target) anyhow.Error → Prop} {ahead : R → List X → Prop}

/-- What the loop did for the pointers `ps`. -/
structure Wrote (s : bald_pe_write_plan.OutSec) (i386 : Bool) (base : Nat) (file out : Slice Std.U8) (ps : List (Std.U64 × Target)) : Prop where
  each : ∀ p ∈ ps, s.file_off.val+p.1.val+(bytes i386 base p.2).length ≤ file.val.length ∧ held base p.2 < 2^(if i386 then 32 else 64)
  bytes : raw out.val = PeParts.run PeParts.into (raw file.val) (ps.map (part s i386 base))

private theorem loop_pointers (yields : Yields it.next F ahead) (s : bald_pe_write_plan.OutSec) (base : Std.U64) (i386 : Bool) (xs : List X) :
    ∀ {i : R} {file out : Slice Std.U8} {old new}, ahead i xs → (∀ x ∈ xs, ∀ p, F x (.Ok p) → Small s base p) →
      pointers.write_loop it i file s base i386 old = ok (.Ok new,out) →
      ∃ ps : List (Std.U64 × Target), List.Forall₂ (fun x p => F x (.Ok p)) xs ps ∧
        sites new = sites old ++ ps.flatMap (fun p => moves i386 (s.rva.val+p.1.val) p.2) ∧ Wrote s i386 base.val file out ps := by
  induction xs with
  | nil =>
    intro i file out old new here _ run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,j⟩,next,run⟩ := bound run
    obtain rfl := yields.stop here next
    cases ok_inj run
    cases rest
    exact ⟨[],.nil,by simp,⟨by simp,rfl⟩⟩
  | cons x xs ih =>
    intro i file out old new here small run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,j⟩,next,run⟩ := bound run
    obtain ⟨r,rfl,came,left_⟩ := yields.step here next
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
    obtain ⟨offset,t⟩ := w
    cases ok_inj tried
    obtain ⟨low1,low2,low3⟩ := small _ (.head _) _ came
    obtain ⟨at_,sum,run⟩ := bound run
    have isat : at_.val = s.file_off.val+offset.val := by
      first | exact sum64 sum low1 | (cases ok_inj sum; exact wrapped64 low1)
    obtain ⟨⟨r,file1⟩,put,run⟩ := bound run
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
    obtain ⟨rfl,room,are,holds⟩ := put_ok low3 put
    rw [isat] at room are
    have size : file1.val.length = file.val.length := by
      have := congrArg List.length are
      rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length]; exact room),PeBytes.raw_length] at this
    have go : ∃ mid, c = .cont (j,file1,mid) ∧ sites mid = sites old ++ moves i386 (s.rva.val+offset.val) t := by
      cases h : inImage t with
      | true =>
        simp only [h,ite_true] at run
        obtain ⟨kind,which,run⟩ := bound run
        obtain ⟨p,sum,run⟩ := bound run
        have is : p.val = s.rva.val+offset.val := by
          first | exact sum64 sum low2 | (cases ok_inj sum; exact wrapped64 low2)
        obtain ⟨mid,grown,run⟩ := bound run
        cases ok_inj run
        refine ⟨mid,rfl,?_⟩
        cases i386 <;> cases ok_inj which <;>
          simp [sites,pushed grown,moves,h,is,bald_pe_write_plan.IMAGE_REL_BASED_HIGHLOW,bald_pe_write_plan.IMAGE_REL_BASED_DIR64]
      | false =>
        simp only [h,Bool.false_eq_true,ite_false] at run
        cases ok_inj run
        exact ⟨old,rfl,by simp [moves,h]⟩
    obtain ⟨mid,rfl,grown⟩ := go
    obtain ⟨ps,those,all,each,wrote⟩ := ih left_ (fun x mem => small x (.tail _ mem)) rest
    refine ⟨(offset,t)::ps,.cons came those,by rw [all,grown]; simp,?_,?_⟩
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨room,holds⟩
      · have := each p mem; rwa [size] at this
    · rw [wrote,are]; rfl

/-- **Every pointer that the caller lists is written,** and the list of base relocations has those that hold an address in the image. -/
theorem pointers_written (yields : Yields it.next F ahead) {s : bald_pe_write_plan.OutSec} {base : Std.U64} {i386 : Bool} {xs : List X} {i : R}
    (here : ahead i xs) (small : ∀ x ∈ xs, ∀ p, F x (.Ok p) → Small s base p) {file out : Slice Std.U8} {new}
    (run : pointers.write it file s base i386 i = ok (.Ok new,out)) :
    ∃ ps : List (Std.U64 × Target), List.Forall₂ (fun x p => F x (.Ok p)) xs ps ∧
      sites new = ps.flatMap (fun p => moves i386 (s.rva.val+p.1.val) p.2) ∧ Wrote s i386 base.val file out ps := by
  obtain ⟨ps,h⟩ := loop_pointers it yields s base i386 xs here small run
  exact ⟨ps,by simpa [sites] using h⟩

#print axioms pointers_written
end LocalPointers
