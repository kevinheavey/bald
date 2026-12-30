import WriteRun
import PlanRun
import FieldOnce
import FieldLoop

/-! **One field.** If `write` succeeds, then the field holds what the relocation's type asks for the target that `plan` got, and the list has the base
relocation that this needs. A call that never runs is the only exception. -/
open Aeneas Aeneas.Std Result bald_pe_image_relocations
open PeLink.Reloc PeRelocWhole
namespace FieldWrite
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Moves := alloc.vec.Vec (Std.U64 × Std.U16)

/-- The writer's input, in the types of the entry about the writer. -/
def seen (i : bald_pe_image_relocations.bald_pe_reloc_field.RelocInput) : _root_.bald_pe_reloc_field.RelocInput where
  target_absolute := i.target_absolute
  machine := i.machine
  field := i.field
  rtype := i.rtype
  target_rva := i.target_rva
  target_section_offset := i.target_section_offset
  target_section_number := i.target_section_number
  site_rva := i.site_rva
  image_base := i.image_base

def short : bald_pe_image_relocations.bald_pe_fast_reloc.Fast → _root_.bald_pe_fast_reloc.Fast
  | .No => .No
  | .Add32 a => .Add32 a
  | .Add64 a => .Add64 a
  | .Rel32 a => .Rel32 a
  | .Address64 a => .Address64 a
  | .Rva32 a => .Rva32 a

/-! Both translations have the same bodies, apart from the names of their types. Aeneas marks constants as irreducible, so all has to be unfolded. -/

private theorem readI32 (f : Slice Std.U8) (k : Std.Usize) : bald_pe_image_relocations.bald_binary_read.endian.Endian.read bald_pe_image_relocations.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little f k =
    _root_.bald_pe_fast_reloc.bald_binary_read.endian.Endian.read _root_.bald_pe_fast_reloc.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError .Little f k := by with_unfolding_all rfl
private theorem readU64 (f : Slice Std.U8) (k : Std.Usize) : bald_pe_image_relocations.bald_binary_read.endian.Endian.read bald_pe_image_relocations.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little f k =
    _root_.bald_pe_fast_reloc.bald_binary_read.endian.Endian.read _root_.bald_pe_fast_reloc.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little f k := by with_unfolding_all rfl
private theorem littleA : (bald_pe_image_relocations.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [bald_pe_image_relocations.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
private theorem littleB : (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp only [_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
private theorem putU32 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U32) :
    bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_image_relocations.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) bald_pe_image_relocations.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
    _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) _root_.bald_pe_fast_reloc.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
private theorem putI32 (f : Slice Std.U8) (k : Std.Usize) (v : Std.I32) :
    bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_image_relocations.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) bald_pe_image_relocations.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
    _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) _root_.bald_pe_fast_reloc.I32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl
private theorem putU64 (f : Slice Std.U8) (k : Std.Usize) (v : Std.U64) :
    bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default (bald_pe_image_relocations.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) bald_pe_image_relocations.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v =
    _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_pe_fast_reloc.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false) _root_.bald_pe_fast_reloc.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) f k v := by
  unfold bald_pe_image_relocations.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_pe_fast_reloc.bald_binary_read.endian.ByteOrder.put_at.default
  rw [littleA,littleB]
  simp only [bind_ok]
  with_unfolding_all rfl

theorem same_apply (file : Slice Std.U8) (i) (m : Moves) :
    bald_pe_image_relocations.bald_pe_reloc_field.apply file i m = _root_.bald_pe_reloc_field.apply file (seen i) m := by with_unfolding_all rfl
theorem same_null (file : Slice Std.U8) (i) :
    bald_pe_image_relocations.bald_pe_reloc_field.forced.null_call file i = _root_.bald_pe_reloc_field.forced.null_call file (seen i) := by with_unfolding_all rfl
theorem same_cut (file : Slice Std.U8) (i) :
    bald_pe_image_relocations.bald_pe_reloc_field.forced.write_null_call file i = _root_.bald_pe_reloc_field.forced.write_null_call file (seen i) := by with_unfolding_all rfl
theorem same_gnu (file : Slice Std.U8) (i) (m : Moves) (fixed : Bool) :
    bald_pe_image_relocations.bald_pe_reloc_field.gnu.apply file i m fixed = _root_.bald_pe_reloc_field.gnu.apply file (seen i) m fixed := by with_unfolding_all rfl
theorem same_relative (file : Slice Std.U8) (r) (x : Std.U64 × Std.U64) :
    bald_pe_image_relocations.bald_pe_gnu_reach.apply_relative file r x = _root_.bald_pe_gnu_reach.apply_relative file r x := by with_unfolding_all rfl
theorem same_fast (f) (file : Slice Std.U8) (k : Std.Usize) (site : Std.U64) (m : Moves) :
    bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast f file k site m = _root_.bald_pe_fast_reloc.apply_fast (short f) file k site m := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.apply_fast _root_.bald_pe_fast_reloc.apply_fast
  cases f <;> simp only [short,readI32,readU64,putU32,putI32,putU64] <;> with_unfolding_all rfl
theorem same_rva (file : Slice Std.U8) (k : Std.Usize) (rva : Std.U64) :
    bald_pe_image_relocations.bald_pe_fast_reloc.write_local_rva file k rva = _root_.bald_pe_fast_reloc.write_local_rva file k rva := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.write_local_rva _root_.bald_pe_fast_reloc.write_local_rva
  simp only [readI32,putU32]
  with_unfolding_all rfl

/-- Where Microsoft's table has a rule, GNU ld's has the same. -/
theorem same_entry (m : PeLink.Machine) (k : Nat) (h : ∀ s, entry .microsoft m k ≠ .refused s) : entry .gnu m k = entry .microsoft m k := by
  cases m with
  | arm64 => rfl
  | x64 =>
    by_cases small : k ≤ 20
    · interval_cases k <;> first | rfl | exact absurd rfl (h _)
    · exfalso
      obtain ⟨n,rfl⟩ : ∃ n, k = n+21 := ⟨k-21,by omega⟩
      exact h _ rfl
  | i386 =>
    by_cases small : k ≤ 20
    · interval_cases k <;> first | rfl | exact absurd rfl (h _)
    · exfalso
      obtain ⟨n,rfl⟩ : ∃ n, k = n+21 := ⟨k-21,by omega⟩
      exact h _ rfl

private theorem amd_is : (bald_pe_image_relocations.bald_coff_types.IMAGE_FILE_MACHINE_AMD64).val = 0x8664 := by with_unfolding_all rfl

open WriteRun (bound ok_inj)

/-- Another description of an error leaves a success alone. -/
private theorem mapped {α ε ε' C : Type} {inst : core.ops.function.FnOnce C ε ε'} {r : core.result.Result α ε} {c : C} {a : α}
    (h : core.result.Result.map_err inst r c = ok (.Ok a)) : r = .Ok a := by
  cases r with
  | Ok x => cases ok_inj h; rfl
  | Err e => obtain ⟨_,_,h⟩ := bound h; cases ok_inj h

private theorem mapped_err {α ε ε' C : Type} {inst : core.ops.function.FnOnce C ε ε'} {r : core.result.Result α ε} {c : C} {e : ε'}
    (h : core.result.Result.map_err inst r c = ok (.Err e)) : ∃ e', r = .Err e' := by
  cases r with
  | Ok x => cases ok_inj h
  | Err e => exact ⟨_,rfl⟩

/-- The shared writer wrote the field, or cut the distance of a call that never runs. -/
theorem shared_run {file after : Slice Std.U8} {i} {moves moved : Moves} {weak : relocations.write.closure}
    (laid : PeRelocApply.Laid (seen i)) (space : moves.val.length < Std.Usize.max)
    (run : bald_pe_write_reloc.apply_reloc_with_weak relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool file i moves weak = ok (.Ok (),after,moved)) :
    _root_.bald_pe_reloc_field.apply file (seen i) moves = ok (.Ok (),after,moved) ∨
    (_root_.bald_pe_reloc_field.forced.null_call file (seen i) = ok true ∧
      relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once weak () = ok true ∧
      _root_.bald_pe_reloc_field.forced.write_null_call file (seen i) = ok (.Ok (),after) ∧ moved = moves) := by
  unfold bald_pe_write_reloc.apply_reloc_with_weak at run
  obtain ⟨⟨r,f,m⟩,first,rest⟩ := bound run
  clear run
  unfold bald_pe_write_reloc.apply_reloc at first
  obtain ⟨⟨r0,f0,m0⟩,did,after_⟩ := bound first
  clear first
  obtain ⟨r1,named,ends⟩ := bound after_
  clear after_
  cases ok_inj ends
  rw [same_apply] at did
  obtain ⟨b,failed,tail⟩ := bound rest
  clear rest
  cases r with
  | Ok u =>
    cases u
    cases ok_inj (show ok false = ok b from failed)
    cases ok_inj tail
    cases mapped named
    exact .inl did
  | Err e =>
    cases ok_inj (show ok true = ok b from failed)
    obtain ⟨e',rfl⟩ := mapped_err named
    obtain ⟨rfl,rfl⟩ := apply_keeps laid space did
    obtain ⟨null,isNull,tail1⟩ := bound ((ite_eq_left rfl).symm.trans tail)
    clear tail
    rcases ParseRun.tested tail1 with ⟨rfl,tail2⟩ | ⟨_,tail2⟩
    swap
    · cases ok_inj tail2
    obtain ⟨yes,falls,tail3⟩ := bound tail2
    rcases ParseRun.tested tail3 with ⟨rfl,tail4⟩ | ⟨_,tail4⟩
    swap
    · cases ok_inj tail4
    obtain ⟨⟨r2,f2⟩,cut_,tail5⟩ := bound tail4
    obtain ⟨r3,named2,tail6⟩ := bound tail5
    cases ok_inj tail6
    cases mapped named2
    rw [same_null] at isNull
    rw [same_cut] at cut_
    exact .inr ⟨isNull,falls,cut_,rfl⟩

/-- GNU ld's narrow fields. -/
theorem narrow_run {file after : Slice Std.U8} {i} {moves moved : Moves} {fixed b : Bool}
    (run : bald_pe_write_reloc.gnu_extensions.apply file i moves fixed = ok (.Ok b,after,moved)) :
    _root_.bald_pe_reloc_field.gnu.apply file (seen i) moves fixed = ok (.Ok b,after,moved) := by
  unfold bald_pe_write_reloc.gnu_extensions.apply at run
  obtain ⟨⟨r0,f0,m0⟩,did,run⟩ := bound run
  obtain ⟨r1,named,run⟩ := bound run
  cases ok_inj run
  cases mapped named
  rw [same_gnu] at did
  exact did

private theorem carry {A B : Type} {x : Result A} {f : A → Result B} {a : A} {y : Result B} (h : x = ok a) (g : f a = y) : (x >>= f) = y := by
  subst h; simpa using g

private theorem sameADDR64 : bald_pe_image_relocations.bald_coff_types.IMAGE_REL_AMD64_ADDR64 = _root_.bald_pe_fast_reloc.bald_coff_types.IMAGE_REL_AMD64_ADDR64 := by with_unfolding_all rfl
private theorem sameADDR32NB : bald_pe_image_relocations.bald_coff_types.IMAGE_REL_AMD64_ADDR32NB = _root_.bald_pe_fast_reloc.bald_coff_types.IMAGE_REL_AMD64_ADDR32NB := by with_unfolding_all rfl
private theorem sameREL32 : bald_pe_image_relocations.bald_coff_types.IMAGE_REL_AMD64_REL32 = _root_.bald_pe_fast_reloc.bald_coff_types.IMAGE_REL_AMD64_REL32 := by with_unfolding_all rfl
private theorem sameREL32_5 : bald_pe_image_relocations.bald_coff_types.IMAGE_REL_AMD64_REL32_5 = _root_.bald_pe_fast_reloc.bald_coff_types.IMAGE_REL_AMD64_REL32_5 := by with_unfolding_all rfl

/-- The short form of a loaded field is the same in both translations, and none of those for debug information. -/
theorem same_loaded (k : Std.U16) (r b : Std.U64) {f} (h : bald_pe_image_relocations.bald_pe_fast_reloc.loaded_amd64 k r b = ok f) :
    _root_.bald_pe_fast_reloc.loaded_amd64 k r b = ok (short f) ∧ ∀ a, short f ≠ .Add64 a := by
  unfold bald_pe_image_relocations.bald_pe_fast_reloc.loaded_amd64 at h
  unfold _root_.bald_pe_fast_reloc.loaded_amd64
  rw [sameADDR64,sameADDR32NB,sameREL32,sameREL32_5] at h
  rcases ParseRun.tested h with ⟨c,h1⟩ | ⟨c,h1⟩
  · rw [ite_eq_left c]
    obtain ⟨i,e,h2⟩ := bound h1
    cases ok_inj h2
    exact ⟨carry e rfl,nofun⟩
  rw [ite_eq_right c]
  clear h
  obtain ⟨n,e,h2⟩ := bound h1
  clear h1
  cases n with
  | Err => cases ok_inj h2; exact ⟨carry e rfl,nofun⟩
  | Ok v =>
    obtain ⟨ri,e1,h3⟩ := bound h2
    obtain ⟨inside,e2,h4⟩ := bound h3
    clear h2 h3
    cases inside with
    | true =>
      obtain ⟨i,e3,h5⟩ := bound ((ite_eq_left rfl).symm.trans h4)
      obtain ⟨i1,e4,h6⟩ := bound h5
      obtain ⟨i2,e5,h7⟩ := bound h6
      obtain ⟨i3,e6,h8⟩ := bound h7
      obtain ⟨i4,e7,h9⟩ := bound h8
      cases ok_inj h9
      exact ⟨carry e (carry e1 (carry e2 (carry e3 (carry e4 (carry e5 (carry e6 (carry e7 rfl))))))),nofun⟩
    | false =>
      rcases ParseRun.tested ((ite_eq_right (by simp)).symm.trans h4) with ⟨d,h5⟩ | ⟨d,h5⟩
      · cases ok_inj h5
        exact ⟨carry e (carry e1 (carry e2 (ite_eq_left d))),nofun⟩
      · cases ok_inj h5
        exact ⟨carry e (carry e1 (carry e2 (ite_eq_right d))),nofun⟩

private theorem site_word (v : Std.U32) : (UScalar.cast .Usize v : Std.Usize).val = v.val := by simp

/-- What the general writer gets for a relocation whose target needs no thunk. -/
def got (inputs : relocations.RelocationInputs) (machine : Std.U16) (site : relocations.FieldSite) (plan : relocations.Plan) : _root_.bald_pe_reloc_field.RelocInput :=
  seen (WriteRun.input inputs machine site plan (plan.target.rva,PlanRun.fixed plan.target))

def dialect (inputs : relocations.RelocationInputs) : Dialect := if inputs.opts.gnu then .gnu else .microsoft

/-- **One field** of a loaded section that needs no thunk. -/
theorem write_fills {output : bald_parallel_write.SharedMut Std.U8} {inputs : relocations.RelocationInputs} {object : bald_coff.CoffObject} {site : relocations.FieldSite}
    {plan : relocations.Plan} {file after : Slice Std.U8} {moves moved : Moves} {self : relocations.Decide} {target : PlanRun.Target}
    (decided : PlanRun.Decided self target site.reloc.rtype plan) (same : self.inputs = inputs)
    (aimed : ∀ a, relocations.aim { output with borrow := () } inputs.prepared site plan = ok (.Ok a) → a = (plan.target.rva,PlanRun.fixed plan.target))
    (never : ∀ f i b e out, relocations.refused inputs f i site plan.target b e ≠ ok (.Ok (),out))
    (laid : PeRelocApply.Laid (got inputs self.machine site plan)) (near : site.rva.val < 2^32) (space : moves.val.length < Std.Usize.max)
    (room : ∀ u, entry (dialect inputs) (PeRelocApply.machine (got inputs self.machine site plan)) site.reloc.rtype.val = .rule u →
      (got inputs self.machine site plan).field.val+u.field.width ≤ file.val.length)
    (run : relocations.write output inputs object self.machine file site plan moves = ok (.Ok (),after,moved)) :
    Fills (entry (dialect inputs) (PeRelocApply.machine (got inputs self.machine site plan)) site.reloc.rtype.val) (got inputs self.machine site plan) file after moves moved ∨
    (_root_.bald_pe_reloc_field.forced.null_call file (got inputs self.machine site plan) = ok true ∧
      relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once (inputs,object,site.section,site.reloc.symbol) () = ok true ∧
      Fills (.rule ⟨.relative 4,.bytes 4 .wrap⟩) (got inputs self.machine site plan) file after moves moved) := by
  subst same
  obtain ⟨_,_,noBase,_,_,quick⟩ := decided
  have still : ∀ f r x g, bald_pe_image_relocations.bald_pe_gnu_reach.apply_relative f r x = ok (false,g) → g = f := by
    rintro f r ⟨a,b⟩ g h
    rw [same_relative] at h
    obtain ⟨⟨done,out⟩,did,is⟩ := Straight.result (Gnu.Reach.relative_exact f r a b)
    cases ok_inj (did.symm.trans h)
    split at is
    · cases is.1
    · exact is.2
  have untouched : ∀ f i b fixed g c, bald_pe_write_reloc.gnu_extensions.apply f i b fixed = ok (.Ok false,g,c) → g = f ∧ c = b :=
    fun f i b fixed g c h => gnu_false (narrow_run h)
  have refusal : ∀ {e : PeLink.Reloc.Entry} {i f a m n}, Fills e i f a m n → ∀ s, e ≠ .refused s := by
    rintro e i f a m n h s rfl; exact h
  have table : ∀ {f a m n}, Fills (entry .microsoft (PeRelocApply.machine (got self.inputs self.machine site plan)) site.reloc.rtype.val) (got self.inputs self.machine site plan) f a m n →
      Fills (entry (dialect self.inputs) (PeRelocApply.machine (got self.inputs self.machine site plan)) site.reloc.rtype.val) (got self.inputs self.machine site plan) f a m n := by
    intro f a m n h
    unfold dialect
    split
    · rw [same_entry _ _ (refusal h)]; exact h
    · exact h
  rcases WriteRun.write_run output self.inputs object self.machine site plan still untouched noBase run with fast | ⟨f,b,a,first,aim,full⟩
  · left
    rw [same_fast] at fast
    rcases quick with no | ⟨x64,moving,form⟩
    · rw [no] at fast; cases ok_inj fast
    obtain ⟨form,loaded⟩ := same_loaded _ _ _ form
    obtain ⟨g,is,yes,none⟩ := FastRelocs.loaded_means (dialect self.inputs) site.reloc.rtype plan.target.rva self.inputs.opts.image_base
      (PeRelocApply.place (got self.inputs self.machine site plan)) (PeRelocApply.target (got self.inputs self.machine site plan)) rfl (ite_eq_right (by show ¬PlanRun.fixed plan.target = true; rw [moving]; simp)) moving
    cases ok_inj (form.symm.trans is)
    have amd : PeRelocApply.machine (got self.inputs self.machine site plan) = .x64 := by
      show (if self.machine.val = _ then _ else if self.machine.val = _ then _ else _) = _
      rw [x64,amd_is]; rfl
    rw [amd] at room ⊢
    by_cases c : site.reloc.rtype.val = 1 ∨ (site.reloc.rtype.val = 3 ∨ 4 ≤ site.reloc.rtype.val ∧ site.reloc.rtype.val ≤ 9) ∧ plan.target.rva.val < 2^32
    · obtain ⟨u,rule,means⟩ := yes c
      rw [show entry _ .x64 _ = _ from rule] at room ⊢
      exact FieldOnce.fast_fills means loaded near (room u rfl) space fast
    · rw [none c] at fast
      cases ok_inj fast
  rw [same_fast] at first
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using FieldLoop.fast_moves first)
  cases aimed a aim
  cases full with
  | relative gnu moving x64 did same =>
    left
    subst same
    rw [same_relative] at did
    obtain ⟨kinds,fills⟩ := FieldOnce.relative_fills (i := got self.inputs self.machine site plan) rfl (site_word _) moving _ did
    have amd : PeRelocApply.machine (got self.inputs self.machine site plan) = .x64 := by
      show (if self.machine.val = _ then _ else if self.machine.val = _ then _ else _) = _
      rw [x64,amd_is]; rfl
    refine table ?_
    rw [amd,show entry .microsoft .x64 _ = _ from PeRelocApply.x64_type site.reloc.rtype kinds.1 kinds.2]
    exact fills
  | narrow gnu kind did =>
    left
    have did := narrow_run did
    have fills := gnu_fills space (gnu_machine did) did
    unfold dialect
    rw [ite_eq_left gnu]
    exact fills
  | shared did =>
    rcases shared_run laid space did with did | ⟨null,falls,cut_,rfl⟩
    · exact .inl (table (apply_fills laid space did))
    · obtain ⟨fixed,zero,_⟩ := null_is null
      exact .inr ⟨null,falls,null_fills fixed zero _ cut_⟩
  | refused _ did => exact absurd did (never _ _ _ _ _)

/-- Without a thunk the writer aims at the plan's own target. -/
theorem aim_is {output : bald_parallel_write.SharedMut Std.U8} {prepared : bald_pe_write_prepare.Prepared} {site : relocations.FieldSite} {plan : relocations.Plan}
    (direct : ∀ at_ out, bald_pe_relocation_routing.maybe_write_range_thunk output prepared at_ site.reloc.rtype site.rva plan.target = ok (.Ok out) →
      out = (plan.target.rva,PlanRun.fixed plan.target))
    (loaded : plan.debug_target = false) (home : plan.gnu_section_relative = false) {a : Std.U64 × Bool}
    (run : relocations.aim output prepared site plan = ok (.Ok a)) : a = (plan.target.rva,PlanRun.fixed plan.target) := by
  unfold relocations.aim at run
  obtain ⟨_,_,r1⟩ := bound run
  obtain ⟨_,_,r2⟩ := bound r1
  obtain ⟨_,_,r3⟩ := bound r2
  obtain ⟨_,_,r4⟩ := bound r3
  obtain ⟨_,_,r5⟩ := bound r4
  obtain ⟨r,thunk,r6⟩ := bound r5
  clear run r1 r2 r3 r4 r5
  cases r with
  | Err e =>
    exfalso
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at r6
  | Ok v =>
    cases direct _ _ thunk
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,loaded,home,Bool.false_eq_true,ite_false,not_false_eq_true,decide_true] at r6
    cases f : PlanRun.fixed plan.target <;> rw [f] at r6 <;> cases ok_inj r6 <;> rfl

/-- **One field, from the target on.** If `plan` and `write` succeed for a target that has an address or a number, without a thunk, then the field holds
what the table says for the target, and the list has the base relocation that goes with it. `plain` leaves out what GNU ld does with SECTION and SECREL to a number. -/
theorem field_fills {output : bald_parallel_write.SharedMut Std.U8} {object : bald_coff.CoffObject} {site : relocations.FieldSite}
    {plan : relocations.Plan} {file after : Slice Std.U8} {moves moved : Moves} {self : relocations.Decide} {target : PlanRun.Target}
    (loaded : self.dwarf = false) (found : PlanRun.Known target) (plain : self.inputs.opts.gnu = true → PlanRun.inSection site.reloc.rtype → PlanRun.Housed target)
    (planned : relocations.Decide.plan self target site.reloc.rtype = ok (.Ok plan))
    (direct : ∀ at_ out, bald_pe_relocation_routing.maybe_write_range_thunk { output with borrow := () } self.inputs.prepared at_ site.reloc.rtype site.rva target =
      ok (.Ok out) → out = (target.rva,PlanRun.fixed target))
    (never : ∀ f i b e out, relocations.refused self.inputs f i site target b e ≠ ok (.Ok (),out))
    (laid : PeRelocApply.Laid (got self.inputs self.machine site plan)) (near : site.rva.val < 2^32) (space : moves.val.length < Std.Usize.max)
    (room : ∀ u, entry (dialect self.inputs) (PeRelocApply.machine (got self.inputs self.machine site plan)) site.reloc.rtype.val = .rule u →
      site.reloc.virtual_address.val+u.field.width ≤ file.val.length)
    (run : relocations.write output self.inputs object self.machine file site plan moves = ok (.Ok (),after,moved)) :
    plan.target = target ∧
    (Fills (entry (dialect self.inputs) (PeRelocApply.machine (got self.inputs self.machine site plan)) site.reloc.rtype.val) (got self.inputs self.machine site plan) file after moves moved ∨
    (_root_.bald_pe_reloc_field.forced.null_call file (got self.inputs self.machine site plan) = ok true ∧
      relocations.write.closure.Insts.CoreOpsFunctionFnOnceTupleBool.call_once (self.inputs,object,site.section,site.reloc.symbol) () = ok true ∧
      Fills (.rule ⟨.relative 4,.bytes 4 .wrap⟩) (got self.inputs self.machine site plan) file after moves moved)) := by
  have decided := PlanRun.plan_run loaded found planned
  obtain ⟨_,_,_,debug,_,_⟩ := id decided
  obtain ⟨rfl,home⟩ := PlanRun.kept decided plain
  exact ⟨rfl,write_fills decided rfl (fun _ h => aim_is direct debug home h) never laid near space
    (fun u h => by have := room u h; rwa [show (got self.inputs self.machine site plan).field.val = _ from site_word _]) run⟩

#print axioms write_fills
#print axioms aim_is
#print axioms field_fills
end FieldWrite
