import LeFields
import OutputDynRecords
import RelaTable
import Straight

/-! The relocations of GOT words with an address in this file (`got::write_relative` in `bald-output-dyn-records`), for x86-64. `GotRecords` says which words have one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_records bald_output_dyn_records.bald_got_key
open RelaTable
namespace GotRelative
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

abbrev Layout (σ : Type) [Foreign σ] := context.RelocationLayout (σ := σ)
abbrev Dynamic (σ : Type) [Foreign σ] := context.RelocationInfo (σ := σ)
abbrev Image := bald_parallel_write.image.ImageMut

/-- `bytemuck` casts a relocation to its three numbers, which x86-64 stores with the low byte first. -/
def Casts (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ r : bald_elf_abi.Rela, ∃ b,
  bytemuck.bytes_of (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_elf_abi.Rela.Insts.BytemuckPodPod) r = ok b ∧ b.val.length = 24 ∧
    word b.val 0 = r.r_offset.val ∧ word b.val 8 = r.r_info.val ∧ word b.val 16 = (r.r_addend.val % 2^64).toNat

/-- The relocation that `put` writes. -/
theorem put_row (casts : Casts σ) {layout : Layout σ} (x64 : layout.arch = .X86_64) (out : Image) (at_ : Std.Usize) (r : bald_elf_abi.Rela) {row : Row}
    (site : r.r_offset.val = row.site) (info : r.r_info.val = row.symbol*2^32+row.kind) (addend : (r.r_addend.val % 2^64).toNat = row.addend) (room : at_.val+24 ≤ out.bytes.ptr.val.length) :
    ∃ out' next, layout.put out at_ r = ok (.Ok (),out',next) ∧ next.val = at_.val+24 ∧ Holds out.bytes.ptr.val out'.bytes.ptr.val at_.val [row] := by
  obtain ⟨b,cast_,long,w0,w1,w2⟩ := casts r
  obtain ⟨n,old,back,new,sum,sum',cut,copy,put,is⟩ := LeFields.store out.bytes.ptr b at_ 24#usize long room
  have vn : n.val = at_.val+24 := by
    obtain ⟨m,run,_,vm⟩ := Straight.plusSize at_ 24#usize (by have := out.bytes.ptr.property; change at_.val+24 ≤ _; omega)
    rw [Result.ok_injective (sum.symm.trans run)]; exact vm
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut {start := at_, «end» := n} out.bytes.ptr = ok (old,back) := cut
  have narrow : bald_elf_types.Arch.is_32bit (.X86_64 : bald_elf_types.Arch) = ok false := by simp [bald_elf_types.Arch.is_32bit]
  refine ⟨⟨{ out.bytes with ptr := new }⟩,n,?_,vn,.one (stored is (by omega)) long (w0.trans site) (w1.trans info) (w2.trans addend)⟩
  simp only [context.RelocationLayout.put,x64,narrow,bind_ok,Bool.false_eq_true,ite_false,sum,sum',lift,
    bald_parallel_write.image.ImageMut.Insts.CoreOpsIndexIndexMutRangeUsizeSliceU8.index_mut,cut,cast_]
  simp only [uncurry,bind_ok,copy,put]

/-- An address as the addend. -/
theorem whole (n : Std.U64) : ((UScalar.hcast .I64 n : Std.I64).val % 2^64).toNat = n.val := by
  have small : n.val < 2^64 := n.hBounds
  have same : (UScalar.hcast .I64 n : Std.I64).val = Int.bmod n.val (2^64) := by simp [UScalar.hcast_val_eq]
  have wrapped : Int.bmod n.val (2^64) % ((2^64 : Nat) : Int) = n.val % ((2^64 : Nat) : Int) := Int.bmod_emod
  rw [same]
  omega

/-- What decides about each word. -/
def slots (files : Slice (bald_input_types.ObjectFile (σ := σ))) (resolution : bald_resolve_types.Resolution (σ := σ)) (layout : Layout σ) (dynamic : Dynamic σ)
    (tags : bald_aarch64_memtag.relocations.Tags (σ := σ)) (imports : bald_layout_types.GlobalSet) : got.Slots (σ := σ) :=
  ⟨layout.arch,layout.got,files,layout.values,resolution.values,layout.global_flags,layout.iplt,layout.placements,(layout.merge,layout.outsecs),imports,dynamic.relr_dyn_sec.isSome,tags,resolution⟩

/-- `R_X86_64_RELATIVE` for a word, if it has one. -/
def relative (address : GotEntry → Option Std.U64) (got : Nat) (x : GotEntry × Std.U64) : Option Row := (address x.1).map fun a => ⟨got+x.2.val,8,0,a.val⟩

/-- Loops get the fields one by one. -/
theorem taken {l : Layout σ} {out mid : Image} {at_ next : Std.Usize} {r : bald_elf_abi.Rela} (h : l.put out at_ r = ok (.Ok (),mid,next)) :
    ({ l with arch := l.arch, got := { l.got with size := l.got.size } } : Layout σ).put out at_ r = ok (.Ok (),mid,next) := h

variable {files : Slice (bald_input_types.ObjectFile (σ := σ))} {resolution : bald_resolve_types.Resolution (σ := σ)} {layout : Layout σ} {dynamic : Dynamic σ}
  {tags : bald_aarch64_memtag.relocations.Tags (σ := σ)} {imports : bald_layout_types.GlobalSet} {address : GotEntry → Option Std.U64}

theorem recorded {entry : GotEntry} {a : Option Std.U64} (h : (slots files resolution layout dynamic tags imports).recorded entry = ok (.Ok a)) :
    got.Slots.recorded ⟨layout.arch,{ layout.got with size := layout.got.size },files,layout.values,resolution.values,layout.global_flags,layout.iplt,layout.placements,(layout.merge,layout.outsecs),
      imports,core.option.Option.is_some dynamic.relr_dyn_sec,tags,{ resolution with shards := ⟨resolution.shards.maps,resolution.shards.keyed⟩ }⟩ entry = ok (.Ok a) := h

/-- **Bald writes `R_X86_64_RELATIVE` exactly for the words that `recorded` names**, with the address from there, in the order of the GOT from `at_` on. No other byte changes. -/
theorem written (casts : Casts σ) (x64 : layout.arch = .X86_64) (set : bald_layout_types.GlobalSet.from_slice dynamic.glob_dat (alloc.vec.Vec.len resolution.globals) = ok imports)
    (are : ∀ x ∈ layout.got.entries.val, (slots files resolution layout dynamic tags imports).recorded x.1 = ok (.Ok (address x.1)))
    (fits : ∀ x ∈ layout.got.entries.val, layout.got_addr.val+x.2.val < 2^64) (out : Image) (at_ : Std.Usize)
    (room : at_.val+24*(layout.got.entries.val.filterMap (relative address layout.got_addr.val)).length ≤ out.bytes.ptr.val.length) :
    Ends (·.bytes.ptr.val) (got.write_relative out files resolution layout dynamic tags at_) (fun out next => (.Ok (),out,next)) out.bytes.ptr.val at_.val
      (layout.got.entries.val.filterMap (relative address layout.got_addr.val)) := by
  have kind : bald_elf_arch_dynamic.r_relative (σ := σ) layout.arch = ok 8#u32 := by
    rw [x64]
    simp only [bald_elf_arch_dynamic.r_relative,bald_elf_arch_dynamic.dynamic,bind_ok]
    with_unfolding_all rfl
  unfold got.write_relative
  simp only [set,bind_ok,kind,lift,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter]
  refine Ends.bind (first := fun o n => (.Ok (),o,n)) ?_ fun o n e h => ⟨_,_,rfl,e,h⟩
  unfold got.write_relative_loop
  have items : (core.iter.traits.iterator.IteratorSliceIter (GotEntry × Std.U64)).Yields ⟨layout.got.entries.deref,0⟩ layout.got.entries.val := by
    simpa [alloc.vec.Vec.deref] using core.iter.traits.iterator.Iterator.Yields.ofSlice layout.got.entries.deref 0
  refine Ends.loop (ds := []) items (relative address layout.got_addr.val) rfl (.nil _ _) ?_ ?_ ?_
  · exact room
  · intro x mem i j o a step fits_
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := step
    have is := are x mem
    cases v : address x.1 with
    | none =>
      rw [v] at is
      have one : relative address layout.got_addr.val x = none := by simp only [relative,v,Option.map_none]
      rw [one]
      refine ⟨o,a,?_,rfl,.nil _ _⟩
      simp only [got.write_relative_loop.body,step,bind_ok,uncurry,recorded is,core.result.Result.Insts.CoreOpsTry.branch]
    | some n =>
      rw [v] at is
      have one : relative address layout.got_addr.val x = some ⟨layout.got_addr.val+x.2.val,8,0,n.val⟩ := by simp only [relative,v,Option.map_some]
      rw [one] at fits_ ⊢
      obtain ⟨p,add,wrap,vp⟩ := Straight.plus64 layout.got_addr x.2 (by have := fits x mem; scalar_tac)
      obtain ⟨mid,next,put,vn,held⟩ := put_row casts x64 o a ⟨p,UScalar.cast .U64 8#u32,UScalar.hcast .I64 n⟩ (row := ⟨layout.got_addr.val+x.2.val,8,0,n.val⟩) vp (by simp) (whole n) fits_
      refine ⟨mid,next,?_,vn,held⟩
      simp only [got.write_relative_loop.body,step,bind_ok,uncurry,recorded is,core.result.Result.Insts.CoreOpsTry.branch,add,wrap,lift,taken put]
  · intro k l o a stop here held
    have stop : core.slice.iter.IteratorSliceIter.next k = ok (none,l) := stop
    exact ⟨o,a,by simp only [got.write_relative_loop.body,stop,bind_ok,uncurry],here,held⟩

#print axioms written
end GotRelative
