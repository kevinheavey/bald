import LayoutSegments
import IteratorIndex
import IteratorStream
import DynTlsLayoutMir

open Aeneas Aeneas.Std Result bald_layout_segments
open core.iter.traits.iterator IteratorStream
open bald_layout_merge_types bald_output_section_bits

namespace Relr.Dynamic.TlsLayout.Extracted

def view (s : OutputSection) : Mir.Section where
  flags := s.flags.val
  addr := s.addr.val
  lma := s.lma.val
  offset := s.offset.val
  size := s.size.val
  align := s.align.val
  nobits := decide (s.sh_type = 8#u32)
  inputs := (s.inputs &&& (1#u8 ||| 2#u8)) != 0#u8

abbrev scan := IteratorSliceIter OutputSection
abbrev chooseFn :=
  tls_layout_in.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2OutputSectionOptionShared3OutputSection
abbrev reserveFn :=
  has_tls_sections_in.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool
abbrev indexed := IteratorEnumerate scan
abbrev selected := IteratorFilterMap indexed chooseFn
abbrev Members := Slice Std.Usize
abbrev indices (members : Members) := members.val.map UScalar.val
abbrev chosen (lld : Bool) (members : Members) (i : Nat) (s : OutputSection) :=
  Mir.includeAt lld (indices members) i (view s)
abbrev selectedSections (lld : Bool) (members : Members) :=
  Mir.selectedFrom view lld (indices members) 0

theorem mask : bald_elf_types.SHF_TLS = ok 1024#u64 := by
  unfold bald_elf_types.SHF_TLS
  change UScalar.shiftLeft 1#u64 10 = _
  unfold UScalar.shiftLeft
  rw [ite_eq_left (show 10 < UScalarTy.U64.numBits by decide)]
  congr 1

theorem hosted (s : OutputSection) : HostedInputs.any s.inputs = ok (view s).inputs := by
  simp only [HostedInputs.any, HostedInputs.ORDINARY, HostedInputs.MERGED, lift, bind_ok, view]

theorem nobits (s : OutputSection) : OutputSection.is_nobits s = ok (view s).nobits := by
  simp [OutputSection.is_nobits, view, bald_elf_types.SHT_NOBITS]

theorem sizeTest (s : OutputSection) : (s.size != 0#u64) = ((view s).size != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, view, ne_eq]
  scalar_tac

theorem flagTest (s : OutputSection) :
    (s.flags &&& 1024#u64 != 0#u64) = (((view s).flags &&& 1024) != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, view, ne_eq]
  scalar_tac

theorem member (members : Members) (i : Std.Usize) :
    core.slice.Slice.contains core.cmp.PartialEqUsize members i =
      ok ((indices members).contains i.val) := by
  unfold core.slice.Slice.contains indices
  generalize members.val = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cmp : core.cmp.PartialEqUsize.eq i x = ok (i.val == x.val) := by
      change ok (decide (i = x)) = _
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq]
      scalar_tac
    rw [List.anyM_cons, cmp, bind_tc_ok, ih, List.map_cons, List.contains_cons]
    cases i.val == x.val <;> rfl

theorem choose (lld : Bool) (members : Members) (i : Std.Usize) (s : OutputSection) :
    tls_layout_in.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2OutputSectionOptionShared3OutputSection.call_mut (lld,members) (i,s) =
      ok (@Prod.mk (Option OutputSection) tls_layout_in.closure
        (if chosen lld members i.val s then some s else none) (lld,members)) := by
  unfold tls_layout_in.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2OutputSectionOptionShared3OutputSection.call_mut
  dsimp! only
  simp only [mask, lift, bind_ok, flagTest, sizeTest, hosted, member, chosen, Mir.includeAt,
    Mir.chosen, core.bool.Bool.then_some]
  by_cases a : ((view s).flags &&& 1024 != 0) <;>
    by_cases b : ((view s).size != 0) <;> cases lld <;>
    by_cases c : (view s).inputs <;>
    simp [a,b,c]

open Relr.Dynamic.Extracted in
theorem readSections (ss : Slice OutputSection) (lld : Bool) (members : Members)
    (i : Std.Usize) (xs : List OutputSection) (h : ss.val.drop i.val = xs) :
    Reads selected.next ⟨enumerate ss i,(lld,members)⟩
      (Mir.selectedFrom view lld (indices members) i.val xs) := by
  induction xs generalizing i with
  | nil =>
    have finish := stop ss i h
    unfold advance at finish
    apply Reads.nil (j := ⟨enumerate ss i,(lld,members)⟩)
    change core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _ = _
    unfold core.iter.adapters.filter_map.FilterMap.next
    rw [loop.eq_def]
    simp [finish]
  | cons s xs ih =>
    obtain ⟨j,_,hj,more,rest,_⟩ := stepEnum ss i s xs h
    unfold advance at more
    specialize ih j rest
    rw [Mir.selectedFrom, ← hj]
    by_cases keep : chosen lld members i.val s
    · rw [ite_eq_left keep]
      refine Reads.cons ?_ ih
      change core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _ = _
      unfold core.iter.adapters.filter_map.FilterMap.next
      rw [loop.eq_def]
      simp [more, choose, keep]
      dsimp! only
      simp
    · rw [ite_eq_right keep]
      refine ih.rewind ?_
      change core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _ =
        core.iter.adapters.filter_map.FilterMap.next indexed chooseFn _
      unfold core.iter.adapters.filter_map.FilterMap.next
      rw [loop.eq_def]
      simp [more, choose, keep]
      dsimp! only
      simp

theorem reserve (lld : Bool) (s : OutputSection) :
    reserveFn.call_mut lld s = ok (Mir.reserves lld (view s),lld) := by
  simp only [has_tls_sections_in.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool.call_mut,
    has_tls_sections_in.closure.Insts.CoreOpsFunctionFnTupleShared2OutputSectionBool.call,
    mask, lift, bind_ok, flagTest, sizeTest, hosted, nobits, Mir.reserves, Mir.present]
  split_ifs <;> simp_all

theorem reservation (ss : Slice OutputSection) (lld : Bool) :
    has_tls_sections_in ss lld = ok ((ss.val.map view).any (Mir.reserves lld)) := by
  obtain ⟨j,h⟩ := IteratorStream.any scan reserveFn lld _ (reserve lld) (slice ss)
  simp only [has_tls_sections_in, core.slice.Slice.iter, bind_ok,
    core.slice.iter.IteratorSliceIter.any, List.any_map]
  rw [h, bind_ok]
  rfl

end Relr.Dynamic.TlsLayout.Extracted
