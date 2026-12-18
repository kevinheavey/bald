import LayoutSegments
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
  tls_layout_in.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1OutputSectionBool
abbrev reserveFn :=
  has_tls_sections_in.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool
abbrev selected := IteratorFilter scan chooseFn
abbrev keep (lld : Bool) (s : OutputSection) := Mir.chosen lld (view s)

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

theorem choose (lld : Bool) (s : OutputSection) :
    chooseFn.call_mut lld s = ok (keep lld s,lld) := by
  simp only [tls_layout_in.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1OutputSectionBool.call_mut,
    mask, lift, bind_ok, flagTest, sizeTest, hosted, keep, Mir.chosen]
  split_ifs <;> rfl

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
