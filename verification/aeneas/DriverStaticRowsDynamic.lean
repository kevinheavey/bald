import DriverStaticRowsRaw
import DriverStaticRowsSearch
import SectionRows

/-! Static tail numbering. The separate Aeneas extraction exposes the
two bodies hidden by the section-header catalog. The unused table_index
branch is bound to failure. A successful run cannot depend on it. -/
namespace DriverStaticRows
open Aeneas Aeneas.Std Result bald_output_section_headers SectionNames
open bald_output_section_links (SectionNumbering)
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure Static (l : TailLayout) : Prop where
  tables : l.dynamic_tables = none
  plt : l.plt_relocations = none
  need : l.verneed_count.val < 2^32
  defs : l.verdef_count.val < 2^32

structure Ordered (l : TailLayout) : Prop where
  valid : ∀ id ∈ l.order.val, SectionRows.number id < l.outsecs.val.length
  few : l.order.val.length < 2^31

variable {l : TailLayout} {n : SectionNumbering}

theorem index (ord : Ordered l) {id} (mem : id ∈ l.order.val) :
    ∃ s, Raw.SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index
      l.outsecs id = ok s := by
  have lt := ord.valid id mem
  obtain ⟨s,read,_⟩ := Straight.result
    (Slice.index_usize_spec l.outsecs (UScalar.cast .Usize (id : Std.U32))
      (by simpa [SectionRows.number] using lt))
  exact ⟨s,by simp [Raw.SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index,
    bald_layout_merge_types.OutputSectionId.index,read]⟩

theorem output (ord : Ordered l) (count : n.output_count = Slice.len l.order)
    {i : Std.Usize} (lt : i.val < l.order.val.length) :
    ∃ y, bald_output_section_links.SectionNumbering.output n i = ok y := by
  have cast : (UScalar.cast .U32 i : Std.U32).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show i.val < 2^32 by have := ord.few; omega)
  have := ord.few
  obtain ⟨y,plus,wrap,_⟩ := Straight.plus32 (UScalar.cast .U32 i) 1#u32 (by rw [cast]; scalar_tac)
  have h : i < n.output_count := by rw [count]; scalar_tac
  exact ⟨y,by simp [bald_output_section_links.SectionNumbering.output,h,lift,plus,wrap,massert]⟩

theorem lookup (ord : Ordered l) (count : n.output_count = Slice.len l.order)
    (key : Slice Std.U8) : ∃ v, Raw.named l n key = ok v := by
  obtain ⟨⟨hit,it⟩,run,bound⟩ := position
    Raw.named.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool
    l.order (l.outsecs,key) (by
      intro id mem
      obtain ⟨s,read⟩ := index ord mem
      refine ⟨s.«name».val.map UScalar.val == key.val.map UScalar.val,?_⟩
      simp [Raw.named.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool,
        Raw.named.closure.Insts.CoreOpsFunctionFnMutTupleShared3OutputSectionIdBool.call_mut,
        read,alloc.boxed.AsRefBox.as_ref,core.slice.cmp.PartialEqSlice.eq_u8])
  simp only [Raw.named,core.slice.Slice.iter,bind_ok,run,uncurry_apply_pair]
  cases hit with
  | none => exact ⟨_,rfl⟩
  | some i => exact output ord count (bound i rfl)

theorem dynamic (st : Static l) (ord : Ordered l) (count : n.output_count = Slice.len l.order) :
    ∃ d, Raw.dynamic_links l n = ok (.Ok d) ∧ d.numbering = n ∧ d.plt_links = none ∧
      d.verneed_count.val = l.verneed_count.val ∧ d.verdef_count.val = l.verdef_count.val := by
  obtain ⟨_,s⟩ := lookup ord count (Array.to_slice
    (Array.make 7#usize [46#u8,100#u8,121#u8,110#u8,115#u8,121#u8,109#u8]))
  obtain ⟨_,t⟩ := lookup ord count (Array.to_slice
    (Array.make 7#usize [46#u8,100#u8,121#u8,110#u8,115#u8,116#u8,114#u8]))
  obtain ⟨a,ra,ha⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec l.verneed_count)
  obtain ⟨b,rb,hb⟩ := Straight.result
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec l.verdef_count)
  obtain ⟨x,rfl,hx⟩ := ha.1 (by have := st.need; scalar_tac)
  obtain ⟨y,rfl,hy⟩ := hb.1 (by have := st.defs; scalar_tac)
  simp only [Raw.dynamic_links,st.tables,st.plt,lift,s,t,bind_ok,uncurry_apply_pair,
    core.option.Option.map,ra,rb,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨_,rfl,rfl,rfl,hx,hy⟩

#print axioms index
#print axioms output
#print axioms lookup
#print axioms dynamic
end DriverStaticRows
