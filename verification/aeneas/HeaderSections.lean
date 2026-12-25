import HeaderHandover
import HeaderKinds

/-! The sections that the headers PT_DYNAMIC, PT_INTERP, PT_GNU_PROPERTY and PT_GNU_EH_FRAME name in a link without a script, dynamic ones included:
`bald_output_header_layout::of` takes them from the finished layout. -/
open Aeneas Aeneas.Std Result
namespace HeaderSections
open HeaderHandover
variable {σ : Type} [bald_output_header_layout.Foreign σ]

theorem fetch {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  simp [h]

/-- The dynamic section, if it has contents. -/
def dynamic (x : Layout (σ := σ)) : Option From.Id := x.dynamic.info.bind fun i =>
  if (x.sections.outsecs.val[UScalar.val (ty := .U32) i.layout.dynamic_sec]?).any (·.size.val ≠ 0) then some i.layout.dynamic_sec else none

/-- What `of` takes from the layout for PT_INTERP and PT_DYNAMIC. -/
def tables (x : Layout (σ := σ)) : Option bald_output_header_layout.bald_output_program_headers.DynamicHeaderSections :=
  if x.dynamic.info.isSome ∨ x.synthetic.interp_phdr.isSome then some ⟨x.synthetic.interp_phdr,dynamic x⟩ else none

/-- A link without a script, whose sections exist. -/
structure Whole (x : Layout (σ := σ)) : Prop where
  script : x.script.script_phdrs = none
  inside : ∀ id ∈ x.sections.order.val, UScalar.val (ty := .U32) id < x.sections.outsecs.val.length
  dynamic : ∀ i, x.dynamic.info = some i → UScalar.val (ty := .U32) i.layout.dynamic_sec < x.sections.outsecs.val.length

/-- The writer's part of a layout. -/
def passed (x : Layout (σ := σ)) (found : Option From.Id) : From.Headers := { written x found with dynamic := tables x }

theorem dynamic_exact {x : Layout (σ := σ)} (s : Whole x) : bald_output_header_layout.dynamic x = ok (tables x) := by
  unfold bald_output_header_layout.dynamic tables dynamic
  cases e : x.dynamic.info with
  | none => cases f : x.synthetic.interp_phdr <;> simp
  | some i =>
    have lt := s.dynamic i e
    have g := List.getElem?_eq_getElem lt
    generalize x.sections.outsecs.val[UScalar.val (ty := .U32) i.layout.dynamic_sec] = o at g
    have same : (UScalar.cast .Usize (src_ty := .U32) i.layout.dynamic_sec).val = UScalar.val (ty := .U32) i.layout.dynamic_sec := by simp
    have run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice From.Section) x.sections.outsecs (UScalar.cast .Usize (src_ty := .U32) i.layout.dynamic_sec) = ok o := by
      exact fetch (by rw [same]; exact g)
    simp only [bald_output_header_layout.bald_layout_merge_types.OutputSectionId.index,bind_ok,run]
    by_cases z : o.size.val = 0
    · have : ¬o.size > 0#u64 := by scalar_tac
      simp [this,g,z]
    · have : o.size > 0#u64 := by scalar_tac
      simp [this,g,z]

/-- `of` returns this for each link without a script. -/
theorem all {x : Layout (σ := σ)} (s : Whole x) : ∃ found, bald_output_header_layout.of x = ok (passed x found) ∧
    (x.metadata.gnu_property = none → found = none) ∧ Property x.sections.order.val x.sections.outsecs.val found ∧
    (x.metadata.gnu_property.isSome → found = none → ∀ id ∈ x.sections.order.val, ∀ o, x.sections.outsecs.val[UScalar.val (ty := .U32) id]? = some o → ¬Titled o) := by
  obtain ⟨found,run,none_,p,all_⟩ := property x.metadata.gnu_property.isSome x.sections.order.slice x.sections.outsecs.slice s.inside
  refine ⟨found,?_,fun e => none_ (by rw [e]; rfl),p,all_⟩
  have relro : bald_output_header_layout.relro x.dynamic = ok (written x found).relro := by
    unfold bald_output_header_layout.relro written; split <;> rfl
  have sframe : bald_output_header_layout.sframe x = ok (written x found).sframe_sec := by
    unfold bald_output_header_layout.sframe written; cases x.metadata.sframe <;> rfl
  unfold bald_output_header_layout.of
  have run : bald_output_header_layout.gnu_property (core.option.Option.is_some x.metadata.gnu_property)
      x.sections.order.slice x.sections.outsecs.slice = ok found := run
  simp only [deref,dynamic_exact s,relro,sframe,run,s.script,core.option.Option.as_deref,bind_ok]
  cases a : x.image.pie <;> cases b : x.dynamic.shared <;> cases c : x.target.lld <;> simp [passed,written,a,b,c]

variable (x : Layout (σ := σ)) (found : Option From.Id)
/-- The writer finds the loader's name and the dynamic section where the layout has them. -/
theorem interpreter_is : HeaderKinds.interpreter (given (passed x found)) = x.synthetic.interp_phdr := by
  unfold HeaderKinds.interpreter given passed tables dynamic
  cases e : x.dynamic.info <;> cases f : x.synthetic.interp_phdr <;> simp

theorem dynamic_is : HeaderKinds.dynamic (given (passed x found)) = dynamic x := by
  unfold HeaderKinds.dynamic given passed tables dynamic
  cases e : x.dynamic.info <;> cases f : x.synthetic.interp_phdr <;> simp

#print axioms all
#print axioms interpreter_is
#print axioms dynamic_is
end HeaderSections
