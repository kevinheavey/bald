import HeaderFits125
import HeaderSections

/-! The header writer and the layout claim read the same special sections.
No-script property lookup is a scan of the order, even though the metadata
already has an ID. Use both directions of HeaderSections.all to justify it. -/
open Aeneas Aeneas.Std Result
namespace HeaderFits125
open SystemLink.Stages (LayoutInput LayoutResult)
open LoadStage HeaderHandover
variable {σ : Type} [bald_output_header_layout.Foreign σ]

def row (s : Step.Section) : Row :=
  ⟨NameBytes.bytes s.name,s.flags.val,s.sh_type.val,s.size.val,s.align.val⟩

def output (s : From.Section) : Row :=
  ⟨NameBytes.bytes s.name,s.flags.val,s.sh_type.val,s.size.val,s.align.val⟩

def rows (x : Layout (σ := σ)) := x.sections.outsecs.val.map output
def number (i : From.Id) := UScalar.val (ty := .U32) i
def order (x : Layout (σ := σ)) := x.sections.order.val.map number

def requests (x : Layout (σ := σ)) : Requests :=
  ⟨(HeaderSections.dynamic x).map number,x.synthetic.interp_phdr.map number,
    x.metadata.gnu_property.isSome,x.synthetic.eh_hdr_sec.map number⟩

def source (x : Layout (σ := σ)) : Role → Option From.Id
  | .dynamic => HeaderSections.dynamic x
  | .interpreter => x.synthetic.interp_phdr
  | .properties => x.metadata.gnu_property.map (·.section)
  | .frameIndex => x.synthetic.eh_hdr_sec

variable {x : Layout (σ := σ)} {u : LayoutInput} {v : LayoutResult}
  {before final_ : Slice Step.Section}

/-- Data preserved by the untranslated moves. Ignore changes of address,
offset and rank, and allow unrelated sections to grow during assignment. -/
structure Kept (x : Layout (σ := σ)) (before final_ : Slice Step.Section) : Prop where
  last : final_.val.map row = rows x
  notes : ∀ (j : Nat) s, (rows x)[j]? = some s → titled .properties s →
    (before.val.map row)[j]? = some s

/-- These tests read no program headers and no result of the property search. -/
def valid (x : Layout (σ := σ)) (u : LayoutInput) (v : LayoutResult) : Bool :=
  (requests x).valid (rows x) (order x) u.extras v.seats &&
  [Role.dynamic,.interpreter,.properties,.frameIndex].all fun r =>
    selects (rows x) r ((source x r).map number)

private theorem title {s : From.Section} : titled .properties (output s) ↔ Titled s := by
  simp only [titled,Bool.and_eq_true,beq_iff_eq]
  rfl

private theorem readAt {j : Nat} {s : Row} (h : (rows x)[j]? = some s) :
    ∃ t, x.sections.outsecs.val[j]? = some t ∧ output t = s := by
  rw [rows,List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

theorem identity (w : HeaderSections.Whole x) (h : valid x u v) :
    bald_output_header_layout.of x = ok (HeaderSections.passed x (source x .properties)) := by
  obtain ⟨found,run,off,hit,miss⟩ := HeaderSections.all w
  suffices found = source x .properties by rwa [this] at run
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  have plan := Requests.checked h.1 .properties
  have sel := h.2 .properties (by simp)
  cases e : x.metadata.gnu_property with
  | none => simp [source,e,off e]
  | some m =>
    have on : x.metadata.gnu_property.isSome := by simp [e]
    change check _ _ _ _ x.metadata.gnu_property.isSome at plan
    rw [on] at plan
    obtain ⟨p,s,_,mem,at_,tagged,_,_,unique⟩ := active plan
    simp only [source,e,Option.map_some] at sel ⊢
    obtain ⟨t,ht,nt⟩ := selected sel
    have same := unique _ t ht nt
    cases found with
    | none =>
      obtain ⟨i,mi,eq⟩ := List.mem_map.mp mem
      obtain ⟨o,ho,rfl⟩ := readAt at_
      rw [← eq] at ho
      exact absurd (title.mp tagged) (miss on rfl i mi o ho)
    | some i =>
      obtain ⟨_,o,ho,no⟩ := hit i rfl
      have get : (rows x)[number i]? = some (output o) := by rw [rows,List.getElem?_map,number,ho]; rfl
      exact congrArg some (UScalar.eq_of_val_eq ((unique _ _ get (title.mpr no)).trans same.symm))

#print axioms identity
end HeaderFits125
