import DriverSerialCaller

/-! Compute the contents independently from the reference fields of
whole sections. A checked field can fail its range test. Neither a
successful prefix nor successful execution of any loop is assumed. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage DriverProductionDeferred
open LinkRoutes (Content Stores)
namespace DriverSerialCaller
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {σ L τ : Type} [Foreign σ] [ForeignCalls σ] [bald_output_apply_types.Foreign τ]

abbrev Fields := List LinkLayout.Field

/-- The field plan and its connection to the selected file, before
any test of whether the computed values fit. -/
structure Ready (files : List (Parsed τ)) (p : Part σ L) (fs : Fields) : Prop where
  first : p.first.val = 0
  room : Apply.Roomy p.dst
  tables : ∃ vs flags, Apply.Tables p.job p.obj p.layout vs flags
  rows : ∃ obj, files[p.job.section.file.val]? = some obj ∧
    let rs := obj.rows p.job.section.section.val
    View p.relas rs ∧ p.stop.val = rs.length ∧
    ∀ s, p.make = ok s → ∃ xs l,
      Apply.Follows false p.look s p.dst.val.length (rs.map copyRow) xs p.state l ∧
      (∀ x ∈ xs, Apply.Checked s x) ∧ List.Forall₂ (Apply.Planned p.job.addr.val) xs fs

def fields (p : Part σ L) (fs : Fields) := fs.map (Apply.fieldOf p.job.addr.val)

def fits (p : Part σ L) (fs : Fields) :=
  (fields p fs).all fun f => f.rule.holds f.value

def render (p : Part σ L) (fs : Fields) :=
  (fields p fs).foldlM Apply.Field.put (LinkBytes.bytes p.dst.val)

variable {files : List (Parsed τ)} {p : Part σ L} {fs : Fields}

/-- A full or compact scratch view supplies every read, including
quiet rows which have no corresponding field in the plan. -/
theorem decideSection (speaks : Apply.Speaks σ) (h : Ready files p fs) :
    (fits p fs = true ∧ ∃ l u, p.execute = ok (.Ok false,l,u) ∧
      render p fs = .ok (LinkBytes.bytes u.val)) ∨
    (fits p fs = false ∧ ∃ e l u, p.execute = ok (.Err e,l,u)) := by
  obtain ⟨vs,flags,tables⟩ := h.tables
  obtain ⟨s,made,settled,_⟩ :=
    Apply.new_settled false p.job p.obj p.resolution p.layout p.src p.base tables
  obtain ⟨obj,_,view,count,all⟩ := h.rows
  obtain ⟨xs,l,follow,checked,plan⟩ := all s made
  let rs := obj.rows p.job.section.section.val
  have len : p.first.val + (rs.map copyRow).length = p.stop.val := by
    rw [h.first,List.length_map,Nat.zero_add]; exact count.symm
  have read : ∀ j (hj : j < (rs.map copyRow).length) (i : Std.Usize), i.val = p.first.val + j →
      p.relas.at i = ok (rs.map copyRow)[j] := by
    intro j hj i at_
    rw [List.getElem_map]
    apply view.read
    rw [at_,h.first,Nat.zero_add]
    exact List.getElem?_eq_getElem _
  have fit : fits p fs = true ↔ ∀ f ∈ fs,
      (Apply.fieldOf p.job.addr.val f).rule.holds (Apply.fieldOf p.job.addr.val f).value = true := by
    simp [fits,fields]
  cases test : fits p fs with
  | true =>
    obtain ⟨u,ran,puts⟩ := Apply.section_planned false false settled.guard p.relas
      p.first p.stop p.dst follow len read h.room p.job.addr.val plan (fit.mp test)
    refine .inl ⟨rfl,l,u,?_,puts⟩
    simp only [Part.execute,Part.make,made,bind_tc_ok,ran]
  | false =>
    have bad : ¬ ∀ x ∈ xs, x.rule.holds x.field.value = true := by
      intro allFit
      have := fit.mpr ((Apply.planned_fit follow.agree plan).mpr allFit)
      simp [test] at this
    obtain ⟨x,bad⟩ := Classical.not_forall.mp bad
    obtain ⟨mem,over⟩ := Classical.not_forall.mp bad
    obtain ⟨e,st,u,ran⟩ := Apply.loop_refused false speaks settled.guard p.relas p.stop
      follow checked ⟨x,mem,by simpa using over⟩ p.first p.dst false len read rfl h.room
    refine .inr ⟨rfl,e,st,u,?_⟩
    simp only [Part.execute,Part.make,made,bind_tc_ok]
    exact ran

/-- Independent computation. This uses only the reference encoder,
the initial bytes, placement and plan, with no section execution. -/
def reference (notes acc : Stores) : List (Part σ L) → List Fields → Option Content
  | [], [] => some ⟨acc,notes⟩
  | p :: ps, fs :: rest =>
    if fits p fs then do
      let data ← (render p fs).toOption
      reference notes (acc ++ emit p data) ps rest
    else none
  | _, _ => none

theorem computed (speaks : Apply.Speaks σ) (notes acc : Stores)
    {ps : List (Part σ L)} {plans : List Fields} (ready : List.Forall₂ (Ready files) ps plans) :
    execute notes acc ps = ok (reference notes acc ps plans) := by
  induction ready generalizing acc with
  | nil => rfl
  | cons h _ ih =>
    rw [step,reference]
    rcases decideSection speaks h with ⟨fit,l,u,ran,put⟩ | ⟨fit,e,l,u,ran⟩
    · simp only [propagate,ran,bind_ok,fit,ite_true,put,Except.toOption]
      exact ih _
    · simp [propagate,ran,fit]

#print axioms decideSection
#print axioms computed
end DriverSerialCaller
