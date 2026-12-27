import DriverDiagnosedBinderReturn

/-! Projection compares WeakUndef tags, so it cannot by itself
exclude a Dynamic diagnostic row. Isolate exactly where that matters
for visibility, without assuming the entire post-finish projection. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverResolutionState DriverDiagnoseJoin DriverDiagClosed
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ α : Type} [Foreign δ] [SharedTypes.Foreign α]
  {p : BaldStage.Program α} {j : Job δ} {q : Path δ} {r : Res δ}

def StaticRows (r : Res δ) : Prop :=
  ∀ g ∈ r.globals.val, ∀ u t n w, g.def ≠ .Dynamic u t n w

structure Slots (p : BaldStage.Program α) (j : Job δ) (r : Res δ) : Prop where
  maps : r.file_globals = j.res.file_globals
  files : r.file_globals.val.map (fun row => row.val) = p.binding.files
  size : r.globals.val.length = p.binding.globals.length
  row : ∀ (k : Nat) g, r.globals.val[k]? = some g →
    ∃ b old, p.binding.globals[k]? = some b ∧ j.res.globals.val[k]? = some old ∧
      b.rank = g.rank ∧ b.strong = g.strong ∧ b.visibility = old.visibility ∧
      b.def ≠ .WeakUndef ∧ g.def ≠ .WeakUndef ∧
      (b.visibility ≠ g.visibility →
        ∃ u t n w s, old.def = .Dynamic u t n w ∧
          g = { old with «def» := .Section s, rank := 3#u8, visibility := g.visibility })

theorem slots {σ : Type} [bald_resolve_assign.Foreign σ]
    {first lists} {final : List (BindFinish.Assign.Global (σ := σ))}
    (assembly : DriverProductionEligibility.Assembly first lists final j.res)
    (defined : ∀ g ∈ final, Defined g)
    (same : Projection p j) (out : Outcome q j r) : Slots p j r := by
  obtain ⟨files,size,_⟩ := Outcome.slots q j r out same
  refine ⟨congrArg (fun x => x.file_globals) out.edits.rest,files,size,?_⟩
  intro k g hit
  obtain ⟨old,slot,edit⟩ := out.edits.slot k g hit
  obtain ⟨b,row,rank,strong,vis,tag⟩ := same.globals k old slot
  obtain ⟨a,atA,_,weak⟩ := assembly.copy k old slot
  have no : old.def ≠ .WeakUndef := by
    intro bad
    have h := weak.mp bad
    rcases (defined a (List.mem_of_getElem? atA)).2 with eq | ⟨_,eq⟩
    all_goals rw [eq] at h; cases h
  refine ⟨b,old,row,slot,rank.trans ((out.original _ (List.mem_of_getElem? slot)).trans
    (out.ranks _ (List.mem_of_getElem? hit)).symm),?_⟩
  have noB := mt tag.mp no
  rcases edit with (rfl | ⟨_,rfl⟩) | (rfl | ⟨eligible,s,v,rfl⟩)
  · exact ⟨strong,vis,noB,no,fun ne => False.elim (ne vis)⟩
  · exact ⟨strong,vis,noB,by simp,fun ne => False.elim (ne vis)⟩
  · exact ⟨strong,vis,noB,no,fun ne => False.elim (ne vis)⟩
  · obtain ⟨u,t,n,w,dyn⟩ := eligible.resolve_left no
    exact ⟨strong,vis,noB,by simp,fun _ => ⟨u,t,n,w,s,dyn,rfl⟩⟩

/-- With static diagnostic tags, the exact same stage binding projects
through diagnosis, even when a section alias was zeroed. -/
theorem Slots.project (h : Slots p j r) (same : Projection p j) (static_ : StaticRows j.res) :
    Projection p (actual j r) := by
  refine ⟨same.gc,same.fixed,same.exe,same.files,same.slot,h.files,h.size,?_,same.kept⟩
  intro k g hit
  obtain ⟨b,old,row,slot,rank,strong,_,noB,noG,changed⟩ := h.row k g hit
  refine ⟨b,row,rank,strong,?_,iff_of_false noB noG⟩
  by_contra ne
  obtain ⟨u,t,n,w,_,dyn,_⟩ := changed ne
  exact static_ old (List.mem_of_getElem? slot) u t n w dyn

/-- Copy the actual settled definition across the two Rust type
families. In particular a section keeps both original indices. -/
def definition : BindFinish.Assign.Definition → bald_undefined_diagnose.bald_resolve_types.Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common n a => .Common n a
  | .LinkerDefined => .LinkerDefined
  | .Absolute v n t w => .Absolute v n t w
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic u t n w => .Dynamic u t n w
  | .DiscardedCommon n => .DiscardedCommon n

/-- A constructor-field observation suffices for the static corollary.
No equality between two independently obtained resolutions is needed. -/
theorem copied {σ : Type} [bald_resolve_assign.Foreign σ]
    {final : List (BindFinish.Assign.Global (σ := σ))}
    (defined : ∀ g ∈ final, Defined g)
    (fields : r.globals.val.map (·.def) = final.map (fun a => definition a.def)) :
    StaticRows r := by
  intro g mem u t n w dyn
  have hit := List.mem_map_of_mem (f := fun x => x.def) mem
  rw [fields] at hit
  obtain ⟨a,atA,eq⟩ := List.mem_map.mp hit
  have bad := eq.trans dyn
  rcases (defined a atA).2 with tag | ⟨_,tag⟩
  all_goals simp [tag,definition] at bad

#print axioms copied
#print axioms slots
#print axioms Slots.project
end LinkReference.Equivalence.DriverDiagnosedBinder
