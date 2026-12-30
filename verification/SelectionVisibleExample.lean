import SelectionVisible

/-! An example for `shown_open`: a shared library exports `f`, which one object refers to as protected and another one defines with the default visibility. -/
namespace SelectionVisible.Example
open SystemLink SystemLink.Meaning SystemLink.Stages

def user : ObjectFile :=
  {(default : ObjectFile) with
    machine := .x86, path := "user.o", sections := #[default],
    symbols := #[default,⟨"f",2,2,3,.undefined,0,0,0⟩]}
def giver : ObjectFile :=
  {(default : ObjectFile) with
    machine := .x86, path := "giver.o", sections := #[default,⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩],
    symbols := #[default,⟨"f",1,2,0,.inside 1,0,1,0⟩]}
/-- What the objects say about `f`. -/
def log : List Note := [{name := "f", visibility := 3},{name := "f"}]
def chosen : Chosen := {visibility := ({} : Std.HashMap String Nat).insert "f" 3}

def regular (o : Owner) : Bool := match o with | .regular .. => true | _ => false
def fits (p : Selection) : Bool := p.link.source.globals.toList.all (fun g => !regular g.owner || g.visibility == noted log g.name) &&
  (exportable p.options p.link).all (fun k => regular p.link.source.globals[k]!.owner) && (exported p.options p.link).map p.link.name == ["f"]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 15000000
attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity
  Std.HashMap.isEmpty_insert Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity Std.HashSet.ofArray_eq_ofList

private theorem ran : (match Chosen.choose {kind := .shared} [.object user,.object giver] [0,1] with
    | .error _ => false
    | .ok p => fits p) = true := by cbv

private theorem is_regular {o : Owner} (h : regular o = true) : ∃ f i, o = .regular f i := by
  cases o <;> first | exact ⟨_,_,rfl⟩ | cases h

/-- **The condition holds for this link**, which exports `f`. -/
theorem holds : ∃ p, Chosen.choose {kind := .shared} [.object user,.object giver] [0,1] = .ok p ∧ (exported p.options p.link).map p.link.name = ["f"] ∧ chosen.shown p = [] := by
  have ran := ran
  split at ran
  · cases ran
  · next p ok =>
    simp only [fits,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ran
    obtain ⟨⟨rows,own⟩,names⟩ := ran
    refine ⟨p,ok,names,shown_open (log := log) (fun k g at_ f i e => .inl ?_) (fun n v at_ _ => ?_) fun k mk => is_regular (own k mk)⟩
    · have := rows g (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_))
      simpa [regular,e] using this
    · simp only [chosen,Std.HashMap.getElem?_insert] at at_
      split at at_
      · next e => cases Option.some.inj at_; rw [← beq_iff_eq.mp e]; rfl
      · simp at at_

#print axioms holds
end SelectionVisible.Example
