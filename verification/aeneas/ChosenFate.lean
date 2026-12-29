import ChosenMaps
import PeLinkMergingFacts

/-! What Bald does with a request for a name that it has already: what LLD does, as PeLinkMerging says it. -/
open Aeneas Aeneas.Std Result bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open PeParts (spelled)
open ParseRun (same)
open ChosenRequest PeLink.Link
namespace ChosenFate

/-- A request of Bald as the claim sees it, and whether an object made it. -/
def wish (marks : ExportRequest → List String) (a : ExportRequest × Bool) : Wish :=
  ⟨spelled (listed a.1),spelled a.1.target.bytes.val,forward a.1,(number a.1).map (·.val),nameless a.1,marks a.1,a.2⟩

/-- The claim tells apart what Bald does. -/
def Faithful (marks : ExportRequest → List String) (all : List ExportRequest) : Prop :=
  ∀ a ∈ all, ∀ b ∈ all, wish marks (a,false) = wish marks (b,false) → a = b

/-- What the claim has besides names and numbers. -/
def flags (r : ExportRequest) : List String :=
  (if r.data then ["data"] else []) ++ (if r.constant then ["constant"] else []) ++ if r.private then ["private"] else []

private theorem flags_same {a b c d e f : Bool}
    (h : (if a then ["data"] else []) ++ (if b then ["constant"] else []) ++ (if c then ["private"] else []) =
      (if d then ["data"] else []) ++ (if e then ["constant"] else []) ++ if f then ["private"] else []) : a = d ∧ b = e ∧ c = f := by
  revert h
  revert a b c d e f
  decide

/-- **Requests that have no other names are told apart**, as those of every link for x86-64 without `EXPORTAS`. -/
theorem plain_faithful {all : List ExportRequest} (plain : ∀ r ∈ all, r.renames = none) : Faithful flags all := by
  intro a ma b mb h
  have na := plain a ma
  have nb := plain b mb
  obtain ⟨n,t,d,k,x,p,c,r⟩ := a
  obtain ⟨n',t',d',k',x',p',c',r'⟩ := b
  dsimp only at na nb
  subst na nb
  simp only [wish,Wish.mk.injEq,listed] at h
  obtain ⟨called,target,dest,num,less,marks,_⟩ := h
  obtain ⟨one,two,three⟩ := flags_same marks
  dsimp only at one two three
  rw [same_name.mpr (SpelledOrder.spelled_inj called),same_name.mpr (SpelledOrder.spelled_inj target),one,two,three]
  have : d = d' := by cases d <;> cases d' <;> simp_all [forward]
  subst this
  have numbers {i j : core.num.nonzero.NonZero Std.U16 core.num.niche_types.NonZeroU16Inner} (h : i.inner.val.val = j.inner.val.val) : i = j := by
    obtain ⟨⟨i,_⟩⟩ := i
    obtain ⟨⟨j,_⟩⟩ := j
    have : i = j := by scalar_tac
    subst this
    rfl
  have : k = k' := by
    cases k <;> cases k' <;> simp [number,nameless] at num less ⊢ <;> exact numbers num
  rw [this]

/-- **Bald keeps the request that counts.** -/
theorem fate_ok {marks : ExportRequest → List String} {all : List ExportRequest} (tells : Faithful marks all) {p r : ExportRequest} {pd d : Bool}
    (mp : p ∈ all) (mr : r ∈ all) {f} (ran : fate (p,pd) r d = ok f) : f = .Counts ↔ (wish marks (r,d)).beats (wish marks (p,pd)) = true := by
  have target : (p.target.bytes.val = r.target.bytes.val) ↔ (wish marks (p,pd)).target = (wish marks (r,d)).target :=
    ⟨congrArg spelled,SpelledOrder.spelled_inj⟩
  have whole : p = r ↔ (wish marks (p,false)) = wish marks (r,false) := ⟨fun h => by rw [h],tells p mp r mr⟩
  obtain ⟨t,run,is⟩ := request_eq p r
  have beats : (wish marks (r,d)).beats (wish marks (p,pd)) = (forward r && !forward p ||
      decide ((wish marks (p,pd)).target = (wish marks (r,d)).target) && pd && !d && !t) := by
    unfold Wish.beats
    cases d with
    | true => simp [wish]
    | false =>
      have : ({wish marks (p,pd) with directive := false} != wish marks (r,false)) = !t := by
        have : ({wish marks (p,pd) with directive := false} : Wish) = wish marks (p,false) := rfl
        rw [this,bne]
        congr 1
        exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,← whole,is])
      rw [this]
      simp only [wish,Bool.not_false,Bool.and_true]
      rfl
  unfold fate at ran
  simp only [bald_pe_export_request.ExportRequest.target_name,bind_ok,name_eq,forward_ok] at ran
  have texts : decide (p.target.bytes.val = r.target.bytes.val) = decide ((wish marks (p,pd)).target = (wish marks (r,d)).target) :=
    decide_eq_decide.mpr target
  rw [beats,← texts]
  have (x y : Fate) : (ok x : Result Fate) = ok y ↔ y = x := by rw [ok.injEq,eq_comm]
  by_cases three : p.target.bytes.val = r.target.bytes.val
  all_goals
    cases one : forward r
    all_goals
      cases two : forward p
      all_goals
        cases t <;> cases pd <;> cases d
        all_goals
          simp [one,two,three,run,this] at ran ⊢
          simp [ran]

#print axioms fate_ok
#print axioms plain_faithful
end ChosenFate
