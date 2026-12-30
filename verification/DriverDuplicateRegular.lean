import DriverDuplicateRegularInputs
import DriverStages

/-! GNU static refusal before a program exists. Only the counterfactual
choice used by ClashesFor.twice allows both strong definitions. -/
namespace LinkReference.Equivalence.DriverDuplicateRegular
open LinkReference CoreLink LinkEvaluate
open SystemExample (b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

attribute [cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity
  Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity

evaluated agreed : Bool := SystemLink.Meaning.Covers o1
theorem static_exec : o1.kind = .exec ∧ o1.alone = true := by constructor <;> kernel_rfl

evaluated chosen : CoreLink.Result SystemLink.Choosing :=
  SystemLink.Request.choose {SystemLink.request o1 with multiple := true} (SystemLink.supplied o1 inputs)
noncomputable def choiceOf : CoreLink.Result SystemLink.Choosing → SystemLink.Choosing
  | .ok c => c
  | .error _ => {}
evaluated choice : SystemLink.Choosing := choiceOf chosen
theorem permissive : SystemLink.Request.choose {SystemLink.request o1 with multiple := true}
    (SystemLink.supplied o1 inputs) = .ok choice := by rw [chosen_is,← choice_is]; rfl

evaluated selected : List SystemLink.ObjectFile := choice.files.toList
evaluated dropped : List (Std.HashSet Nat) := choice.dropped.toList
evaluated leftOffers : List (Offer SystemLink.Claim) := (a.summary {}).offers.toList
evaluated rightOffers : List (Offer SystemLink.Claim) := (b.summary {}).offers.toList

theorem left : (⟨"f",2,.regular false⟩ : Offer SystemLink.Claim) ∈ (a.summary {}).offers := by
  rw [← Array.mem_toList_iff,leftOffers_is]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem right : (⟨"f",1,.regular false⟩ : Offer SystemLink.Claim) ∈ (b.summary {}).offers := by
  rw [← Array.mem_toList_iff,rightOffers_is]
  exact List.mem_cons_self

/-- The conflict is between symbol 2 in the first file and symbol 1 in the second. -/
theorem twice : choice.Twice := by
  refine ⟨"f",0,1,2,1,a,b,{},{},.inl (by decide),?_,?_,?_,?_,left,right⟩
  · rw [← Array.getElem?_toList,selected_is]; rfl
  · rw [← Array.getElem?_toList,dropped_is]; rfl
  · rw [← Array.getElem?_toList,selected_is]; rfl
  · rw [← Array.getElem?_toList,dropped_is]; rfl

theorem clashes : ClashesFor inv files args :=
  .twice hands ((go_is _ _).symm.trans opens) (by rw [agreed_is]; rfl)
    (by kernel_rfl) (by kernel_rfl) permissive twice.clash

def diagnostic := "b.o: multiple definition of `f', first defined in a.o"

evaluated strictResult : CoreLink.Result SystemLink.Choosing :=
  (SystemLink.request o1).choose (SystemLink.supplied o1 inputs)

/-- The original request stops at choose, with both paths in command order. -/
theorem strict : (SystemLink.request o1).choose (SystemLink.supplied o1 inputs) =
    .error diagnostic := by rw [strictResult_is]; rfl

-- The two definitions are not the same number.
evaluated tolerated : Bool := (SystemLink.request o1).harmless (SystemLink.supplied o1 inputs)

theorem settles : SystemLink.settleNames o1 inputs = .error diagnostic := by
  have gnu : o1.lazy = false := by kernel_rfl
  unfold SystemLink.settleNames
  rw [SystemLink.resolve_refuses (e := diagnostic) ?_ (by rw [gnu,ite_eq_right (by decide),tolerated_is]; rfl)]; rfl
  unfold SystemLink.attempt SystemLink.Resolved.run
  rw [gnu,ite_eq_right (by decide),strict]; rfl

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

theorem program_error : (System.program j1 : Snapshot _).run files = .error diagnostic := by
  rw [← go_is]
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]; rfl

theorem no_program (p : SystemLink.Meaning.Selection) : ¬ AsksSystemFor inv files args p := by
  rintro ⟨other,_,made,_,_⟩
  have mine := hands
  generalize same : j1 = j at mine
  obtain ⟨_,_,one,_,_,_,_⟩ := mine
  obtain ⟨_,_,two,_,_,_,_⟩ := other
  cases one.symm.trans two
  rw [← same,program_error] at made
  cases made

theorem refused : referenceFor inv files args = none := reference_clashes_for clashes

/-- On these ordinary inputs every strong regular definition must be the
owner of its name in a successful strict binding. File and symbol indices
are both local to this run. -/
def Owns (rows : List (Array (Offer SystemLink.Claim))) (owner : String → Option (Nat × Nat)) : Prop :=
  ∀ file offers, rows[file]? = some offers → ∀ name symbol,
    (⟨name,symbol,.regular false⟩ : Offer SystemLink.Claim) ∈ offers →
    owner name = some (file,symbol)

theorem no_owner (owner : String → Option (Nat × Nat)) :
    ¬ Owns [(a.summary {}).offers,(b.summary {}).offers] owner := by
  intro owns
  have x := owns 0 _ rfl "f" 2 left
  have y := owns 1 _ rfl "f" 1 right
  cases x.symm.trans y

/-- Transfer to driver calls given only soundness of the two observations
on this command. Neither reading nor binding is required to return.
These are obligations for a production instantiation. -/
theorem driven_refused {i : Between} (c : LinkRoutes.Calls i.types)
    (offers : i.Object → Array (Offer SystemLink.Claim))
    (owner : i.Binding → String → Option (Nat × Nat))
    (reads : ∀ us, LinkRoutes.Ideal.objects c files args = some us →
      us.map offers = [(a.summary {}).offers,(b.summary {}).offers])
    (binds : ∀ us binding, LinkRoutes.Ideal.objects c files args = some us →
      LinkRoutes.Ideal.binding c files args = some binding → Owns (us.map offers) (owner binding)) :
    (driven c).link files args = none := by
  rw [driven_link]
  apply LinkRoutes.link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  obtain ⟨_,parsed,bound,_⟩ := LinkRoutes.known ok
  have h := binds _ _ parsed bound
  rw [reads _ parsed] at h
  exact no_owner _ h

#print axioms driven_refused
#print axioms no_owner
#print axioms distinct
#print axioms static_exec
#print axioms clashes
#print axioms program_error
#print axioms no_program
#print axioms refused

end LinkReference.Equivalence.DriverDuplicateRegular
