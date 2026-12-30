import SystemLinkWinnerProofs

/-! What an object offers under one name, as a list in the order of its symbols. `summary_exact` says only which offers there are. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary)

/-- The symbol is global and belongs to this name: it defines the name, or asks for it. -/
def ObjectFile.speaks (file : ObjectFile) (n : String) (i : Nat) : Bool :=
  let s := file.symbols[i]!
  s.binding != 0 && if s.location == .undefined then referenceName s.name == n else (definedNames s.name).contains n

/-- The symbol is a definition that takes part. -/
def ObjectFile.lives (file : ObjectFile) (lost : HashSet Nat) (i : Nat) : Bool :=
  let s := file.symbols[i]!
  s.location != .undefined && !file.loses lost s

/-- No definition answers twice to one name. -/
theorem definedNames_once (name n : String) : (definedNames name).filter (· == n) = if (definedNames name).contains n then [n] else [] := by
  have two : (definedNames name).Nodup := by
    unfold definedNames
    split
    · rename_i base v _
      rw [List.nodup_cons]
      refine ⟨fun h => ?_,by simp⟩
      have := congrArg String.length (List.mem_singleton.mp h)
      simp only [String.length_append] at this
      have : ("@" : String).length = 1 := rfl
      omega
    · exact by simp
  generalize definedNames name = l at two
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨no,two⟩ := List.nodup_cons.mp two
    by_cases h : a = n
    · subst h
      have : l.contains a = false := by simpa using no
      rw [List.filter_cons_of_pos (by simp),ih two,this]; simp
    · rw [List.filter_cons_of_neg (by simpa using h),ih two]
      simp [show n ≠ a from Ne.symm h]

theorem ObjectFile.offers_named (file : ObjectFile) (lost : HashSet Nat) (n : String) :
    (file.summary lost).offers.toList.filter (·.name == n) =
      ((List.range' 1 (file.symbols.size-1)).filter fun i => file.speaks n i && file.lives lost i).map fun i => ⟨n,i,file.symbols[i]!.claim⟩ := by
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    r.1.toList.filter (·.name == n) = (is.filter fun i => file.speaks n i && file.lives lost i).map fun i => ⟨n,i,file.symbols[i]!.claim⟩)
  · rfl
  intro before i after r _ h
  have idle (no : (file.speaks n i && file.lives lost i) = false) : r.1.toList.filter (·.name == n) =
      ((before++[i]).filter fun i => file.speaks n i && file.lives lost i).map fun i => (⟨n,i,file.symbols[i]!.claim⟩ : Offer Claim) := by
    rw [List.filter_append,List.filter_cons_of_neg (by simpa using no)]; simpa using h
  by_cases h0 : file.symbols[i]!.binding = 0
  · exact ⟨r,by simp [h0],idle (by simp [speaks,h0])⟩
  by_cases h1 : file.symbols[i]!.location = .undefined
  · exact ⟨(r.1,r.2.push ⟨referenceName file.symbols[i]!.name,i,file.symbols[i]!.binding != 2,file.symbols[i]!.binding != 2⟩),
      by simp [h0,h1],idle (by simp [lives,h1])⟩
  by_cases h2 : file.loses lost file.symbols[i]! = false
  · refine ⟨(r.1 ++ ((definedNames file.symbols[i]!.name).map fun n => Offer.mk n i file.symbols[i]!.claim).toArray,r.2),
      by simp [h0,h1,h2,InputSymbol.claim],?_⟩
    have here : (file.speaks n i && file.lives lost i) = (definedNames file.symbols[i]!.name).contains n := by
      have a : (file.symbols[i]!.binding != 0) = true := bne_iff_ne.mpr h0
      have b : (file.symbols[i]!.location != .undefined) = true := bne_iff_ne.mpr h1
      have c : (file.symbols[i]!.location == .undefined) = false := beq_eq_false_iff_ne.mpr h1
      simp [speaks,lives,a,b,c,h2]
    rw [Array.toList_append,List.filter_append,h,List.filter_append,List.map_append,List.filter_map]
    congr 1
    have := definedNames_once file.symbols[i]!.name n
    change List.map _ ((definedNames file.symbols[i]!.name).filter (· == n)) = _
    rw [this,List.filter_cons,here]
    cases (definedNames file.symbols[i]!.name).contains n <;> rfl
  · exact ⟨r,by simp [h0,h1,h2],idle (by simp [lives,h2])⟩

#print axioms ObjectFile.offers_named

/-- The owner of a name, from the contest of its definitions. `owner_wins` says the same of some best definition, and here it is the one that `winner` gives. -/
theorem Choosing.History.owner_exact {base : Summary Claim} {needs : List Demand} {c : Choosing} {es : List Entered}
    (h : c.History base needs es) (sorted : Sorted base es) (n : String) :
    ∃ r, CoreLink.winner (Claim.join c.multiple) n (definitions base es n) = .ok r ∧ match r with
      | none => c.owner n = (.undefined,false)
      | some x => match x.claim with
        | .regular weak => ∃ p f, x.file = p+1 ∧ c.order[p+1]? = some (.object f) ∧ c.owner n = (.regular f x.symbol,weak)
        | .common size align _ => c.owner n = (.common size align,false)
        | .shared _ => ∃ k, c.owner n = (.shared k x.symbol,false)
        | .assigned => c.owner n = (.layout true,false) := by
  obtain ⟨ds,table,_⟩ := h.table
  refine ⟨_,table.chosen n,?_⟩
  have won := table.chosen n
  cases hx : (c.table.find? n).bind (·.chosen) with
  | none => simp [Choosing.owner,hx]
  | some x =>
    rw [hx] at won
    dsimp only
    obtain ⟨before,e,after,split,file,_,rank,_⟩ := (wins_exact won).first
    have mem : (e.1,e.2) ∈ CoreLink.offersOf (base :: es.map Entered.summary) n := by rw [split]; simp
    obtain ⟨s,hs,ho,_⟩ := CoreLink.mem_offersOf.mp mem
    cases p : e.1 with
    | zero =>
      rw [p] at hs file
      cases hs
      rw [sorted.script _ ho] at rank
      have start : c.order[0]! = .script := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h.start]
      cases hc : x.claim with
      | assigned => simp [Choosing.owner,hx,hc,file,start]
      | regular w => cases w <;> simp [hc,Claim.rank] at rank
      | common | shared => simp [hc,Claim.rank] at rank
    | succ p' =>
      rw [p] at hs file
      simp only [List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at hs
      obtain ⟨entry,at_,rfl⟩ := hs
      have place := h.order p' entry at_
      cases entry with
      | object a b lost =>
        obtain ⟨f,order,_⟩ := place
        have order' : c.order[p'+1]! = .object f := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,order]
        have bound : 0 < e.2.claim.rank ∧ e.2.claim.rank < 4 := by
          obtain ⟨i,_,_,_,_,_,_,claim⟩ := ((a.summary_exact lost).1 _).mp ho
          rw [claim]
          unfold InputSymbol.claim
          split
          · simp [Claim.rank]
          · cases (a.symbols[i]!).binding == 2 <;> simp [Claim.rank]
        rw [← rank] at bound
        cases hc : x.claim with
        | assigned | shared => simp [hc,Claim.rank] at bound
        | common => simp [Choosing.owner,hx,hc]
        | regular w =>
          refine ⟨p',f,file,order,?_⟩
          simp only [Choosing.owner,hx,file,order',hc]
          cases w <;> rfl
      | shared l s =>
        obtain ⟨k,order,_⟩ := place
        have order : c.order[p'+1]! = .shared k := by simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,order]
        obtain ⟨_,this⟩ := sorted.library l s (List.mem_of_getElem? at_) _ ho
        rw [this] at rank
        cases hc : x.claim with
        | shared m => exact ⟨k,by simp [Choosing.owner,hx,hc,file,order]⟩
        | regular w => cases w <;> simp [hc,Claim.rank] at rank
        | common | assigned => simp [hc,Claim.rank] at rank

/-- A link that the Lean linker accepts has at most one strong definition of a name, unless an option allows more or the command assigns the name. -/
theorem Choosing.History.one_strong {base : Summary Claim} {needs : List Demand} {c : Choosing} {es : List Entered}
    (h : c.History base needs es) (sorted : Sorted base es) (strict : c.multiple = false) {n : String} (free : ∀ o ∈ base.offers, o.name ≠ n) :
    ((definitions base es n).filter (·.2.claim == .regular false)).length ≤ 1 := by
  cases eq : (definitions base es n).filter (·.2.claim == .regular false) with
  | nil => simp
  | cons e l =>
    obtain ⟨mem,strong⟩ := List.mem_filter.mp (show e ∈ (definitions base es n).filter (·.2.claim == .regular false) by rw [eq]; simp)
    obtain ⟨x,wins,claim,_⟩ := h.strong_exact sorted mem (beq_iff_eq.mp strong) free
    exact Nat.le_of_eq (eq ▸ wins.single strict claim)

#print axioms Choosing.History.owner_exact
#print axioms Choosing.History.one_strong
end SystemLink
