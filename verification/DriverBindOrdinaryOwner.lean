import SystemLinkTwiceProofs

/-! Connect a surviving strong offer at a selected object index to the
reference contest, whose indices also count the script and shared files. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open SystemLink Std
open CoreLink (Offer Choice)

variable {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered}
  {f j : Nat} {a : ObjectFile} {s : HashSet Nat} {n : String}

private theorem x86Same {raw tidy : ObjectFile} (h : q.Chooses inputs c es)
    (machine : q.machine = .x86) (mem : Entered.object raw tidy s ∈ es) : raw = tidy := by
  have arch : raw.machine = .x86 :=
    (h.history.machine _ mem).trans (h.settings.2.trans machine)
  obtain ⟨before,after,split⟩ := List.append_of_mem mem
  have run := (h.history.groups _ _ _ _ _ split).1
  simp only [Tidy.run,arch] at run
  exact Except.ok.inj run

private theorem entered (h : q.Chooses inputs c es) (machine : q.machine = .x86)
    (file : c.files[f]? = some a) (lost : c.dropped[f]? = some s) :
    ∃ p : Nat, es[p]? = some (Entered.object a a s) := by
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map] at lost
  obtain ⟨⟨x,b,t⟩,atFile,eq⟩ := Option.map_eq_some_iff.mp file
  rw [atFile] at lost
  cases eq
  cases lost
  obtain ⟨e,mem,same⟩ := List.mem_filterMap.mp (List.mem_of_getElem? atFile)
  cases e with
  | shared => cases same
  | object raw tidy drop =>
    have eqRaw := x86Same h machine mem
    subst raw
    cases same
    exact List.mem_iff_getElem?.mp mem

private theorem winningEntry {base : CoreLink.Summary Claim} {multiple : Bool} {w : Choice Claim}
    (wins : Wins multiple (definitions base es n) w) (claim : w.claim = .regular false) :
    (w.file,⟨n,w.symbol,.regular false⟩) ∈ definitions base es n := by
  obtain ⟨before,e,after,split,file,sym,rank,_⟩ := wins.first
  have strong : e.2.claim = .regular false := by
    rw [claim] at rank
    cases he : e.2.claim with
    | regular weak =>
      cases weak
      · rfl
      · simp [he,Claim.rank] at rank
    | _ => simp [he,Claim.rank] at rank
  have mem : (e.1,e.2) ∈ definitions base es n := by rw [split]; simp
  obtain ⟨_,_,_,name⟩ := CoreLink.mem_offersOf.mp mem
  subst n
  rw [file,sym,← strong]
  exact mem

private theorem winningPosition {base : CoreLink.Summary Claim} {p : Nat} {w : Choice Claim}
    (wins : Wins false (definitions base es n) w) (claim : w.claim = .regular false)
    (mem : (p,⟨n,j,.regular false⟩) ∈ definitions base es n) : w = ⟨p,j,.regular false⟩ := by
  obtain ⟨only,honly⟩ := List.length_eq_one_iff.mp (wins.single rfl claim)
  have one : ∀ y ∈ definitions base es n, y.2.claim = .regular false → y = only := by
    intro y hy hs
    apply List.mem_singleton.mp
    rw [← honly]
    exact List.mem_filter.mpr ⟨hy,by simp [hs]⟩
  have eq := (one _ (winningEntry wins claim) rfl).trans (one _ mem rfl).symm
  obtain ⟨file,same⟩ := Prod.mk.inj eq
  cases w
  rw [Choice.mk.injEq]
  exact ⟨file,(Offer.mk.inj same).2.1,claim⟩

/-- Conversely, even a permissive reference owner has a surviving offer
in the precise file and symbol position that it reports. -/
theorem ownerOffer (h : q.Chooses inputs c es) (machine : q.machine = .x86)
    (owner : c.owner n = (.regular f j,false)) :
    ∃ a s, c.files[f]? = some a ∧ c.dropped[f]? = some s ∧
      (⟨n,j,.regular false⟩ : Offer Claim) ∈ (a.summary s).offers := by
  rcases h.history.owner_wins h.sorted n with ⟨_,missing⟩ | ⟨w,wins,owns⟩
  · rw [owner] at missing
    cases missing
  unfold Choosing.Owns at owns
  cases hw : w.claim with
  | assigned | common | shared => simp [hw,owner] at owns
  | regular weak =>
    rw [hw] at owns
    obtain ⟨p,x,b,t,g,file,entry,hg,ht,own⟩ := owns
    rw [owner] at own
    obtain ⟨rfl,rfl⟩ := Owner.regular.inj (Prod.mk.inj own).1
    have strength := (Prod.mk.inj own).2.symm
    subst weak
    have mem := winningEntry wins hw
    obtain ⟨summary,slot,offered,_⟩ := CoreLink.mem_offersOf.mp mem
    simp only [file,List.getElem?_cons_succ,List.getElem?_map,entry,Option.map_some] at slot
    cases slot
    have eq := x86Same h machine (List.mem_of_getElem? entry)
    subst x
    exact ⟨b,t,hg,ht,offered⟩

/-- The strict reference owner uses exactly this object and symbol index.
The winning entry counts the script first, even without assignments. -/
theorem referenceOwner (h : q.Chooses inputs c es) (strict : q.multiple = false)
    (plain : q.assigned = []) (machine : q.machine = .x86)
    (file : c.files[f]? = some a) (lost : c.dropped[f]? = some s)
    (offered : (⟨n,j,.regular false⟩ : Offer Claim) ∈ (a.summary s).offers) :
    c.owner n = (.regular f j,false) ∧
    ∃ p, Wins c.multiple (definitions q.base es n) ⟨p+1,j,.regular false⟩ := by
  obtain ⟨p,atEntry⟩ := entered h machine file lost
  have mem : (p+1,⟨n,j,.regular false⟩) ∈ definitions q.base es n :=
    CoreLink.mem_offersOf.mpr ⟨_,by
      simp only [List.getElem?_cons_succ,List.getElem?_map,atEntry]
      rfl,offered,rfl⟩
  obtain ⟨w,wins,claim,owns⟩ :=
    h.history.strong_exact h.sorted mem rfl (by simp [Request.base,plain])
  have strictWins := wins
  rw [h.settings.1,strict] at strictWins
  have eq := winningPosition strictWins claim mem
  subst w
  refine ⟨?_,p,wins⟩
  obtain ⟨r,x,b,t,g,idx,hr,hg,ht,owner⟩ := owns
  change p+1 = r+1 at idx
  cases Nat.add_right_cancel idx
  rw [atEntry] at hr
  cases hr
  have single := h.single strict plain machine
  rcases Nat.lt_trichotomy f g with lt | rfl | gt
  · exact (single ⟨n,f,g,j,j,a,a,s,s,.inl lt,file,lost,hg,ht,offered,offered⟩).elim
  · exact owner
  · exact (single ⟨n,g,f,j,j,a,a,s,s,.inl gt,hg,ht,file,lost,offered,offered⟩).elim

#print axioms ownerOffer
#print axioms referenceOwner
end LinkReference.Equivalence.DriverBindOrdinary
