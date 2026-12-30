import DriverDirectKnowsCommon

/-! Recover the actual surviving offer from a reference global. In
particular no offer, winner position or spelling match is an input. -/
namespace LinkReference.Equivalence.DriverDirectKnows
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverDirectChoose (options plain)
open CoreLink (bind_ok)

set_option maxHeartbeats 1500000

private theorem offered {u : ObjectFile} {lost : Std.HashSet Nat} {o : CoreLink.Offer Claim}
    (mem : o ∈ (u.summary lost).offers) : o ∈ (u.summary {}).offers := by
  obtain ⟨i,hi,binding,defined,kept,name,sym,claim⟩ := ((u.summary_exact lost).1 _).mp mem
  refine ((u.summary_exact {}).1 _).mpr ⟨i,hi,binding,defined,?_,name,sym,claim⟩
  unfold ObjectFile.loses at kept ⊢
  split at kept <;> simp_all

private theorem strongClaim {c : Claim} (rank : c.rank = 3) : c = .regular false := by
  cases c with
  | regular weak => cases weak <;> first | rfl | contradiction
  | _ => simp [Claim.rank] at rank

theorem fromHistory {q : SystemLink.Request} {c : Choosing} {es : List Entered}
    {xs : List Input} {name : String} {f j : Nat}
    (h : q.Chooses xs c es) (machine : c.machine = .x86)
    (own : c.owner name = (.regular f j,false)) :
    ∃ u, c.files[f]? = some u ∧ ⟨name,j,.regular false⟩ ∈ (u.summary {}).offers := by
  rcases h.history.owner_wins h.sorted name with ⟨_,none_⟩ | ⟨x,wins,owns⟩
  · rw [own] at none_
    cases none_
  obtain ⟨before,e,after,eq,file,symbol,rank,_⟩ := wins.first
  have mem : (e.1,e.2) ∈ CoreLink.offersOf (q.base :: es.map Entered.summary) name := by
    unfold definitions at eq
    rw [eq]; simp
  obtain ⟨s,atS,offer,spelling⟩ := CoreLink.mem_offersOf.mp mem
  unfold Choosing.Owns at owns
  split at owns
  · rw [own] at owns; cases owns.2
  · rw [own] at owns; cases owns
  · rename_i weak claim
    obtain ⟨i,a,b,lost,g,pos,entry,stored,_,result⟩ := owns
    rw [own] at result
    cases result
    have input := List.mem_of_getElem? entry
    obtain ⟨l,r,split⟩ := List.append_of_mem input
    have tidy := (h.history.groups _ _ _ _ _ split).1
    have arch : a.machine = .x86 :=
      (show a.machine = c.machine from h.history.machine _ input).trans machine
    unfold Tidy.run at tidy
    simp only [arch] at tidy
    cases Except.ok.inj tidy
    rw [← file,pos,List.getElem?_cons_succ,List.getElem?_map,entry] at atS
    cases atS
    rw [claim] at rank
    have same : e.2 = ⟨name,x.symbol,.regular false⟩ := by
      rw [← spelling,symbol,← strongClaim rank.symm]
    exact ⟨_,stored,offered (same ▸ offer)⟩
  · obtain ⟨_,_,_,_,_,_,_,eq⟩ := owns
    rw [own] at eq
    cases eq

/-- The reference picked an ordinary definition still offered by its
input file. The spelling may be an alias. No model winner is assumed. -/
def Evidence (p : Selection) (k : Key) : Prop :=
  ∃ f j u, p.link.source.globals[k]!.owner = .regular f j ∧
    p.link.source.files[f]? = some u ∧
    ⟨p.link.name k,j,.regular false⟩ ∈ (u.summary {}).offers

/-- A restriction on the reference alone. This excludes unresolved,
linker-defined and weak winners at the keys needed by the program. -/
def Regular (p : Selection) (k : Key) : Prop :=
  (∃ f j, p.link.source.globals[k]!.owner = .regular f j) ∧
    p.link.source.globals[k]!.weak = false

theorem evidence {fs : List ObjectFile} {ns : List Nat} {p : Selection}
    (ok : Chosen.choose options (fs.map Input.object) ns = .ok p)
    (ordinary : ∀ u ∈ fs, ∀ y ∈ u.symbols, y.location ≠ .common)
    {k : Key} (global : p.link.isGlobal k = true) (reg : Regular p k) :
    Evidence p k := by
  rw [DriverDirectChoose.choose plain] at ok
  unfold DriverDirectChoose.direct at ok
  obtain ⟨t,chosen,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  cases ok
  let r := Linkage.allocate {t with outside := []}
  have same : r = {t with outside := []} :=
    allocate_eq {t with outside := []} (noGlobals (r := t) plain chosen ordinary)
  obtain ⟨⟨f,j,own⟩,strong⟩ := reg
  have name : (DriverDirectChoose.bare options t).link.name k = r.globals[k]!.name := by
    rw [Linkage.name,ite_eq_left global]
    rfl
  change r.globals[k]!.owner = _ at own
  change r.globals[k]!.weak = _ at strong
  have lt : k < r.globals.size := of_decide_eq_true global
  rw [same] at lt own strong name
  have row : t.globals[k]? = some t.globals[k]! := by
    change k < t.globals.size at lt
    simp [lt,getElem!_pos]
  obtain ⟨_,c,es,h,arch,files,owner⟩ := regularOwner chosen row own strong
  obtain ⟨u,slot,offer⟩ := fromHistory h arch owner
  rw [files] at slot
  refine ⟨f,j,u,?_,?_,?_⟩
  · change r.globals[k]!.owner = _
    rw [same]
    exact own
  · change r.files[f]? = _
    rw [same]
    exact slot
  · change ⟨(DriverDirectChoose.bare options t).link.name k,j,.regular false⟩ ∈ (u.summary {}).offers
    rw [name]
    exact offer

#print axioms fromHistory
#print axioms evidence
end LinkReference.Equivalence.DriverDirectKnows
