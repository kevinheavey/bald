import SystemLinkSelectProofs
import SystemLinkOfferProofs

/-! Which shared libraries a link keeps. Each has a SONAME of its own and
either an unconditional place or a missing name that it supplies. They keep
the order of the command line. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary bind_ok)
open CoreLink.Search (Parts taken)

private def shared : Candidate → Bool
  | .shared .. => true
  | _ => false

/-- The library of a candidate. -/
def Candidate.library? : Candidate → Option SharedFile
  | .shared l _ _ => some l
  | _ => none

namespace Choosing
variable {base : Summary Claim} {needs : List Demand} {c d : Choosing} {es : List Entered} {supplied : Outlook}

/-- The SONAMEs of the libraries in the link. -/
def sonames (c : Choosing) : List String := c.libraries.toList.map (·.soname)

/-- With a new SONAME for each library that entered, no two are the same. -/
theorem libraries_unique {es : List Entered} (fresh : ∀ before l s after, es = before ++ Entered.shared l s::after →
    ∀ k ∈ before.filterMap Entered.library?, k.soname ≠ l.soname) :
    ((es.filterMap Entered.library?).map SharedFile.soname).Nodup := by
  suffices ∀ rs : List Entered, (∀ before l s after, rs.reverse = before ++ Entered.shared l s::after →
      ∀ k ∈ before.filterMap Entered.library?, k.soname ≠ l.soname) →
      ((rs.reverse.filterMap Entered.library?).map SharedFile.soname).Nodup by
    simpa using this es.reverse (by simpa using fresh)
  intro rs
  induction rs with
  | nil => intro _; simp
  | cons e rs ih =>
    intro fresh
    have old := ih fun before l s after eq => fresh before l s (after++[e]) (by simp [eq])
    rw [List.reverse_cons,List.filterMap_append,List.map_append]
    cases e with
    | object a b lost =>
      rw [show [Entered.object a b lost].filterMap Entered.library? = [] from rfl]
      simpa using old
    | shared l s =>
      have new := fresh rs.reverse l s [] (by simp)
      simp only [List.filterMap_cons,Entered.library?,List.filterMap_nil,List.map_cons,List.map_nil]
      rw [List.nodup_append]
      refine ⟨old,by simp,fun a ha b hb => ?_⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      cases List.mem_singleton.mp hb
      exact new k hk

/-- A library without --as-needed or that supplies a missing name, or one that initializes a tentative definition. -/
def Serves (multiple : Bool) (base : Summary Claim) (needs : List Demand) (es : List Entered) (x : Candidate) : Prop :=
  Initializes multiple base es x ∨ Reason base needs es x

/-- Reading one more library keeps it exactly if there is a reason for it. The
others stay as they are. -/
theorem admitted {lib : SharedFile} {always : Bool} (h : History base needs c es)
    (ok : search.run c [[[.shared lib always (lib.summary supplied)]]] = .ok d) :
    (d.libraries = c.libraries.push lib ↔ Serves c.multiple base needs es (.shared lib always (lib.summary supplied))) ∧
      (¬Serves c.multiple base needs es (.shared lib always (lib.summary supplied)) → d = c) := by
  rw [CoreLink.Search.run_single] at ok
  by_cases w : search.wants c (.shared lib always (lib.summary supplied)) = true
  · rw [ite_eq_left w] at ok
    have why := (h.search_iff (.shared lib always (lib.summary supplied))).mp w
    refine ⟨iff_of_true ?_ why,fun no => absurd why no⟩
    simp only [search,load,split_exact,bind_ok,CoreLink.require_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    rfl
  · rw [ite_eq_right w] at ok
    have why := mt (h.search_iff (.shared lib always (lib.summary supplied))).mpr w
    cases ok
    refine ⟨iff_of_false (fun e => ?_) why,fun _ => rfl⟩
    have := congrArg Array.size e
    simp at this

/-- Libraries never leave, and later ones come behind. -/
theorem loads_grow {ms : List Candidate} (h : search.Loads c ms d) :
    d.libraries.toList = c.libraries.toList ++ ms.filterMap Candidate.library? := by
  induction h with
  | none => simp
  | @more s t u m ms _ loaded _ ih =>
    rw [ih]
    cases m with
    | object =>
      simp only [search,load,split_exact,release_exact,bind_ok,CoreLink.require_ok,pure,Except.pure,Except.ok.injEq] at loaded
      obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := loaded
      rw [List.filterMap_cons_none rfl]
    | shared =>
      simp only [search,load,split_exact,bind_ok,CoreLink.require_ok,pure,Except.pure,Except.ok.injEq] at loaded
      obtain ⟨_,_,_,_,rfl⟩ := loaded
      simp [Candidate.library?]

/-- A library that comes last among those with its SONAME is in the link
exactly if there is a reason at its place, unless one of them is there already. -/
theorem first {before after : List (List (List Candidate))} {lib : SharedFile} {always : Bool} (start : History base needs c [])
    (honest : ∀ g ∈ before, ∀ m ∈ g.flatten, m.Honest supplied)
    (last : ∀ g ∈ after, ∀ l a s, .shared l a s ∈ g.flatten → l.soname ≠ lib.soname)
    (ok : search.run c (before ++ [[[.shared lib always (lib.summary supplied)]]] ++ after) = .ok d) :
    ∃ mid es, search.run c before = .ok mid ∧ History base needs mid es ∧ (lib.soname ∉ mid.sonames →
      (lib.soname ∈ d.sonames ↔ Serves mid.multiple base needs es (.shared lib always (lib.summary supplied)))) := by
  rw [CoreLink.Search.run_append,CoreLink.Search.run_append] at ok
  obtain ⟨next,ok,rest⟩ := bind_ok.mp ok
  obtain ⟨mid,first,one⟩ := bind_ok.mp ok
  obtain ⟨parts,visits,all⟩ := CoreLink.Search.run_visits first
  obtain ⟨es,h,_⟩ := loads_history start (fun m hm => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g,hg,mem⟩ := all.within v (List.mem_filter.mp hv).1
    exact honest g hg _ mem) visits.loads
  rw [List.nil_append] at h
  refine ⟨mid,es,first,h,fun fresh => ?_⟩
  obtain ⟨there,same⟩ := admitted h one
  obtain ⟨more,later,within⟩ := CoreLink.Search.run_visits rest
  have tail := loads_grow later.loads
  have none_ : lib.soname ∉ ((taken more.flatten).filterMap Candidate.library?).map SharedFile.soname := by
    intro mem
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
    obtain ⟨m,hm,e⟩ := List.mem_filterMap.mp hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g,hg,mem⟩ := within.within v (List.mem_filter.mp hv).1
    cases h : v.1 with
    | object => rw [h] at e; cases e
    | shared l' a s =>
      rw [h] at e mem; cases e
      exact last g hg l a s mem eq
  unfold sonames at fresh ⊢
  rw [tail,List.map_append,List.mem_append,or_iff_left none_]
  by_cases why : Serves mid.multiple base needs es (.shared lib always (lib.summary supplied))
  · rw [there.mpr why]; simp [why]
  · rw [same why]; exact iff_of_false fresh why

/-- If neither an object nor the command needs a name of an --as-needed
library, and it initializes no tentative definition, only an earlier library can keep it, by a strong reference to a name
that nothing else defines and no object wants from the same output, and only while no library names it itself. -/
theorem indirect {lib : SharedFile} (h : History base needs c es)
    (unused : ∀ o ∈ (lib.summary supplied).offers, Open base needs es o.name →
      ¬∃ d, (d ∈ needs ∨ ∃ e ∈ es, d ∈ e.summary.demands) ∧ d.name = o.name ∧ d.strict = true) :
    c.wants (.shared lib false (lib.summary supplied)) = true ↔
      (∀ l ∈ es.filterMap Entered.library?, l.soname ≠ lib.soname ∧ lib.soname ∉ l.needed) ∧
      ∃ o ∈ (lib.summary supplied).offers, Open base needs es o.name ∧ ¬Sheltered es o.name := by
  rw [h.wants_iff]
  simp only [Reason,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨fresh,o,ho,open_,strict | named,apart⟩
    · exact absurd strict (unused o ho open_)
    · exact ⟨fun l hl => ⟨fresh l hl,named l hl⟩,o,ho,open_,apart⟩
  · rintro ⟨all,o,ho,open_,apart⟩
    exact ⟨fun l hl => (all l hl).1,o,ho,open_,.inr fun l hl => (all l hl).2,apart⟩

end Choosing

namespace Request.Chooses
variable {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered}

theorem reason_shared (h : q.Chooses inputs c es) {before after : List Entered} {l : SharedFile} {s : Summary Claim}
    (at_ : es = before ++ Entered.shared l s::after) :
    ∃ i ∈ inputs, ∃ asNeeded, i.Has q.supplied (.shared l (!asNeeded) s) ∧ s = l.summary q.supplied ∧
      Choosing.Serves q.multiple q.base q.needs before (.shared l (!asNeeded) s) := by
  obtain ⟨i,hi,x,has,enters,why⟩ := h.why before _ after at_
  cases x with
  | object => cases enters
  | shared k always t =>
    obtain ⟨rfl,rfl⟩ := enters
    exact ⟨i,hi,!always,by simpa using has,has.honest,by simpa [Choosing.Serves] using why⟩

/-- No two libraries of the link have the same SONAME. -/
theorem unique (h : q.Chooses inputs c es) : c.sonames.Nodup := by
  unfold Choosing.sonames
  refine (h.history.libraries.map _).nodup_iff.mpr (Choosing.libraries_unique fun before l s after eq k hk => ?_)
  obtain ⟨_,_,_,_,_,why⟩ := h.reason_shared eq
  exact why.elim (·.1 k hk) (·.1 k hk)

end Request.Chooses

/-- The library that an input names. -/
def Input.library? : Input → Option SharedFile
  | .shared l _ => some l
  | _ => none

private theorem library_only (xs : List Candidate) : (xs.filter shared).filterMap Candidate.library? = xs.filterMap Candidate.library? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | object => rw [List.filter_cons_of_neg (by simp [shared]),List.filterMap_cons_none rfl,ih]
    | shared => rw [List.filter_cons_of_pos rfl,List.filterMap_cons,List.filterMap_cons,ih]

private theorem pool_libraries (supplied : Outlook) (i : Input) (single : ∀ items, i ≠ .group items) :
    ((i.pools supplied).flatten.filter shared).length ≤ 1 ∧ (i.pools supplied).flatten.filterMap Candidate.library? = i.library?.toList := by
  cases i with
  | object => simp [Input.pools,shared,Candidate.library?,Input.library?]
  | shared => exact ⟨List.length_filter_le _ _,by simp [Input.pools,Candidate.library?,Input.library?]⟩
  | behind | asks => simp [Input.pools,Input.library?]
  | archive ms w =>
    have none_ : ∀ fs : List ObjectFile, (fs.map fun f => Candidate.object f w (f.summary {})).filter shared = [] := by
      intro fs; induction fs <;> simp_all [shared]
    simp only [Input.pools,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact ⟨by simp [none_],by rw [← library_only,none_]; rfl⟩
  | group items => exact absurd rfl (single items)

/-- Libraries stay in the order of the command line, unless a group makes the
linker look at some of them again. -/
theorem Choosing.libraries_ordered {supplied : Outlook} {inputs : List Input} {c d : Choosing}
    (single : ∀ i ∈ inputs, ∀ items, i ≠ .group items) (ok : search.run c (inputs.map (Input.pools supplied)) = .ok d) :
    ∃ more, d.libraries.toList = c.libraries.toList ++ more ∧ more.Sublist (inputs.filterMap Input.library?) := by
  obtain ⟨parts,visits,all⟩ := CoreLink.Search.run_visits ok
  refine ⟨(taken parts.flatten).filterMap Candidate.library?,loads_grow visits.loads,?_⟩
  have order := (all.ordered shared (by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact (pool_libraries supplied i (single i hi)).1)).filterMap Candidate.library?
  rw [library_only,library_only] at order
  have names : ∀ is : List Input, (∀ i ∈ is, ∀ items, i ≠ .group items) →
      ((is.map (Input.pools supplied)).map List.flatten).flatten.filterMap Candidate.library? = is.filterMap Input.library? := by
    intro is
    induction is with
    | nil => intro _; rfl
    | cons i is ih =>
      intro single
      rw [List.map_cons,List.map_cons,List.flatten_cons,List.filterMap_append,ih fun j hj => single j (List.mem_cons_of_mem _ hj),
        (pool_libraries supplied i (single i List.mem_cons_self)).2,List.filterMap_cons]
      cases i.library? <;> rfl
  rwa [names inputs single] at order

end SystemLink
