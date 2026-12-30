import PeWeakAll
import PeLinkChosen
import SpelledOrder

/-! From the table of weak names that Bald makes to the weak definition that counts in the link. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PeLink (WeakRule)
open CoreLink (Choice contest winner)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The alias is this weak definition of the claim: with the same way to search, a fallback of that name if other files can see it, and null or not. -/
def Tells (objects : Objects (σ := σ)) (seen : Alias → Option String) (a : Alias) (e : Nat × CoreLink.Offer PeLink.Claim) : Prop :=
  e.2.claim = .fallback (claimed objects seen a).1 (claimed objects seen a).2.1 (claimed objects seen a).2.2

/-- **The contest of the claim and the Lean linker's rules for aliases are the same.** -/
theorem contest_chooses {objects : Objects (σ := σ)} {seen : Alias → Option String} {rule : WeakRule} {n : String} : ∀ {l : List Alias} {es : List (Nat × CoreLink.Offer PeLink.Claim)} {d : Alias}
    {a c : Choice PeLink.Claim}, List.Forall₂ (Tells objects seen) l es → a.claim = .fallback (claimed objects seen d).1 (claimed objects seen d).2.1 (claimed objects seen d).2.2 →
    es.foldlM (contest (PeLink.Claim.join rule) n) (some a) = .ok (some c) →
    ∃ r, chooses rule n (claimed objects seen) d l = .ok r ∧ c.claim = .fallback (claimed objects seen r).1 (claimed objects seen r).2.1 (claimed objects seen r).2.2
  | [], _, d, a, c, .nil, is, ran => by cases ran; exact ⟨d,rfl,is⟩
  | b::l, e::es, d, a, c, .cons tells rest, is, ran => by
    obtain ⟨x,one,ran⟩ := CoreLink.bind_ok.mp (by simpa only [List.foldlM_cons] using ran)
    unfold contest at one
    dsimp only at one
    split at one
    · cases one
    · rename_i replace cl joined
      cases one
      rw [is,tells] at joined
      obtain ⟨y,ruled_,joined⟩ := CoreLink.bind_ok.mp joined
      cases joined
      obtain ⟨r,run,claim⟩ := contest_chooses (d := if replace then b else d) rest (by cases replace <;> simp) ran
      refine ⟨r,?_,claim⟩
      unfold chooses
      exact CoreLink.bind_ok.mpr ⟨replace,ruled_,run⟩


/-- **The row of Bald's table has the fallback that counts in the link.** `l` are the aliases of the name that Bald hears, and `told` says that they are the weak
definitions that the claim has of it, in the same order. If the claim chooses one whose fallback other files can see by the name `m`, then Bald's row leads to `m`,
and that definition stands for it (`Weakly`). -/
theorem row_counts {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {prefer : Bool} {imports} {code : Code}
    {s s' : Selection} (gnu : s.gnu_ld = false) (ready : Ready s imports code) (empty : Kept objects prefer (fun _ => True) s fun _ => none)
    (thins : Thins par objects) (plain : ∀ a ∈ (groups.val.map (·.val)).flatten, Plain (σ := σ) a)
    (h : Selection.insert_groups order s par objects groups prefer imports = ok s') {r : PeLink.Resolved} (is : ruled s.last s.msvc prefer r.weaks)
    {seen : Alias → Option String} (spelt : ∀ a, ∀ m, seen a = some m → PeParts.spelled a.fallback.val = m) {n : Bytes} {l : List Alias}
    (all : named n (heard objects s.msvc code (groups.val.map (·.val)).flatten) = l) (native : r.weaks = .defined → ∀ a ∈ l, a.search ≠ anti ∧ ¬Strong objects a)
    (built : r.Built) (strict : r.lax = false) (silent : r.Silent (PeParts.spelled n.val)) (told : List.Forall₂ (Tells objects seen) l (r.weaksOf (PeParts.spelled n.val)))
    {d : Choice PeLink.Claim} (counts : (r.table.find? (PeParts.spelled n.val)).bind (·.chosen) = some d) {m : String} {null : Bool} {search : Nat}
    (public_ : d.claim = .fallback (some m) null search) :
    (∃ v, find s'.names n = some v ∧ PeParts.spelled v.val = m) ∧
      ∃ o y z w, PeLink.Meaning.Weakly r (PeParts.spelled n.val) m d.file d.symbol o y z w := by
  refine ⟨?_,PeLink.Meaning.weakly_chosen built silent counts public_⟩
  have won := (built.weighs silent).won
  rw [counts] at won
  have join : r.join = PeLink.Claim.join r.weaks := by simp [PeLink.Resolved.join,strict]
  rw [join] at won
  subst all
  cases told' : r.weaksOf (PeParts.spelled n.val) with
  | nil => rw [told'] at won; cases won
  | cons e es =>
    rw [told'] at won told
    generalize all : named n (heard objects s.msvc code (groups.val.map (·.val)).flatten) = l at told native
    cases told with
    | @cons c _ l _ tells rest =>
      have won : es.foldlM (contest (PeLink.Claim.join r.weaks) (PeParts.spelled n.val)) (some ⟨e.1,e.2.symbol,e.2.claim⟩) = .ok (some d) := by
        simpa [winner,contest,Bind.bind,Except.bind] using won
      obtain ⟨a,run,claim⟩ := contest_chooses (d := c) rest (show e.2.claim = _ from tells) won
      have seen_ : seen a = some m := by
        rw [public_] at claim
        simp only [PeLink.Claim.fallback.injEq] at claim
        exact claim.1.symm
      exact ⟨a.fallback,names_chosen gnu ready empty thins plain h is (fun a b e some_ => by
        obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp some_
        have := (spelt a m hm).trans (spelt b m (e ▸ hm)).symm
        exact (Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj this)) all native run,spelt a m seen_⟩

open PeLink.Meaning in
/-- **What the walk's table of weak names has to say** (`Lookup.weak_rows`). `T` has Bald's table, spelled out. `each` is about the names that Bald has a row
for and that no table defines: what `row_counts` asks of them. The file of the definition that counts is one that Bald has. -/
theorem weak_table {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {prefer : Bool} {imports} {code : Code}
    {s s' : Selection} (gnu : s.gnu_ld = false) (ready : Ready s imports code) (empty : Kept objects prefer (fun _ => True) s fun _ => none)
    (thins : Thins par objects) (plain : ∀ a ∈ (groups.val.map (·.val)).flatten, Plain (σ := σ) a)
    (h : Selection.insert_groups order s par objects groups prefer imports = ok s') {x : Selected} {link : Link} (is : ruled s.last s.msvc prefer link.resolved.weaks)
    {seen : Alias → Option String} (spelt : ∀ a, ∀ m, seen a = some m → PeParts.spelled a.fallback.val = m)
    (built : link.resolved.Built) (strict : link.resolved.lax = false) {T : Lookup}
    (reads : ∀ N m, T.weak N = some m → ∃ n v, PeParts.spelled n.val = N ∧ find s'.names n = some v ∧ PeParts.spelled v.val = m)
    (each : ∀ n v, T.definition (PeParts.spelled n.val) = none → find s'.names n = some v → (x.names (PeParts.spelled n.val)).isSome = true →
      let l := named n (heard objects s.msvc code (groups.val.map (·.val)).flatten)
      (link.resolved.weaks = .defined → ∀ a ∈ l, a.search ≠ anti ∧ ¬Strong objects a) ∧ link.resolved.Silent (PeParts.spelled n.val) ∧
        List.Forall₂ (Tells objects seen) l (link.resolved.weaksOf (PeParts.spelled n.val)) ∧
        ∃ d m null search, (link.resolved.table.find? (PeParts.spelled n.val)).bind (·.chosen) = some d ∧ d.claim = .fallback (some m) null search ∧
          (x.object d.file).isSome = true ∧ ∀ k, link.resolved.unmet d.file k = false) :
    ∀ N m, T.definition N = none → T.weak N = some m → (x.names N).isSome = true →
      ∃ f k o y z w, Weakly link.resolved N m f k o y z w ∧ (x.object f).isSome = true ∧ link.resolved.unmet f w.fallback = false := by
  intro N m none_ weak known
  obtain ⟨n,v,rfl,row,rfl⟩ := reads N m weak
  obtain ⟨native,silent,told,d,m,null,search,counts,public_,object,met⟩ := each n v none_ row known
  obtain ⟨⟨v',row',called⟩,o,y,z,w,weakly⟩ := row_counts gnu ready empty thins plain h is spelt rfl native built strict silent told counts public_
  cases row.symm.trans row'
  exact ⟨_,_,o,y,z,w,called ▸ weakly,object,met _⟩

#print axioms row_counts
#print axioms weak_table
end PeWeakRust
