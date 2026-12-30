import MachoAliasNames
import MachoLinkBald

/-! From the names before aliases to what the later steps of a link take from selection (`Selected.Fits.names`). -/
open MachoLink MachoLink.Meaning MachoLink.Bald
open MachoAliasChains MachoAliasNames
namespace MachoNamesFit

variable {κ : Type} {f : String → κ}

/-- What the tables have to say before Bald goes through the aliases: the right thing about each name that has a meaning and is no alias. -/
def Right (f : String → κ) (x : Selected) (l : Link) (start : κ → Option Sense) : Prop := ∀ n, l.job.resolved.aliased n = none →
  l.job.resolved.home (.global n) ≠ .missing → x.dropped n ∨ ∃ h, start (f n) = some h ∧ h.Is x l (l.job.resolved.home (.global n))

/-- An alias by itself has no place. -/
theorem alias_missing {r : Resolved} {n t : String} (a : r.aliased n = some t) : r.home (.global n) = .missing := by
  unfold Resolved.aliased at a
  cases c : r.chosen n with
  | none => rw [c] at a; cases a
  | some c' =>
    simp only [c,Option.bind_eq_bind,Option.bind_some] at a
    unfold Resolved.home
    simp only [c]
    cases g : r.files[c'.file]? with
    | none => simp [g] at a
    | some file =>
      simp only [g,Option.bind_some] at a ⊢
      cases s : file.symbols[c'.symbol]? with
      | none => simp [s] at a
      | some s' =>
        simp only [s,Option.bind_some] at a ⊢
        cases loc : s'.location <;> simp [loc] at a
        simp [Resolved.symbolHome,loc]

/-- **What every name that a file uses means to Bald.** `now` are its tables after the aliases. A name can be left out of the tables that nothing kept refers to
(`dropped`); aliases of such a name are the business of `gone`. The file's own aliases (`N_INDR`) have to be the ones that count for their names (`own`). -/
theorem names_fit {x : Selected} {l : Link} (exact : l.job.resolved.table.Exact) (follows : ∀ g ∈ l.job.resolved.table.globals.toList, l.job.resolved.Follows g)
    {pairs : List (κ × κ)} (lists : Lists f l.job.resolved pairs) (inj : Function.Injective f) {start now : κ → Option Sense} {parked : κ → List Nat}
    (new : ∀ p ∈ pairs, start p.2 = none) (settled : Settled pairs start now parked) (right : Right f x l start)
    (names : ∀ n, x.names n = now (f n)) (gone : ∀ n, x.dropped (l.job.resolved.follow n) → x.dropped n)
    (own : ∀ (i j : Nat) (p : ObjectFile) (s : Symbol) t, l.files[i]? = some p → p.symbols[j]? = some s → s.external = true → s.location = .alias t → l.job.resolved.aliased s.name = some t)
    {i j : Nat} {p : ObjectFile} {s : Symbol} (file : l.files[i]? = some p) (at_ : p.symbols[j]? = some s) (ext : s.external = true)
    (there : l.job.resolved.home (l.job.resolved.referent i j) ≠ .missing) :
    x.dropped s.name ∨ ∃ h, x.names s.name = some h ∧ h.Is x l (l.job.resolved.home (l.job.resolved.referent i j)) := by
  have named : l.job.resolved.referent i j = .global (l.job.resolved.follow s.name) := by
    have file' : l.job.resolved.files[i]? = some p := file
    unfold Resolved.referent
    simp only [file',Option.bind_some,at_]
    cases loc : s.location with
    | «alias» t => simp only; rw [Resolved.named,follow_alias exact follows (own i j p s t file at_ ext loc)]
    | _ => simp only [ext,ite_true]; rfl
  rw [named] at there ⊢
  have plain : l.job.resolved.aliased (l.job.resolved.follow s.name) = none := by
    cases a : l.job.resolved.aliased (l.job.resolved.follow s.name) with
    | none => rfl
    | some t => exact absurd (alias_missing a) there
  rcases right _ plain there with h | ⟨h,at_',is⟩
  · exact .inl (gone _ h)
  · exact .inr ⟨h,by rw [names,means_same exact follows lists inj new settled]; exact at_',is⟩

#print axioms names_fit
end MachoNamesFit
