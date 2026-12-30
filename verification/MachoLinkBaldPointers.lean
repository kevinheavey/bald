import MachoLinkPointed
import MachoLinkExported

/-! What Bald asks of dyld for a pointer, by its table of names, is the order that the claim wants. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

/-- What a pointer asks for, by the meaning of its target. `none` is a section, and the result is `none` for a number. `shared` says which
definitions of this image others may replace, and `final` what an alias stands for in the end. -/
def orderBy (x : Selected) (shared : String → Bool) (final : String → String) (target : Option MachoLink.Read.Row) (addend : Int) : Option Order :=
  match target with
  | none => some .slide
  | some r => if r.external then match x.names r.name with
      | some (.number _) => none
      | some (.import_ _) => some (.bind (final r.name) addend)
      | _ => some (if shared r.name then .share r.name addend else .slide)
    else if r.kind = 2 then none else some .slide

/-- Row `r` is that of symbol `i` of file `f`. -/
structure Stands (x : Selected) (l : Link) (f i : Nat) (r : Read.Row) : Prop where
  symbol : ∃ p s, l.files[f]? = some p ∧ p.symbols[i]? = some s ∧ Read.readSymbol r p.sections = .ok s
  /-- What only its own file sees is defined there. -/
  local_ : r.external = false → r.kind = 2 ∨ r.kind = 0xe
  /-- The object takes part in the link. -/
  object : ∃ o, x.object f = some o
  /-- A name that others may see is one name in the whole link. -/
  global : r.external = true → l.job.resolved.referent f i = .global (l.job.resolved.follow r.name)
  /-- Something that is kept refers to it. -/
  kept : r.external = true → ¬ x.dropped r.name

/-- Whether other images may replace what a name stands for here. An alias has a mark of its own for that, and is as weak as its target. -/
def shares (l : Link) (name : String) : Bool := (l.job.resolved.chosen (l.job.resolved.follow name)).any (·.claim.weak) && l.job.visible name

/-- **The table of names gives the order that the claim wants**, unless the symbol is a number. -/
theorem orderBy_is {x : Selected} {l : Link} (fits : x.Fits l) {f i : Nat} {r : Read.Row} (h : Stands x l f i r)
    (home : (∃ p, l.job.resolved.home (l.job.resolved.referent f i) = .outside p) ∨ ∃ im base a, l.address im base (l.job.resolved.referent f i) = some a)
    (addend : Int) : orderBy x (shares l) l.job.resolved.follow (some r) addend = some (orderOf l (l.job.resolved.referent f i) addend (l.via f i)) := by
  obtain ⟨p,s,file,sym,read⟩ := h.symbol
  obtain ⟨o,obj⟩ := h.object
  obtain ⟨name,_,ext,_,_,abs,ins,_⟩ := Read.readSymbol_is read
  have constant : ∀ v, l.job.resolved.home (l.job.resolved.referent f i) ≠ .absolute v := by
    intro v e
    rcases home with ⟨p,h⟩ | ⟨im,base,a,h⟩
    · rw [e] at h; cases h
    · simp [Link.address,Link.resolve,e] at h
  have present : l.job.resolved.home (l.job.resolved.referent f i) ≠ .missing := by
    intro e
    rcases home with ⟨p,h⟩ | ⟨im,base,a,h⟩
    · rw [e] at h; cases h
    · simp [Link.address,Link.resolve,e] at h
  cases e : r.external with
  | false =>
    have file_ : l.job.resolved.files[f]? = some p := file
    have out : s.external = false := ext.trans e
    have own : l.job.resolved.referent f i = .own f i ∨ ∃ t, s.location = .alias t := by
      unfold Resolved.referent
      rw [file_,Option.bind_some,sym]
      simp only [out]
      cases s.location <;> simp
    rcases own with own | ⟨t,loc⟩
    · rw [own]
      rw [own] at constant
      have : r.kind ≠ 2 := by
        intro kind
        refine constant s.value ?_
        simp only [Resolved.home,file_,Option.bind_some,sym,Resolved.symbolHome,abs.mp kind]
      simp [orderBy,e,this,orderOf]
    · rcases h.local_ e with kind | kind
      · rw [abs.mp kind] at loc; cases loc
      · obtain ⟨n,at_⟩ := ins.mp kind
        rw [at_] at loc; cases loc
  | true =>
    have refers := h.global e
    obtain dropped | ⟨m,is,means⟩ := fits.names f o p i s obj file sym (ext.trans e) present
    · rw [name] at dropped; exact absurd dropped (h.kept e)
    rw [name] at is
    rw [refers] at means constant ⊢
    have inner (no : ∀ p, l.job.resolved.home (.global (l.job.resolved.follow r.name)) ≠ .outside p)
        (order : orderBy x (shares l) l.job.resolved.follow (some r) addend = some (if shares l r.name then .share r.name addend else .slide)) :
        orderBy x (shares l) l.job.resolved.follow (some r) addend = some (orderOf l (.global (l.job.resolved.follow r.name)) addend (l.via f i)) := by
      have file_ : l.job.resolved.files[f]? = some p := file
      have wants : orderOf l (.global (l.job.resolved.follow r.name)) addend (l.via f i) =
          if l.shared (.global (l.job.resolved.follow r.name)) (l.via f i) then .share ((l.via f i).getD (l.job.resolved.follow r.name)) addend else .slide := by
        unfold orderOf
        cases at_ : l.job.resolved.home (.global (l.job.resolved.follow r.name)) <;> first
          | exact absurd at_ (no _)
          | simp only [at_]
      rw [order,wants]
      cases alias : l.job.resolved.aliased r.name with
      | none =>
        have via : l.via f i = none := by
          simp [Link.via,Link.itself,Link.files,file_,sym,name,alias]
        rw [via,follow_self alias]
        simp [Link.shared,Job.shared,shares,follow_self alias]
      | some t =>
        have via : l.via f i = some r.name := by
          have missing := present
          rw [refers] at missing
          simp only [Link.via,Link.itself,Link.files,file_,Option.bind_eq_bind,Option.bind_some,sym,name,alias,ext.trans e,refers,Resolved.named]
          cases at_ : l.job.resolved.home (.global (l.job.resolved.follow r.name)) <;> first
            | exact absurd at_ (no _)
            | exact absurd at_ missing
            | simp
        rw [via]
        simp [Link.shared,shares]
    cases m with
    | place a b => obtain ⟨g,k,_,at_⟩ := means; exact inner (by rw [at_]; simp) (by simp [orderBy,e,is])
    | number v => exact absurd means (constant v)
    | common n => exact inner (by rw [show _ = _ from means]; simp) (by simp [orderBy,e,is])
    | header => exact inner (by rw [show _ = _ from means]; simp) (by simp [orderBy,e,is])
    | selector n => obtain ⟨g,k,a,_,at_,_⟩ := means; exact inner (by rw [at_]; simp) (by simp [orderBy,e,is])
    | import_ g =>
      obtain ⟨p,at_,_⟩ := means
      simp [orderBy,e,is,orderOf,at_]
#print axioms orderBy_is
end MachoLink.Bald
