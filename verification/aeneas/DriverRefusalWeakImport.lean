import Batteries.Tactic.OpenPrivate
import UndefinedNames

/-! An ordinary one-byte spelling cannot defer to a TLS resolver.
Follow the static GNU binding path through the translated import. -/
open Aeneas Aeneas.Std Result bald_resolve_bind_undefined
open NameBytes (bytes)
open bald_resolve_types (Global)
open private bound same bounds name_same from UndefinedNames
namespace LinkReference.Equivalence.DriverRefusalWeak
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {rules : bind.Rules} {n : Slice Std.U8}

theorem shortName (single : (bytes n).length = 1) :
    bind.is_tls_resolver rules n = ok false := by
  have len : n.val.length = 1 := by simpa [bytes] using single
  simp [bind.is_tls_resolver,core.array.equality.SliceArray.eq,len]

variable {σ S : Type} [Foreign σ] [Calls σ] {inst : bind.Surroundings (σ := σ) S}
  {g g' : Global (σ := σ)} {s s' : S} {at_ : Std.Usize}

private theorem imported (static_ : Static inst rules) {index out out'}
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (named : bald_resolve_types.Global.impl.name g = ok n)
    (single : (bytes n).length = 1)
    (ran : bind.import inst rules s at_ index g out = ok (g',out',s')) :
    g'.def = g.def ∧ g'.strong = g.strong := by
  have stay : bind.relaxes_away rules n = ok false := by
    simp [bind.relaxes_away,bind.waives_undefined,static_.shared,gnu,shortName single]
  obtain ⟨o,_,ran⟩ := bound ran
  simp only [static_.shared,static_.relocatable,weak,Bool.false_eq_true,ite_false,
    named,stay,bind_ok] at ran
  split at ran
  · obtain ⟨⟨o1,t⟩,provided,ran⟩ := bound ran
    cases static_.alone _ _ _ _ _ provided
    simp only [uncurry] at ran
    repeat' split at ran
    all_goals cases same ran; exact ⟨rfl,rfl⟩
  · cases same ran
    exact ⟨rfl,rfl⟩

theorem bind_keeps (static_ : Static inst rules) {index out out'}
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (named : bald_resolve_types.Global.impl.name g = ok n)
    (ordinary : ¬ Reserved (bytes n)) (single : (bytes n).length = 1)
    (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) :
    g'.def = g.def ∧ g'.strong = g.strong := by
  obtain ⟨t,start_,ran⟩ := bound ran
  simp only [gnu,Bool.false_eq_true,ite_false] at start_
  cases same start_
  simp only [uncurry] at ran
  change (bald_resolve_types.Global.impl.name g >>= _) = _ at ran
  obtain ⟨_,read,ran⟩ := bound ran
  cases same (named.symm.trans read)
  obtain ⟨⟨b,s1⟩,first_,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd (image static_.toUsual first_).1 ordinary
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨b,g1,s2⟩,second,ran⟩ := bound ran
  simp only [uncurry] at ran
  obtain ⟨kept,d1,r1⟩ := bounds second
  cases b
  case true =>
    obtain ⟨m,again,r⟩ := r1 rfl
    cases same (named.symm.trans again)
    exact absurd r ordinary
  simp only [Bool.false_eq_true,ite_false] at ran
  have text := (name_same kept).trans named
  obtain ⟨_,again,ran⟩ := bound ran
  cases same (text.symm.trans again)
  obtain ⟨⟨o,s3⟩,third,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases o
  case some => exact absurd (spelled third) ordinary
  obtain ⟨⟨b,s4⟩,fourth,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd fourth (mapped static_.toUsual)
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨⟨b,s5⟩,fifth,ran⟩ := bound ran
  simp only [uncurry] at ran
  cases b
  case true => exact absurd (sized fifth) ordinary
  simp only [Bool.false_eq_true,ite_false] at ran
  obtain ⟨d2,k2⟩ := imported static_ gnu weak text single ran
  have strong := kept.strong.resolve_right (by simp [Loose,gnu,weak])
  exact ⟨d2.trans d1,k2.trans strong⟩

#print axioms shortName
#print axioms bind_keeps
end LinkReference.Equivalence.DriverRefusalWeak
