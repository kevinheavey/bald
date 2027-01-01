import DriverProductionFeaturesBits
import ParseSymbols

/-! The successful GNU symbol walk visits every row, before any change
of section index. Errors propagate through the early return. -/
open Aeneas Aeneas.Std Result ParseRun bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures
open bald_input_parse.bald_elf_abi (Sym)
open bald_input_parse.bald_input_parse_tables

private theorem noted_features {rules : SymbolRules} {i x} {f g : SymbolFacts}
    (h : SymbolRules.note rules i x f = ok g) : g.features = f.features := by
  unfold SymbolRules.note at h
  peel h with f1 first
  have kept : f1.features = f.features := by
    rcases tested first with ⟨_,first⟩ | ⟨_,first⟩
    · peel first with b _big
      peel first with b1 _other
      cases same first
      rfl
    · cases same first; rfl
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · cases same h; exact kept
  peel h with t _t
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with o _o
    peel h with b _b
    cases same h
    exact kept
  · cases same h; exact kept

variable {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]

theorem check {rules : SymbolRules} {nm : Str} {i x} {f g : SymbolFacts} {u}
    (h : SymbolRules.check false rules nm i x f = ok (.Ok u,g)) :
    hasIfunc g.features = (hasIfunc f.features || resolver x) := by
  obtain ⟨_,_,_,features,_,ty⟩ | h := check_path h
  · simp [features,resolver,show x.st_info.val % 16 ≠ 10 by omega]
  unfold SymbolRules.check_special at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  peel h with sf observed
  iterate 4
    peel h with b _b
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with e _e; cases same h
  peel h with g1 note
  cases same h
  rw [noted_features note]
  exact observe observed


private def SeenAt (l : List Sym) (k : Nat) (f : SymbolFacts) :=
  hasIfunc f.features = (l.take k).any resolver

private theorem step {nm : Str} {names ext fg i m bits it f y} {l : Slice Sym} {k}
    (at_ : Before l k it) (seen : SeenAt l.val k f)
    (h : parse_symbol_tables_loop0.body (σ := σ) false nm names ext fg i m bits it f = ok y) :
    (∃ it' f', y = .cont (it',f') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ SeenAt l.val (k+1) f') ∨
    ∃ g o, y = .done (g,o) ∧ (∀ t, o ≠ some (.Ok t)) ∧ (o = none → hasIfunc g.features = l.val.any resolver) := by
  unfold parse_symbol_tables_loop0.body at h
  peel h with r next
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨i,x,rfl,_,here,at'⟩ := next_ok at_ next
  · cases same h
    unfold SeenAt at seen
    rw [List.take_of_length_le done] at seen
    exact .inr ⟨_,_,rfl,by simp,fun _ => seen⟩
  peel h with r call
  obtain ⟨r,f1⟩ := r
  peel h with c go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases same h
    refine .inl ⟨_,_,rfl,(List.getElem?_eq_some_iff.mp here).1,at',?_⟩
    unfold SeenAt at *
    simp [List.take_add_one,here,check call,seen]
  · peel h with r bad
    cases same h
    refine .inr ⟨_,_,rfl,?_,by simp⟩
    intro t eq
    cases eq
    exact residual bad

theorem walk {nm : Str} {names ext fg i m bits it f g} {l : Slice Sym}
    (at_ : Before l 0 it) (start : hasIfunc f.features = false) {o}
    (h : parse_symbol_tables_loop0 (σ := σ) false it nm names ext f fg i m bits = ok (g,o)) :
    (∀ t, o ≠ some (.Ok t)) ∧ (o = none → hasIfunc g.features = l.val.any resolver) := by
  unfold parse_symbol_tables_loop0 at h
  refine loop_ok
    (fun p => ∃ k, Before l k p.1 ∧ SeenAt l.val k p.2)
    (fun p => l.val.length - p.1.count.val)
    (fun z => (∀ t, z.2 ≠ some (.Ok t)) ∧ (z.2 = none → hasIfunc z.1.features = l.val.any resolver))
    ?_ ?_ _ _ ⟨0,at_,show SeenAt l.val 0 f from by simpa [SeenAt] using start⟩ h
  · rintro ⟨it,f⟩ y ⟨k,at_,seen⟩ run
    obtain ⟨it',f',e,lt,at',rest⟩ | ⟨_,_,e,_⟩ := step at_ seen run
    · cases e
      refine ⟨⟨k+1,at',rest⟩,?_⟩
      have a : it.count.val = k := at_.2
      have b : it'.count.val = k+1 := at'.2
      dsimp only
      omega
    · cases e
  · rintro ⟨it,f⟩ y ⟨k,at_,seen⟩ run
    obtain ⟨_,_,e,_⟩ | ⟨_,_,e,rest⟩ := step at_ seen run
    · cases e
    · cases e; exact rest

#print axioms walk
end LinkReference.Equivalence.DriverProductionFeatures
