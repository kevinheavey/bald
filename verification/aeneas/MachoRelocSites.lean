import MachoTargets

/-! What Bald finds for the symbol of a relocation. It remembers the last one, and gives the same answer again. -/
open Aeneas Aeneas.Std Result bald_macho_reloc
namespace MachoRelocSites
open MachoTargets (Info external number extern_is number_is)

variable {C : RelocContext} {o : bald_macho_ids.ObjectId} {r r' : Info} {last : Last}

theorem bound {A B : Type} {m : Result A} {f : A → Result B} {y : B} (h : Std.bind m f = ok y) : ∃ a, m = ok a ∧ f a = ok y := by
  cases m with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ok_inj {A : Type} {x y : A} (h : (ok x : Result A) = ok y) : x = y := by simpa using h

/-- The symbol that a record names, as Bald's number. -/
def symbol (r : Info) : Result (Option bald_macho_ids.SymbolId) := do
  let b ← bald_macho_types.RelocationInfo.is_extern r
  core.bool.Bool.then Site.new.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolId b r

theorem symbol_is (r : Info) : ∃ s, symbol r = ok s ∧ (external r → ∃ n : Std.U32, s = some n ∧ n.val = number r) ∧
    (¬external r → s = none) := by
  obtain ⟨b,run,hb⟩ := extern_is r
  obtain ⟨n,num,vn⟩ := number_is r
  cases b with
  | true =>
    refine ⟨some n,?_,fun _ => ⟨n,rfl,vn⟩,fun h => absurd (hb.mp rfl) h⟩
    simp only [symbol,run,bind_ok]
    simp [core.bool.Bool.then,Site.new.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolId.call_once,num,bald_macho_ids.SymbolId.from_raw,
      bald_macho_ids.SymbolId.from_u32]
  | false =>
    refine ⟨none,?_,fun h => absurd (hb.mpr h) (by decide),fun _ => rfl⟩
    simp only [symbol,run,bind_ok]
    simp [core.bool.Bool.then]

/-- What Bald looks up for a relocation. -/
def seek (C : RelocContext) (o : bald_macho_ids.ObjectId) (r : Info) (s : Option bald_macho_ids.SymbolId) : Result Found := do
  let i ← core.option.Option.and_then Site.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleSymbolIdOptionNameId s (C,o)
  match i with
  | none => do
    let a ← RelocContext.known_target C o r
    core.option.Option.map_or P.Insts.CoreOpsFunctionFnOnceTupleU64Found a Found.Nothing (Found.Address.constructor)
  | some n => ok (.Import n)

/-- Records with the same symbol mean the same. -/
theorem known_same (h : external r) (h' : external r') (n : number r = number r') : RelocContext.known_target C o r = RelocContext.known_target C o r' := by
  obtain ⟨b,run,hb⟩ := extern_is r
  obtain ⟨b',run',hb'⟩ := extern_is r'
  obtain ⟨m,num,vm⟩ := number_is r
  obtain ⟨m',num',vm'⟩ := number_is r'
  have : m = m' := UScalar.eq_of_val_eq (by rw [vm,vm',n])
  subst this
  rw [hb.mpr h] at run
  rw [hb'.mpr h'] at run'
  unfold RelocContext.known_target
  cases C.known <;> simp only [core.option.Try.branch,bind_ok,bald_macho_known_addresses.KnownAddresses.target,run,run',num,num']

/-- What is remembered is what would be found again. -/
def Right (C : RelocContext) (o : bald_macho_ids.ObjectId) (last : Last) : Prop :=
  ∀ s, last.symbol = some s → ∀ r, external r → symbol r = ok (some s) → seek C o r (some s) = ok last.found

theorem right_none : Right C o Last.NONE := by
  intro s h; simp [Last.NONE] at h

private theorem differs (x : Option bald_macho_ids.SymbolId) (n : bald_macho_ids.SymbolId) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption bald_macho_ids.SymbolId.Insts.CoreCmpPartialEqSymbolId) x (some n) =
      ok (decide (x ≠ some n)) := by
  cases x with
  | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
  | some m =>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,
      bald_macho_ids.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
    exact (UScalar.eq_equiv _ _)

/-- Whatever was before, Bald takes the answer of its tables. -/
theorem new_is (right : Right C o last) {s : Option bald_macho_ids.SymbolId} {found : Found} (named : symbol r = ok s) (finds : seek C o r s = ok found) :
    Site.new C o r last = ok ({ context := C, object := o, reloc := r, own := ⟨s,found⟩ },⟨s,found⟩) ∧ Right C o ⟨s,found⟩ := by
  have after : Right C o ⟨s,found⟩ := by
    rintro s' ⟨⟩ r' ext' named'
    have ext : external r := by
      by_contra h
      obtain ⟨_,run,_,no⟩ := symbol_is r
      rw [run] at named
      have := no h
      simp_all
    obtain ⟨a,run,yes,_⟩ := symbol_is r
    obtain ⟨a',run',yes',_⟩ := symbol_is r'
    obtain ⟨n,ea,vn⟩ := yes ext
    obtain ⟨n',ea',vn'⟩ := yes' ext'
    have : n = n' := by rw [run,ea] at named; rw [run',ea'] at named'; simp_all
    rw [← finds]
    unfold seek
    rw [known_same (C := C) (o := o) ext' ext (by rw [← vn',← vn,this])]
  refine ⟨?_,after⟩
  have start : ∀ {β : Type} (g : Option bald_macho_ids.SymbolId → Result β), (do
      let b ← bald_macho_types.RelocationInfo.is_extern r
      let s ← core.bool.Bool.then Site.new.closure.Insts.CoreOpsFunctionFnOnceTupleSymbolId b r
      g s) = g s := by
    intro β g
    obtain ⟨b,run,_⟩ := extern_is r
    unfold symbol at named
    rw [run,bind_ok] at named ⊢
    rw [named,bind_ok]
  -- What it does if it does not know the symbol.
  have fresh : (do
      let i ← core.option.Option.and_then Site.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleSymbolIdOptionNameId s (C,o)
      match i with
      | none => do
        let a ← RelocContext.known_target C o r
        let found ← core.option.Option.map_or P.Insts.CoreOpsFunctionFnOnceTupleU64Found a Found.Nothing (Found.Address.constructor)
        ok (({ context := C, object := o, reloc := r, own := { symbol := s, found } } : Site),({ symbol := s, found } : Last))
      | some n => ok ({ context := C, object := o, reloc := r, own := { symbol := s, found := .Import n } },{ symbol := s, found := .Import n })) =
      ok ({ context := C, object := o, reloc := r, own := ⟨s,found⟩ },⟨s,found⟩) := by
    unfold seek at finds
    obtain ⟨i,ran,finds⟩ := bound finds
    rw [ran,bind_ok]
    cases i with
    | some n => dsimp only at finds ⊢; cases ok_inj finds; rfl
    | none =>
      dsimp only at finds ⊢
      obtain ⟨a,known,finds⟩ := bound finds
      rw [known,bind_ok,finds,bind_ok]
  unfold Site.new
  refine (start _).trans ?_
  cases s with
  | none => simp only [core.option.Option.is_none,Option.isNone_none,ite_true]; exact fresh
  | some n =>
    by_cases same : last.symbol = some n
    · have : seek C o r (some n) = ok last.found := right n same r (by
        by_contra h
        obtain ⟨_,run,_,no⟩ := symbol_is r
        rw [run] at named
        have := no h
        simp_all) named
      have : last = ⟨some n,found⟩ := by
        have e := ok_inj (this.symm.trans finds)
        cases last; simp_all
      subst this
      have test := differs (some n) n
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,test,bind_ok,ne_eq,not_true_eq_false,decide_false]
    · have test := differs last.symbol n
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,test,bind_ok,ne_eq,same,not_false_eq_true,
        decide_true,ite_true]
      exact fresh

#print axioms new_is

end MachoRelocSites
