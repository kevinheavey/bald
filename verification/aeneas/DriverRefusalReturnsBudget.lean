import DriverRefusalReturnsRead

/-! The two files together have exactly one decoded record before filtering. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose DriverDiagLive DriverDiagnosticRoom
open bald_input_types (ObjectFile)
open DriverProductionRefusal DriverRefusalRows DriverRefusalWeak
variable {σ α : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  {j : Job σ} {a : Access σ} {p : BaldStage.Program α}

private theorem elsewhere (t : Tables j a) {k : Nat} {o : ObjectFile (σ := σ)}
    (here : j.args.files.val[k]? = some o) (i : Nat) (inside : i < o.sections.val.length)
    (other : k ≠ 0 ∨ i ≠ 1) : rows a.toIteratorLaws o i = [] := by
  have eq : (bald_undefined_collect.numbered i).val = i := by
    have := o.sections.property
    change (BitVec.ofNat _ i).toNat = i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  simpa only [eq] using (t.other k o here (bald_undefined_collect.numbered i)
    (by rw [eq];exact inside) (by rw [eq];exact other)).2

theorem budgetExact (t : Tables j a) (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2) :
    (j.args.files.val.map (fileCount (rows a.toIteratorLaws))).sum = 1 := by
  obtain ⟨x,y,pair⟩ := List.length_eq_two.mp two
  have src := h.ref.source.atFile
  rw [h.file,pair] at src
  have eq : x = h.ref.source.obj := Option.some.inj src
  subst x
  have second : fileCount (rows a.toIteratorLaws) y = 0 := by
    unfold fileCount records
    apply List.length_eq_zero_iff.mpr
    apply List.flatMap_eq_nil_iff.mpr
    intro i mem
    exact elsewhere (k := 1) t (by rw [pair];rfl) i
      (by have := List.mem_range'_1.mp mem;omega) (.inl (by decide))
  obtain ⟨_,_,pos,_,_,⟨_,_,_,_,_,_,code,raw⟩,_⟩ := same
  have bound := (List.getElem?_eq_some_iff.mp site.atSection).1
  rw [pos] at bound
  change 1 < _ at bound
  have first : fileCount (rows a.toIteratorLaws) h.ref.source.obj = 1 := by
    unfold fileCount records
    obtain ⟨n,len⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h.ref.source.obj.sections.val.length by omega)
    have tail : (List.range' 2 n).flatMap (rows a.toIteratorLaws h.ref.source.obj) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i mem
      have := List.mem_range'_1.mp mem
      exact elsewhere (k := 0) t (by rw [pair];rfl) i (by omega) (.inr (by omega))
    have zero := elsewhere (k := 0) (o := h.ref.source.obj) t (by rw [pair];rfl) 0
      (by omega) (.inr (by decide))
    rw [len,Nat.add_comm]
    simp [List.range',zero,tail,← raw,code]
  simp [pair,first,second]

theorem budget (t : Tables j a) (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2) :
    (j.args.files.val.map (fileCount (rows a.toIteratorLaws))).sum ≤ 1 :=
  (budgetExact t h same two).le

#print axioms budgetExact
#print axioms budget
end LinkReference.Equivalence.DriverRefusalReturns
