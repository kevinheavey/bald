import ArrangeWitness

/-! No loaded `.text` is writable in a link that the claim covers. So `SpecialText.text_step`, which takes this permission away, changes nothing there. -/
open Aeneas Aeneas.Std Result
namespace TextReadOnly
open LinkReference StoreInput StoreLink StoreGnu
open OutputNames (bytes)
open BinDelivers (Loaded)

/-- **No input makes `.text` writable** in a link that the claim covers, since its section is code. -/
theorem never_written {gc : Bool} {files : List ByteArray} {i : LinkResolve.Input} (separate : LinkReference.Equivalence.Separate gc files i) {x : LinkReference.Equivalence.Contribution}
    (from_ : LinkReference.Equivalence.Contributes files i x) (text : x.output = LinkReserved.ascii ".text") : x.header.flags.testBit 0 = false := by
  have code : LinkReference.Named.usual x.name = 4 := by
    unfold LinkReference.Equivalence.Contribution.output LinkReference.Named.outputName at text
    unfold LinkReference.Named.usual
    cases e : LinkReference.Named.collector x.name with
    | none =>
      rw [e] at text
      have text : x.name = LinkReserved.ascii ".text" := text
      rw [text] at e
      exact absurd e (by decide +kernel)
    | some c =>
      rw [e] at text
      have m : c ∈ LinkReference.Named.collected := List.mem_of_find?_eq_some e
      have all_ : ∀ c ∈ LinkReference.Named.collected, LinkReserved.ascii c.name = LinkReserved.ascii ".text" → c.flags = 4 := by decide +kernel
      exact all_ c m text
  have h := separate.access x x from_ from_ rfl
  unfold LinkReference.Equivalence.Contribution.access at h
  rw [code] at h
  by_contra on
  have on : x.header.flags.testBit 0 = true := by simpa using on
  have none_ := h fun z => by
    have := congrArg (Nat.testBit · 0) z
    simp only [Nat.testBit_and,Nat.testBit_or,on] at this
    exact absurd this (by decide)
  have := congrArg (Nat.testBit · 2) none_
  simp only [Nat.testBit_and,Nat.testBit_or,show Nat.testBit 4 2 = true by decide,Bool.or_true] at this
  exact absurd this (by decide)

private theorem folded (l : List (BitVec 64)) (a : BitVec 64) (i : Nat) (off : a.getLsbD i = false) (all_ : ∀ x ∈ l, x.getLsbD i = false) : (l.foldl (· ||| ·) a).getLsbD i = false := by
  induction l generalizing a with
  | nil => exact off
  | cons x l ih => exact ih _ (by rw [BitVec.getLsbD_or,off,all_ x List.mem_cons_self]; rfl) fun y m => all_ y (List.mem_cons_of_mem _ m)

/-- **The binners give a loaded `.text` no write permission.** -/
theorem text_quiet {σ : Type} [bald_output_apply_types.Foreign σ] {d : BaldStage.Demand} {raw : List ByteArray} {sizes : List Nat} {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ}
    {t : BaldStage.Target} (R : ArrangeClaims.Ran d raw sizes s m b t) {files : List ByteArray} (contents : Equivalence.Contents d files) {gc : Bool} (separate : Equivalence.Separate gc files t.job.source.input)
    {k : Nat} {o} (at_ : R.last.secs.val[k]? = some o) (loaded : ∃ a ∈ R.all, a.2.1 = k ∧ Loaded a) (text : bytes o.name = LinkReserved.ascii ".text") : o.flags.val.testBit 0 = false := by
  have flags := (R.kept.laid.holds k o at_).flags
  have each : ∀ a ∈ R.all.filter (·.2.1 == k), a.1.flags.val.testBit 0 = false := fun a m => by
    obtain ⟨ma,is⟩ := List.mem_filter.mp m
    have is : a.2.1 = k := beq_iff_eq.mp is
    obtain ⟨c,mc,home,lc⟩ := loaded
    have la := R.kept.level c mc a ma (is.trans home.symm) lc
    have means := R.kept.means a ma la
    obtain ⟨x,from_,same⟩ := R.shown files contents a ma la
    have key := R.kept.laid.homes a ma
    have title : o.name = a.1.called := by
      rw [is] at key
      have here : (gnu.keys R.last)[k]? = some (gnu.keyOf o) := by
        show (R.last.secs.val.map _)[k]? = _
        rw [List.getElem?_map,at_]; rfl
      exact congrArg Prod.fst (Option.some.inj (here.symm.trans key))
    rw [means.flags,← same.flags]
    refine never_written separate from_ ?_
    show Named.outputName x.name = _
    rw [same.called,← means.title,← title]; exact text
  have low := congrArg (·.getLsbD 0) flags
  rw [folded _ 0#64 0 (by decide) (by
    intro x m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    rw [BitVec.getLsbD_and]
    have : a.1.flags.bv.getLsbD 0 = false := each a ma
    rw [this]; rfl)] at low
  have : (o.flags.bv &&& spread.bv).getLsbD 0 = o.flags.bv.getLsbD 0 := by
    rw [BitVec.getLsbD_and,show spread.bv.getLsbD 0 = true by decide,Bool.and_true]
  exact this.symm.trans low

/-- So it is in the link of `ArrangeWitness`. -/
theorem example_quiet : ∃ (t : BaldStage.Target) (R : ArrangeClaims.Ran LinkShared.demand [LinkShared.first,LinkShared.second] [] ArrangeWitness.sections ArrangeWitness.match_ ArrangeWitness.binding t) (o : bald_layout_bin_serial.bald_layout_merge_types.OutputSection),
    BaldStage.Selects LinkShared.demand t ∧ R.last.secs.val[0]? = some o ∧ bytes o.name = LinkReserved.ascii ".text" ∧ o.flags.val.testBit 0 = false := by
  obtain ⟨t,knows,-,-⟩ := ArrangeWitness.known
  have contents : Equivalence.Contents LinkShared.demand [LinkShared.first,LinkShared.second] := ⟨[],rfl,rfl⟩
  have text : bytes ArrangeWitness.text = LinkReserved.ascii ".text" := by decide +kernel
  refine ⟨t,ArrangeWitness.ran knows.selects,_,knows.selects,rfl,text,?_⟩
  exact text_quiet (ArrangeWitness.ran knows.selects) contents (by rw [(ArrangeWitness.program knows.selects).2.2]; exact ArrangeWitness.separate contents) (k := 0) rfl
    ⟨_,List.getElem_mem (l := ArrangeWitness.all) (n := 0) (by decide),rfl,ArrangeWitness.all_loaded _ (List.getElem_mem _)⟩ text

#print axioms never_written
#print axioms text_quiet
#print axioms example_quiet
end TextReadOnly
