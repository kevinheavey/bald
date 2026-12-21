import LinkPicAuditPieProofs

/-! Compare a linked PIE with another producer's audited PIE. Neither
the two placements nor the two actual load biases need coincide. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan LinkLayout Relr.Elf

/-- Observe a symbol by its offset in the winning input contribution.
A moving definition's base includes the runtime load bias. For an
absent weak symbol the base and the intended value are both zero. -/
def observedOffset (j : Job) (l : Layout) (k : Key) (b : ByteArray) (e : Parsed)
    (bias : Nat) (ops : List Relr.Mixed.Action) (addr : Nat) : Int :=
  let mem := ops.foldl (Relr.Mixed.eval 8 bias) fun p => (field b e p).getD 0
  let d := k.bind (LinkResolve.lookup j.source.input)
  let base := (d.map fun defn => (atId l defn.sectionId).address).getD 0
  ((mem addr : Int) - (if moving j k then bias else 0) - base) % modulus

theorem observed_offset {j : Job} {l : Layout} {k : Key} {b : ByteArray} {e : Parsed}
    {bias addr : Nat} {ops : List Relr.Mixed.Action}
    (h : LoadedPointer b e bias ops addr (symbolValue j l k) (moving j k)) :
    observedOffset j l k b e bias ops addr =
      (((k.bind (LinkResolve.lookup j.source.input)).map (·.value)).getD 0 : Nat) % modulus := by
  obtain ⟨_,_,same⟩ := h
  unfold observedOffset
  dsimp only
  rw [same]
  cases move : moving j k <;> cases winner : k.bind (LinkResolve.lookup j.source.input) <;>
    simp [symbolValue,winner,target,modulus] <;> omega

/-- Both files use the same object selection. Whenever both retain a
slot for a given key, the two loaders agree on its visit count and
the symbol offset read through it. Each loader can use its own action
order and choice of explicit or implicit addends. -/
theorem agrees {r : Request} {opts : Options} {b other : ByteArray} {j : Job}
    {x : Audit.Placement} {relax pack stripped : Bool}
    (kind : opts.pie) (made : link opts r = .ok b) (source : input r = .ok j)
    (audited : Audit.pie j other relax pack stripped = .ok x) :
    ∃ l actual, ∃ e g : Parsed, (actual = opts.relax ∨ actual = false) ∧
      Relr.Elf.parse b = .ok e ∧ Relr.Elf.parse other = .ok g ∧
      ∀ k ∈ gotKeys j actual, k ∈ gotKeys j relax →
      ∀ a c (left right : List Relr.Mixed.Action), left.Perm e.ops → right.Perm g.ops →
        let slot := (pointer j l (atId l (freshId j)) (gotKeys j actual) k).place
        let external := (x.slot k).address
        Relr.Mixed.visits left slot = Relr.Mixed.visits right external ∧
        observedOffset j l k b e a left slot =
          observedOffset j x.layout k other g c right external := by
  obtain ⟨job,l,actual,_,e,sel,policy,_,parsed,_,loaded⟩ := link_rebased kind made
  have eq := Except.ok.inj (sel.symm.trans source)
  subst job
  obtain ⟨_,_,g,_,read,_⟩ := Audit.pie_loaded audited
  refine ⟨l,actual,e,g,policy,parsed,read,?_⟩
  intro k inRef inOther a c left right hl hr
  have first := loaded a left hl k inRef
  have second := Audit.pie_slot audited inOther read c right hr
  exact ⟨first.2.1.trans second.2.1.symm,(observed_offset first).trans (observed_offset second).symm⟩

end LinkReference.Pic
