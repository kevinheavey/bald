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

/-- A job read from the inputs has no TLS template yet. Its slots all
hold addresses. The runtime planner supplies a thread pointer later. -/
theorem input_plain {r : Request} {j : Job} (ok : input r = .ok j) : j.threadPointer = none := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,read,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at ok
  subst j
  obtain ⟨_,_,read⟩ := bind_read read
  unfold selectParts at read
  dsimp only at read
  split at read
  · obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    obtain ⟨_,_,read⟩ := bind_read read
    simp only [pure,Except.pure,Except.ok.injEq] at read
    rw [← read]
  · contradiction

theorem slot_plain {j : Job} (l : Layout) (k : Key) (plain : j.threadPointer = none) :
    slotValue j l k = symbolValue j l k := by
  unfold slotValue
  rw [plain]
  cases k.bind (LinkResolve.lookup j.source.input) <;> rfl

theorem observed_offset {j : Job} {l : Layout} {k : Key} {b : ByteArray} {e : Parsed}
    {bias addr : Nat} {ops : List Relr.Mixed.Action}
    (plain : j.threadPointer = none)
    (h : LoadedPointer b e bias ops addr (slotValue j l k) (moving j k)) :
    observedOffset j l k b e bias ops addr =
      (((k.bind (LinkResolve.lookup j.source.input)).map (·.value)).getD 0 : Nat) % modulus := by
  rw [slot_plain l k plain] at h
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
  exact ⟨first.2.1.trans second.2.1.symm,(observed_offset (input_plain source) first).trans
    (observed_offset (input_plain source) second).symm⟩

end LinkReference.Pic
