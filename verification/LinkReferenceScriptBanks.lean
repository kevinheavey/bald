import LinkReferenceScriptProofs

/-! Relate the executable walk to the original MEMORY declaration.
Advancing a cursor cannot change a bank's name, origin or extent. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

abbrev Banks := List Relr.Dynamic.Region.Memory

def Within (banks : Banks) (g : Group) : Prop :=
  ∃ m ∈ banks, ∃ a, g.requested = some a ∧
    m.bank.origin ≤ a ∧ finish a g.parts g.padding ≤ m.bank.stop ∧
    ∀ x ∈ place a g.parts g.padding, m.bank.origin ≤ x.addr ∧ x.stop ≤ m.bank.stop

private theorem earlier {ms : Banks} {n : String} {v : Nat} {g : Group}
    (ok : Within (Relr.Dynamic.Region.assign ms n v) g) : Within ms g := by
  obtain ⟨m,mem,a,req,lo,hi,pieces⟩ := ok
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mem
  refine ⟨b,mb,a,req,?_⟩
  split at lo <;> simp_all

private theorem taken {e : Script.Env} {c : Script.Command} {a stop : Nat} {bs : Banks}
    (active : e.banks ≠ []) (gnu : e.lld = false)
    (ok : Script.spend e c a stop = some bs) :
    ∃ m ∈ e.banks, m.bank.origin ≤ a ∧ stop ≤ m.bank.stop ∧
      bs = Relr.Dynamic.Region.assign e.banks m.name stop := by
  have trial := ok
  unfold Script.spend at trial
  obtain ⟨opt,hit,_⟩ := Script.bind_ok.mp trial
  have yes : Option.map some (Relr.Dynamic.Region.choose e.banks c.bank c.attr e.lld) = some opt := by
    simpa [Script.selection,active] using hit
  obtain ⟨m,selected,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨_,_,hi,lo,_,spent⟩ := Script.spent hit ok
  exact ⟨m,(Relr.Dynamic.Region.chosen selected).1,lo gnu,hi,spent⟩

private theorem top_state {e f : Script.Env} {n t} (ok : Script.top e n t = some f) :
    f.lld = e.lld ∧ f.banks = e.banks := by
  unfold Script.top at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    cases ok
    exact ⟨rfl,rfl⟩
  unfold Script.assign at ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
    cases ok
    exact ⟨rfl,rfl⟩
  cases ok
  exact ⟨rfl,rfl⟩

private theorem empty_state {ctx : Globals} {e f : Script.Env} {c es}
    (ok : empty ctx e c es = some f) : f.lld = e.lld ∧ f.banks = e.banks := by
  unfold empty at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  cases ok
  exact ⟨rfl,rfl⟩

theorem contained {ctx : Globals} {e : Script.Env} {ps cs gs syms}
    (run : Execution ctx e ps cs gs syms) (strict : ctx.surveying = false)
    (active : e.banks ≠ []) (gnu : e.lld = false) : ∀ g ∈ gs, Within e.banks g := by
  induction run with
  | done => simp
  | assign _ value _ ih =>
    simp only [Globals.top,strict,Bool.false_eq_true,ite_false] at value
    obtain ⟨mode,banks⟩ := top_state value
    simpa only [banks] using ih (banks.symm ▸ active) (mode.trans gnu)
  | skip _ _ _ step _ ih =>
    obtain ⟨mode,banks⟩ := empty_state step
    simpa only [banks] using ih (banks.symm ▸ active) (mode.trans gnu)
  | output _ _ _ _ _ _ req _ used _ ih =>
    obtain ⟨m,mem,lo,hi,spent⟩ := taken active gnu used
    subst_vars
    intro g mg
    rcases List.mem_cons.mp mg with rfl | tail
    · refine ⟨m,mem,_,req,lo,hi,?_⟩
      intro x piece
      have facts := aligned piece
      exact ⟨Nat.le_trans lo facts.1,Nat.le_trans facts.2.1 hi⟩
    · exact earlier (ih (by simpa [Relr.Dynamic.Region.assign] using active) gnu g tail)

/-- All allocated outputs and the pieces inside them fit declared banks,
including after orphan insertion, alignment, padding and lazy replay. -/
theorem memory_outputs {r : Request} {j : Job} {src : String} {cs : List Script.Command}
    (ok : prepare r = .ok j) (source : j.options.script = some src)
    (parsed : Script.script src = some cs) (active : Script.configured cs ≠ []) :
    ∀ g ∈ (design j).groups, Within (Script.configured cs) g := by
  obtain ⟨cmds,read,_,_,run⟩ := scripted ok source
  rw [parsed] at read
  cases read
  dsimp only at run
  unfold checkedEnv at run
  split at run <;> exact contained run rfl active rfl

end LinkReference.Packing.ScriptLayout
