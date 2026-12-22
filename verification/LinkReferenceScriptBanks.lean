import LinkReferenceScriptProofs
import DynScriptLoadProofs

/-! Relate the executable walk to the original MEMORY declaration.
Advancing a cursor cannot change a bank's name, origin or extent. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic

abbrev Banks := List Relr.Dynamic.Region.Memory

def Within (banks : Banks) (g : Group) : Prop :=
  ∃ m ∈ banks, ∃ a, g.requested = some a ∧
    m.bank.origin ≤ a ∧ finish a g.parts g.padding ≤ m.bank.stop ∧
    ∀ x ∈ place a g.parts g.padding, m.bank.origin ≤ x.addr ∧ x.stop ≤ m.bank.stop

/-- A separate load region bounds the bytes to copy, including
interior holes and trailing padding. NOBITS has no copy source. -/
def WithinLoad (banks : Banks) (g : Group) (name : String) : Prop :=
  ∃ m ∈ banks, m.name = name ∧ ∃ a p, g.requested = some a ∧ g.load = some p ∧
    m.bank.origin ≤ p ∧ p + (finish a g.parts g.padding-a) ≤ m.bank.stop

def Covered (banks : Banks) (cs : List Script.Command) (g : Group) : Prop :=
  Within banks g ∧ ∃ c ∈ cs, g.name = c.name.toList.map Char.toNat ∧
    ∀ n ∈ c.loadBank, g.zero = false → WithinLoad banks g n

private theorem prepend {ms cs g} (c : Script.Command) (h : Covered ms cs g) :
    Covered ms (c::cs) g := by
  obtain ⟨inside,d,mem,rest⟩ := h
  exact ⟨inside,d,List.mem_cons_of_mem _ mem,rest⟩

private theorem earlier {ms : Banks} {n : String} {v : Nat} {cs g}
    (ok : Covered (Relr.Dynamic.Region.assign ms n v) cs g) : Covered ms cs g := by
  obtain ⟨⟨m,mem,a,req,lo,hi,pieces⟩,c,row,name,load⟩ := ok
  refine ⟨?_,c,row,name,?_⟩
  · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mem
    refine ⟨b,mb,a,req,?_⟩
    split at lo <;> simp_all
  intro key named init
  obtain ⟨bank,mem,id,a,p,req,lma,lo,hi⟩ := load key named init
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mem
  refine ⟨b,mb,?_,a,p,req,lma,?_⟩ <;> split at id <;> simp_all

private theorem normal {e : Script.Env} {c : Script.Command} {a stop : Nat} {bs : Banks}
    (active : e.banks ≠ []) (gnu : e.lld = false)
    (ok : Script.spend e c a stop = some bs) :
    ∃ m ∈ e.banks, Script.selection e c = some (some m) ∧ m.bank.origin ≤ a ∧ stop ≤ m.bank.stop ∧
      bs = Relr.Dynamic.Region.assign e.banks m.name stop := by
  have trial := ok
  unfold Script.spend at trial
  obtain ⟨opt,hit,_⟩ := Script.bind_ok.mp trial
  have yes : Option.map some (Relr.Dynamic.Region.choose e.banks c.bank c.attr e.lld) = some opt := by
    simpa [Script.selection,active] using hit
  obtain ⟨m,selected,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨_,_,hi,lo,_,spent⟩ := Script.spent hit ok
  exact ⟨m,(Relr.Dynamic.Region.chosen selected).1,hit,lo gnu,hi,spent⟩

private theorem taken {ctx : Globals} {e : Script.Env} {c : Script.Command} {a stop : Nat} {bs : Banks}
    (active : e.banks ≠ []) (gnu : e.lld = false)
    (ok : ctx.spend e c a stop = some bs) :
    ∃ m ∈ e.banks, Script.selection e c = some (some m) ∧ m.bank.origin ≤ a ∧ stop ≤ m.bank.stop ∧
      ∃ next, bs = Relr.Dynamic.Region.assign e.banks m.name next := by
  unfold Globals.spend at ok
  split at ok
  · obtain ⟨m,mem,hit,lo,hi,same⟩ := normal active gnu (by simpa using ok)
    exact ⟨m,mem,hit,lo,hi,_,same⟩
  obtain ⟨opt,hit,rest⟩ := Script.bind_ok.mp ok
  have yes : Option.map some (Relr.Dynamic.Region.choose e.banks c.bank c.attr e.lld) = some opt := by
    simpa [Script.selection,active] using hit
  obtain ⟨m,selected,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨_,test,rest⟩ := Script.bind_ok.mp rest
  cases rest
  have h := Script.guard_ok test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨m,(Relr.Dynamic.Region.chosen selected).1,hit,h.1.1.1.2,h.1.2,_,rfl⟩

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
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  cases ok
  exact ⟨rfl,rfl⟩

private theorem prior {target n skip ms next cs g}
    (charged : Script.Load.charge target n skip ms = some next) (active : ms ≠ [])
    (contained : next ≠ [] → Covered next cs g) : Covered ms cs g := by
  unfold Script.Load.charge at charged
  split at charged
  · obtain ⟨_,_,charged⟩ := Script.bind_ok.mp charged
    cases charged
    exact earlier (contained (by simpa [Relr.Dynamic.Region.assign] using active))
  cases charged
  exact contained active

theorem contained {ctx : Globals} {e : Script.Env} {ps cs gs syms}
    (run : Execution ctx e ps cs gs syms) (strict : ctx.surveying = false)
    (active : e.banks ≠ []) (gnu : e.lld = false) : ∀ g ∈ gs, Covered e.banks cs g := by
  induction run with
  | done => simp
  | assign _ value _ ih =>
    simp only [Globals.top,strict,Bool.false_eq_true,ite_false] at value
    obtain ⟨mode,banks⟩ := top_state value
    intro g mg
    apply prepend
    simpa only [banks] using ih (banks.symm ▸ active) (mode.trans gnu) g mg
  | skip _ _ _ step _ ih =>
    obtain ⟨mode,banks⟩ := empty_state step
    intro g mg
    apply prepend
    simpa only [banks] using ih (banks.symm ▸ active) (mode.trans gnu) g mg
  | output _ _ _ name _ _ _ _ req src physical _ _ used charged _ _ ih =>
    obtain ⟨m,mem,region,lo,hi,_,spent⟩ := taken active gnu used
    subst_vars
    intro g mg
    rcases List.mem_cons.mp mg with rfl | tail
    · refine ⟨⟨m,mem,_,req,lo,hi,?_⟩,_,List.mem_cons_self,name,?_⟩
      · intro x piece
        have facts := aligned piece
        exact ⟨Nat.le_trans lo facts.1,Nat.le_trans facts.2.1 hi⟩
      intro n named init
      rcases Script.Load.named src named region with ⟨id,same⟩ | ⟨b,chosen,id⟩
      · refine ⟨m,mem,id,_,_,req,physical.trans same,lo,?_⟩
        rw [Nat.add_sub_of_le (advances ..)]
        exact hi
      · obtain ⟨mb,value,_⟩ := Script.Load.source src chosen
        simp only [init,Bool.false_and] at charged
        obtain ⟨lower,_,upper,_⟩ := Script.Load.charged chosen charged
        exact ⟨b,mb,id,_,_,req,physical.trans value,lower,upper⟩
    · apply prepend
      exact earlier (prior charged (by simpa [Relr.Dynamic.Region.assign] using active)
        (fun h => ih h gnu g tail))

/-- All allocated outputs and the pieces inside them fit declared banks,
including after orphan insertion, alignment, padding and lazy replay. -/
theorem memory_outputs {r : Request} {j : Job} {src : String} {cs : List Script.Command}
    (ok : prepare r = .ok j) (source : j.options.script = some src)
    (parsed : Script.script src = some cs) (active : Script.configured cs ≠ []) :
    ∀ g ∈ (design j).groups, Covered (Script.configured cs) (placedCommands j cs) g := by
  obtain ⟨cmds,read,_,_,run⟩ := scripted ok source
  rw [parsed] at read
  cases read
  dsimp only at run
  unfold checkedEnv at run
  split at run <;> exact contained run rfl active rfl

end LinkReference.Packing.ScriptLayout
