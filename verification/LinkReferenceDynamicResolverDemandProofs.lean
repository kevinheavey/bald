import LinkReferenceDynamicResolverDemand

namespace LinkReference.Dynamic.Resolver.Execution
open Relr.Elf Relr.Store Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.Machine (Domain Session)

variable {j : Extended.Object} {main : Option Nat} {root : Mixed.Image}
    {answer : Ifunc.Returns} {ctx : Extended.Context} {d : Domain}
    {fuel : Nat} {s t u : Session} {e : Demand} {es : List Demand}
    {g : Extended.Group j main root answer ctx} {h : List Runtime.Call}

/-- Every first demand executed the resolver in the previous session's
memory and published exactly its RAX, including all earlier effects. -/
theorem miss (step : Turn d fuel true s e t) (cold : e.hit = false) :
    ∃ events endState,
      Machine.Path d (Machine.beginAt e.pc s.mem) events endState ∧
      endState.regs.get 0 = some e.target ∧
      t = Machine.publish {s with mem := endState.mem} true e.site e.target ∧
      peek 8 t.mem e.site = e.target ∧
      ∀ n, Machine.bind d n true t e.site = some (e.target,t) := by
  obtain ⟨pc,events,w,found,run,ret,ok,pub⟩ := Machine.cache_miss
    (step.cached.trans cold) step.bound
  have eq := Option.some.inj (found.symm.trans step.found)
  subst pc
  have fit : e.target < Machine.modulus := by
    have := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
    unfold Machine.modulus
    omega
  have installed : peek 8 t.mem e.site = e.target := by
    rw [pub]; exact Machine.patch _ _ _ fit
  have hit : t.cached e.site := by simp [pub,Machine.publish]
  exact ⟨_,_,run,ret,pub,installed,fun _ => by rw [Machine.cache_hit step.found hit,installed]⟩

theorem hit (step : Turn d fuel true s e t) (warm : e.hit) :
    e.target = peek 8 s.mem e.site ∧ t = s :=
  Prod.mk.inj (Option.some.inj (step.bound.symm.trans
    (Machine.cache_hit step.found (step.cached.trans warm))))

def Consistent (g : Extended.Group j main root answer ctx) (h : List Runtime.Call) (s : Session) :=
  Agrees g h s.mem ∧ ∀ p, s.cached p = (first p h).isSome

private theorem update {a b : File} {p n k : Nat} (same : read a p n = read b p n)
    (small : k ≤ n) (w : Write) : read (applyWrite a w) p k = read (applyWrite b w) p k := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [read_length] at hi
  have ei := congrArg (fun xs => xs[i]?) same
  have atByte : a (p+i) = b (p+i) := by
    simpa only [List.getElem?_eq_getElem (show i < (read a p n).length by simp; omega),
      List.getElem?_eq_getElem (show i < (read b p n).length by simp; omega),
      Option.some.injEq,read_at] using ei
  simp only [read_at,applyWrite,atByte]

private theorem saved {a b : File} (c : Runtime.Cell)
    (same : read a c.site (reservation c) = read b c.site (reservation c)) :
    read a c.site c.size = read b c.site c.size := by
  have le : c.size ≤ reservation c := by
    cases c with | mk _ act => cases act <;> simp [reservation,Runtime.Cell.size,Nat.min_le_left]
  have empty (m : File) : applyWrite m ⟨0,[]⟩ = m := by funext p; simp [applyWrite]
  simpa only [empty] using update same le ⟨0,[]⟩

theorem advance (prior : Consistent g h s) (step : Turn (domain g) fuel true s e t) :
    Consistent g (h ++ [e.call]) t := by
  have firstSame (p : Nat) (ne : p ≠ e.site) : first p (h ++ [e.call]) = first p h := by
    simp [first,List.find?_append,Demand.call,Ne.symm ne]
  cases status : e.hit with
  | true =>
    obtain ⟨_,rfl⟩ := hit step status
    have unchanged (p : Nat) : first p (h ++ [e.call]) = first p h := by
      by_cases eq : p = e.site
      · subst p
        have live := (prior.2 e.site).symm.trans (step.cached.trans status)
        obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp live
        simp [first] at hk
        simp [first,List.find?_append,hk]
      exact firstSame _ eq
    refine ⟨fun c hc => ?_,fun p => by rw [unchanged,prior.2]⟩
    rw [prior.1 c hc]
    unfold memoryAfter
    rw [effect g.safe _ _ c hc,effect g.safe _ _ c hc]
    simp only [content,unchanged]
  | false =>
    have fresh : first e.call.site h = none := by
      have none := (prior.2 e.site).symm.trans (step.cached.trans status)
      simpa [Demand.call] using none
    obtain ⟨_,_,path,_,pub,_⟩ := miss step status
    obtain ⟨stub,mem⟩ := Machine.resolver_cell step.found
    subst t
    constructor
    · intro c hc
      unfold memoryAfter
      rw [Runtime.bind g.safe _ h e.call stub ⟨.invoke e.pc,0⟩ mem fresh]
      exact update ((saved c (Machine.reserved path c hc)).trans (prior.1 c hc)) (Nat.le_refl c.size) _
    · intro p
      by_cases eq : p = e.site
      · subst p
        change first e.site h = none at fresh
        unfold first at fresh
        simp [Machine.publish,first,List.find?_append,Demand.call,fresh]
      rw [firstSame p eq]
      simp [Machine.publish,eq,prior.2]

theorem history (prior : Consistent g h s) (steps : Steps (domain g) fuel true s es t) :
    Consistent g (h ++ es.map Demand.call) t := by
  induction steps generalizing h with
  | nil => simpa using prior
  | cons step _ ih => simpa using ih (advance prior step)

/-- A non-caching bind keeps all relocation cells intact. Ordinary
writes, including state used by the next invocation, do survive. -/
theorem uncached (prior : Consistent g [] s) (step : Turn (domain g) fuel false s e t) :
    Consistent g [] t ∧ e.hit = false ∧ ∃ events last,
      Machine.Path (domain g) (Machine.beginAt e.pc s.mem) events last ∧
      last.regs.get 0 = some e.target ∧ t = {s with mem := last.mem} := by
  have cold : s.cached e.site = false := prior.2 _
  obtain ⟨pc,events,last,found,path,ret,_,pub⟩ := Machine.cache_miss cold step.bound
  have eq := Option.some.inj (found.symm.trans step.found)
  subst pc
  subst t
  exact ⟨⟨fun c hc => (saved c (Machine.reserved path c hc)).trans (prior.1 c hc),prior.2⟩,
    step.cached.symm.trans cold,events,last,path,ret,rfl⟩

theorem noInstalls (prior : Consistent g [] s) (steps : Steps (domain g) fuel false s es t) :
    Consistent g [] t := by
  induction steps with
  | nil => exact prior
  | cons step _ ih => exact ih (uncached prior step).1

/-- Recover the exact machine run at any occurrence, including a
repeated demand at a previously executed site. -/
theorem uncachedAt {pre post : List Demand} (prior : Consistent g [] s)
    (steps : Steps (domain g) fuel false s es t) (split : es = pre ++ e::post) :
    e.hit = false ∧ ∃ before events last,
      Steps (domain g) fuel false s pre before ∧ Consistent g [] before ∧
      Machine.resolver (domain g) e.site = some e.pc ∧
      Machine.Path (domain g) (Machine.beginAt e.pc before.mem) events last ∧
      last.regs.get 0 = some e.target ∧
      Steps (domain g) fuel false {before with mem := last.mem} post t := by
  subst es
  induction pre generalizing s with
  | nil =>
    cases steps with
    | cons step tail =>
      obtain ⟨_,cold,events,last,path,ret,rfl⟩ := uncached prior step
      exact ⟨cold,s,events,last,.nil _,prior,step.found,path,ret,tail⟩
  | cons x xs ih =>
    cases steps with
    | cons step tail =>
      obtain ⟨cold,before,events,last,front,more⟩ := ih (uncached prior step).1 tail
      exact ⟨cold,before,events,last,.cons step front,more⟩

theorem loaded {g : Extended.Group j main root initial ctx} {sites : List Nat} {cache : Bool}
    (r : Report g fuel sites cache) : Consistent r.startup.final r.loaderCalls r.demands.last := by
  cases cache
  · exact noInstalls ⟨r.startup.installed,fun _ => rfl⟩ r.demands.steps
  · simpa [Report.loaderCalls] using history (h := []) ⟨r.startup.installed,fun _ => rfl⟩ r.demands.steps

/-- Machine writes and the implicit loader write on a cache miss
both preserve the bytes that glibc seals after startup. -/
theorem stablePages {cache : Bool} (steps : Steps (domain g) fuel cache s es t)
    {o : Mixed.Image} (image : o ∈ scope g)
    {seg : Relr.Mapping.Segment} (mem : seg ∈ o.dir.ss) (kind : seg.kind = 0x6474e552) :
    let (p,n) := Lazy.protectedPages o.src.bias seg
    read t.mem (o.src.bias+p) n = read s.mem (o.src.bias+p) n := by
  generalize h : Lazy.protectedPages o.src.bias seg = r
  obtain ⟨p,n⟩ := r
  by_cases empty : n = 0
  · simp [empty,Relr.Store.read]
  induction steps with
  | nil => rfl
  | @cons s x w xs u step _ ih =>
    apply Eq.trans ih
    cases cold : s.cached x.site with
    | true =>
      have eq := Option.some.inj (step.bound.symm.trans (Machine.cache_hit step.found cold))
      rw [(Prod.mk.inj eq).2]
    | false =>
      obtain ⟨_,_,last,_,path,_,_,pub⟩ := Machine.cache_miss cold step.bound
      have same := Machine.relro path image mem kind
      obtain ⟨stub,cell⟩ := Machine.resolver_cell step.found
      have gap := Runtime.unprotected (jumpOutside g.reserved image cell rfl) mem kind
      rw [h] at same gap
      rw [pub]
      cases cache
      · exact same
      apply Eq.trans _ same
      apply read_disjoint
      simpa only [Runtime.width] using gap.resolve_left empty

end LinkReference.Dynamic.Resolver.Execution
