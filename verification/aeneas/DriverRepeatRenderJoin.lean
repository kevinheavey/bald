import DriverRepeatRender
import DriverRepeatRefusalDisk
import DriverScopeJoin

/-! Close the repeated branch of DriverScopeJoin on the caller's own
Native record. The observation at bind is a local equation for both
branches of the MIR guard. It does not install a new bind or finish. -/
namespace LinkReference.Equivalence.DriverRepeatRender
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Gates Observed paths)
open DriverProductionRoot (Front calls)
open DriverFreshExits (argv)
open DriverRepeatRefusal (Merge Row Handoff visits)
open DriverScopeJoin (Caller Execution)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L S E A : Type}
  {m : Merge T E S ε} {r : Native T ε G P R D L} {u : Caller r}
  {f : Front T} {t : Calls T} {fs disk : Files} {g : G} {pop : P}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
  {format : Row → Bool → E}

private theorem ok {X : Type} {v : Except ε X} {x} (h : v.toOption = some x) : v = .ok x := by
  cases v with
  | error => cases h
  | ok => exact congrArg Except.ok (Option.some.inj h)

/-- No Entry is needed to supply the last two fields of the repeated
local site. The native reporter can capture disk-specific error context.
Only its input rows, before enrichment, are shared with the table. -/
theorem site (reads : DriverScopeDisk.Reads fs .repeated)
    (h : Handoff m r g pop f t p fs format) (d : Report S E A ε)
    (clean : Unit → Except ε R)
    (bind : r.bind pop = d.bind (m.shards (r.winners pop)) m.errors clean)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop)) :
    let q := DriverRepeatRefusal.prepared m r g pop f t p
    Gates r pop q ∧ Execution.Exit r f (m.table t) g pop q .repeated ∧
    ∃ sent, d.guardResult (m.shards p.winners) m.errors = some (false,sent) ∧
      d.enrich h.shard (format ⟨1,1,false⟩ false) ∈ sent ∧
      sent.Perm (d.initial ++ (d.rows (m.shards p.winners) m.errors).flatten ++ d.extra) ∧
      r.bind pop = .error (d.render sent false) ∧
      r.finish pop = .error (d.render sent false) := by
  intro q
  obtain ⟨steps,ordinary⟩ := visits m r g pop f t p reads h
  have hit := steps.second (h.flags 0 (by decide)) (h.flags 1 (by decide)) ordinary
  have found := h.found
  rw [h.winners] at found bind
  obtain ⟨stop,sent,guard,mem,perm,failed⟩ := d.collision m.errors
    (m.sort (r.settings g) (r.objects pop) p.dropped) m.initial m.shards
    (m.extra (r.settings g) (r.objects pop) p.dropped)
    (t.bind (r.settings g) (r.objects pop) p.dropped) clean found hit
  have err := bind.trans failed
  have impossible : ∀ a, r.bind pop = .ok a → False := by
    intro a eq
    rw [err] at eq
    cases eq
  refine ⟨?_,stop,sent,guard,mem,perm,err,?_⟩
  · refine ⟨ok (h.globals.trans p.globals),ok (h.comdat.trans p.comdat),h.winners,
      ok (h.classify.trans p.classify),fun a eq => (impossible a eq).elim,
      finish,?_,fun a eq => (impossible a eq).elim,fun a eq => (impossible a eq).elim⟩
    rw [err]
    exact stop
  · rw [finish,err]; rfl

/-- Build the repeated sample of joined and retain the exact error at
the outer run. A different disk can reuse the sample via Execution.carry
without reusing this payload or supplying any output evidence. -/
theorem sample (reads : DriverScopeDisk.Reads fs .repeated)
    (h : Handoff m r g pop f t p fs format) (d : Report S E A ε)
    (clean : Unit → Except ε R)
    (bind : r.bind pop = d.bind (m.shards (r.winners pop)) m.errors clean)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop))
    (entry : Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths)) :
    ∃ e : Execution u f (m.table t) fs, e.Local .repeated ∧
      ∃ sent, d.enrich h.shard (format ⟨1,1,false⟩ false) ∈ sent ∧
        r.bind e.pop = .error (d.render sent false) ∧
        u.run fs argv = .error (d.render sent false) := by
  obtain ⟨gs,exit,sent,_,mem,_,err,done⟩ := site reads h d clean bind finish
  exact ⟨⟨g,pop,entry,cmd,h.raw,h.batch,h.loaded,DriverRepeatRefusal.prepared m r g pop f t p,gs⟩,
    exit,sent,mem,err,entry.result.trans done⟩

/-- Use the sample on a second disk without another Handoff, Prepared
or Gates. Project the native calls up to bind only. In particular, the
native population, error and renderer need not be the sample's. -/
theorem propagate (base : Execution u f t fs) (bad : base.Local .repeated)
    (a : DriverScopeDisk.Reads fs .repeated) (b : DriverScopeDisk.Reads disk .repeated)
    (same : f.command disk argv = f.command fs argv)
    (entry : Entry {r with run := u.run, expanded := u.expanded disk} disk argv g pop)
    (cmd : f.command disk argv = some (r.settings g,paths))
    (files : r.objects pop = base.batch.map DriverProductionRoot.Raw.object)
    (globals : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop))
    (comdat : (r.comdat pop).toOption = t.comdat (r.settings g) (r.objects pop))
    (classify : ∀ drop, r.comdat pop = .ok drop →
      (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) drop)
    (winners : ∀ drop shards, r.comdat pop = .ok drop → r.globals pop = .ok shards →
      r.winners pop = t.winners (r.settings g) (r.objects pop) drop shards)
    (bind : ∀ drop, r.comdat pop = .ok drop →
      t.bind (r.settings g) (r.objects pop) drop (r.winners pop) =
        (r.bind pop).toOption.map r.binding)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop)) :
    (∃ err, r.bind pop = .error err ∧ r.finish pop = .error err ∧ u.run disk argv = .error err) ∧
    Observed (calls f t) disk argv {r with run := u.run, expanded := u.expanded disk} pop ∧
    ∃ s, LinkRoutes.Does (calls f t) DriverProductionObserve.serial disk argv
      (LinkRoutes.start (calls f t)) DriverProductionObserve.bindFailure s ∧
      s.binding = none ∧ s.checked = none ∧ s.out = none := by
  have settings : r.settings g = r.settings base.g :=
    (Prod.mk.inj (Option.some.inj (cmd.symm.trans (same.trans base.cmd)))).1
  have opened := base.reread a b
  rw [← settings] at opened
  obtain ⟨q,stop⟩ : ∃ q : DriverProductionObserve.Prepared (calls f t)
      (r.settings g) (r.objects pop),
      t.bind (r.settings g) (r.objects pop) q.dropped q.winners = none := by
    rw [settings,files.trans base.files.symm]
    exact ⟨base.prep,bad⟩
  have gs := ok (globals.trans q.globals)
  have drop := ok (comdat.trans q.comdat)
  have win : r.winners pop = q.winners := winners _ _ drop gs
  have eq := bind _ drop
  rw [win,stop] at eq
  obtain ⟨err,failed⟩ : ∃ err, r.bind pop = .error err := by
    cases h : r.bind pop with
    | error err => exact ⟨err,rfl⟩
    | ok x => rw [h] at eq; cases eq
  have done : r.finish pop = .error err := by rw [finish,failed]; rfl
  have impossible : ∀ x, r.bind pop = .ok x → False := by
    intro x hx
    rw [failed] at hx
    cases hx
  have gates : Gates r pop q :=
    ⟨gs,drop,win,ok ((classify _ drop).trans q.classify),fun x hx => (impossible x hx).elim,
      finish,stop.trans eq,fun x hx => (impossible x hx).elim,fun x hx => (impossible x hx).elim⟩
  let e : Execution u f t disk := ⟨g,pop,entry,cmd,base.batch,opened,files,q,gates⟩
  refine ⟨⟨err,failed,done,entry.result.trans done⟩,e.observed (fun x hx => (impossible x hx).elim),?_⟩
  let s := { LinkRoutes.start (calls f t) with
    command := some (r.settings g,base.batch), raw := some base.batch,
    objects := some (base.batch.map DriverProductionRoot.Raw.object) }
  have command : s.command = some (r.settings g,base.batch) := rfl
  have objects : s.objects = some (r.objects pop) := congrArg some files.symm
  exact ⟨q.ready s,DriverProductionObserve.append
    (DriverProductionObserve.append
      (DriverProductionRoot.prefixRun t DriverProductionObserve.serial cmd opened)
      (q.prepare command objects)) (q.collision command objects stop),rfl,rfl,rfl⟩

#print axioms propagate
#print axioms site
#print axioms sample
end LinkReference.Equivalence.DriverRepeatRender
