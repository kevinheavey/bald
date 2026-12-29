import DriverRepeatInstallWalk
import DriverRepeatOffers
import DriverRepeatShardDisk
import DriverRepeatRenderJoin

/-! One repeated GNU sample. The parser projection, surviving ordinary
visits, worker return, strict drain and native bind/finish equations are
local contracts still owed by the implementation. None supplies Steps,
a diagnostic, membership of a shard in the merge, or an error return. -/
namespace LinkReference.Equivalence.DriverRepeatInstall
open DriverRepeatRefusal DriverRepeatShard DriverDrainExtract
open DriverProductionRoot DriverProductionObserve
open DriverScopeJoin (Caller Execution)
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)
open CoreLink (Files)
open SystemExample (b)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {N H B K X C A ε G P R D L : Type} {T : Types}
  {r : Native T ε G P R D L} {pop : P} {g : G} {f : Front T} {t : Calls T}
  {fs : Files} {raw : Inputs T.Object} {project : T.Object → List SystemLink.InputSymbol}

abbrev Syms := Nat → List SystemLink.InputSymbol

/-- Use the same symbol projection for scatter and SHN_ABS. -/
def metadata (syms : Syms) (flags : Nat → Nat → Nat) : Meta where
  flags z := flags z.file z.symbol
  absolute z :=
    let x := (syms z.file)[z.symbol]!
    if x.location = .absolute then some x.value else none

private theorem provider (disk : DriverScopeDisk.Reads fs .repeated)
    (opened : expand f fs (r.settings g) paths = some raw)
    (loaded : r.objects pop = raw.map Raw.object)
    (aligned : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u →
      SystemLink.ObjectFile.read u.path u.bytes = .ok obj → project u.object = obj.symbols.toList) :
    ∀ i, i < 2 → symbols r pop project i = b.symbols.toList := by
  intro i hi
  obtain ⟨bs,u,read,_,atU⟩ := (expand_iff.mp opened).2 i hi
  erw [symbols,loaded,List.getElem?_map,atU]
  match i with
  | 0 =>
    cases Option.some.inj (read.symm.trans disk.readA)
    exact aligned 0 _ DriverGnuDomain.Clash.a atU DriverGnuDomain.Clash.read_a
  | 1 =>
    cases Option.some.inj (read.symm.trans disk.readB)
    exact aligned 1 _ _ atU SystemExample.read_b
  | i+2 => omega

/-- Each slice has exactly one position. This uses the null symbol's
binding too, and does not assume anything about the hash of its name. -/
theorem singleton {v : View K} {syms : Syms} {hash : String → Nat} {key : String → K}
    (rows : ∀ i, i < 2 → syms i = b.symbols.toList) (files : v.files = 2)
    (laws : Laws v syms visible (fun x => hash x.name) (fun x => key x.name) (hash "f" % 16)) :
    ∀ i, i < 2 → (positions (v.span i)).length = 1 := by
  intro i hi
  have eq := congrArg List.length (laws.scatter i (files.symm ▸ hi))
  rw [List.length_map,rows i hi] at eq
  simpa [SystemExample.b,SystemExample.b0,visible,List.zipIdx_cons] using eq

/-- Parameters of the strict drain, including the actual suffix at
each error index. The selected worker starts with an empty reporter. -/
structure Drain where
  empty : Bool
  limit : Nat
  text : Suffix

def Drain.message (d : Drain) (s : Nat) (fmt : Row → Bool → ResolveError C)
    (z : Row) (unique : Bool) : ResolveError C :=
  let e := fmt z unique
  if d.empty then e else {e with message := e.message ++ d.text d.limit s 0}

/-- Worker observations are local to the computed hash. There is no
constraint on the other fifteen workers' errors or native states. -/
structure Routing (N H B K X C : Type) (syms : Syms) where
  join : Join N H B (ShardOut C)
  view : ∀ i, Site join i → View K
  hash : String → Nat
  key : String → K
  size : join.numbers.length = 16
  regions : join.regions.length = join.numbers.length
  sections : join.sections.length = join.numbers.length
  files : ∀ q : Site join (hash "f" % 16), (view _ q).files = 2
  laws : ∀ q : Site join (hash "f" % 16), Laws (view _ q) syms visible
    (fun x => hash x.name) (fun x => key x.name) (hash "f" % 16)
  flags : Nat → Nat → Nat
  clear : ∀ i, i < 2 → flags i 1 &&& 32 = 0
  fmt : Row → Bool → ResolveError C
  worker : Site join (hash "f" % 16) → Worker X (ResolveError C)
  empty : ∀ q, (worker q).errors (worker q).initial = []
  fresh : ∀ q id, (view _ q).lookup (key "f") = some id →
    (worker q).rank (worker q).initial id = .undef
  visit : ∀ q id, (view _ q).lookup (key "f") = some id →
    ∀ before p after, places (view _ q).span (view _ q).files = before ++ p :: after →
      (view _ q).nameAt p = id →
      (worker q).UpdateAt (metadata syms flags) false fmt (view _ q)
        (before.foldl (worker q).visit (worker q).initial) p
        ((syms p.1)[(view _ q).symbol p]!.binding == 2)
  publish : ∀ q : Site join (hash "f" % 16), (q.shard join).errors = (worker q).result (view _ q)
  drain : Drain

namespace Routing
variable {syms : Syms} (w : Routing N H B K X C syms)

abbrev index := w.hash "f" % 16
abbrev format := w.drain.message w.index w.fmt

theorem steps (rows : ∀ i, i < 2 → syms i = b.symbols.toList)
    (q : Site w.join w.index) (id : Nat) (lookup : (w.view _ q).lookup (w.key "f") = some id)
    (left : Member (w.view _ q) id 0 1) (right : Member (w.view _ q) id 1 1) :
    Steps (metadata syms w.flags) false w.format .undef none [⟨0,1,false⟩,⟨1,1,false⟩] []
      (enrich w.drain.empty w.drain.limit w.drain.text w.index (q.shard w.join)).errors := by
  have abs : (metadata syms w.flags).absolute ⟨1,1,false⟩ = none := by
    dsimp only [metadata]
    rw [rows 1 (by decide)]
    rfl
  have clear : (metadata syms w.flags).suppressed (some ⟨0,1,false⟩) ⟨1,1,false⟩ = false := by
    simp only [Meta.suppressed,abs,Option.any_some,Option.any_none]
    simp [metadata,w.clear 0 (by decide),w.clear 1 (by decide)]
  have out := (w.publish q).trans ((w.worker q).reported (w.files q)
    (singleton rows (w.files q) (w.laws q)) left right (w.fresh q id lookup)
    (w.empty q) (by
      intro before p after walk name file sym
      have step := w.visit q id lookup before p after walk name
      rw [sym,rows _ file] at step
      exact step) clear)
  have result : (enrich w.drain.empty w.drain.limit w.drain.text w.index (q.shard w.join)).errors =
      [w.format ⟨1,1,false⟩ false] := by
    cases h : w.drain.empty <;> simp [enrich,h,out,format,Drain.message]
  rw [result]
  refine .next false false [] (.next false false [] ?_)
  simp [LinkBinding.Mir.select,clear]
  exact .done _ _ _

end Routing

variable {m : Merge T (ResolveError C) (ShardOut C) ε}
  {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}

/-- The inputs before bind. The symbol alignment is for the native
scatter, while the ordered offers come from the eager input buffers.
Neither the table nor the native binder is required to have failed. -/
structure Snapshot (m : Merge T (ResolveError C) (ShardOut C) ε)
    (r : Native T ε G P R D L) (g : G) (pop : P) (f : Front T) (t : Calls T)
    (p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop))
    (fs : Files) (project : T.Object → List SystemLink.InputSymbol)
    (w : Routing N H B K X C (symbols r pop project)) where
  bytes : T.Object → ByteArray
  reads : Reads f fs (r.settings g) bytes
  raw : Inputs T.Object
  opened : expand f fs (r.settings g) paths = some raw
  loaded : r.objects pop = raw.map Raw.object
  aligned : ∀ (i : Nat) (u : Raw T.Object) obj, raw[i]? = some u →
    SystemLink.ObjectFile.read u.path u.bytes = .ok obj → project u.object = obj.symbols.toList
  globals : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop)
  comdat : (r.comdat pop).toOption = t.comdat (r.settings g) (r.objects pop)
  classify : (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) p.dropped
  winners : r.winners pop = p.winners
  errors : m.errors = ShardOut.errors
  collected : m.shards p.winners =
    (resolve_mid_exclusions (none : Option Unit) w.drain.empty w.drain.limit
      w.drain.text w.join.rows).1.shard_out

variable {w : Routing N H B K X C (symbols r pop project)}

theorem install (disk : DriverScopeDisk.Reads fs .repeated)
    (s : Snapshot m r g pop f t p fs project w) :
    ∃ h : Handoff m r g pop f t p fs w.format,
      (m.shards (r.winners pop))[w.index]? = some h.shard ∧
      ∃ q : Site w.join w.index, ∃ id,
        h.shard = enrich w.drain.empty w.drain.limit w.drain.text w.index (q.shard w.join) ∧
        (w.view _ q).lookup (w.key "f") = some id ∧
        Member (w.view _ q) id 0 1 ∧ Member (w.view _ q) id 1 1 := by
  have readers := DriverRepeatOffers.bufferReaders disk s.reads
  have seen := DriverRepeatOffers.visits disk s.opened readers s.loaded
  have syms := provider disk s.opened s.loaded s.aligned
  refine DriverRepeatShard.handoff m r g pop f t p w.join w.view w.size w.regions w.sections
    disk project w.hash w.key w.laws (fun q => Nat.le_of_eq (w.files q).symm)
    (enrich w.drain.empty w.drain.limit w.drain.text)
    (s.collected.trans (ordered _ _ _ _)) s.raw s.opened s.loaded s.aligned
    (fun _ u => DriverRepeatOffers.offers ((DriverRepeatOffers.decode ∘ s.bytes) u))
    (DriverRepeatOffers.rows disk s.opened readers) s.globals s.comdat s.classify s.winners
    [] (metadata (symbols r pop project) w.flags) w.clear ?_ ?_
  · intro i u obj pos read j _ weak
    have atRow : symbols r pop project i = obj.symbols.toList := by
      erw [symbols,s.loaded,List.getElem?_map,pos]
      exact s.aligned i u obj pos read
    dsimp only [metadata]
    rw [atRow,Array.getElem!_toList]
  · intro q id lookup left right
    erw [seen,s.errors,DriverTwicePair.ordinary.2.2.2.2]
    exact w.steps syms q id lookup left right

/-- The repeated arm of DriverScopeJoin.joined at its actual snapshot.
Keep the same indexed shard and delivered payload through the native
caller. Display limits may still hide this message. -/
theorem sample {u : Caller r}
    (s : Snapshot m r g pop f t p (DriverUnifiedScope.snapshot .repeated) project w)
    (d : DriverRepeatRender.Report (ShardOut C) (ResolveError C) A ε)
    (clean : Unit → Except ε R)
    (bind : r.bind pop = d.bind (m.shards (r.winners pop)) m.errors clean)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop))
    (entry : Entry {r with run := u.run, expanded := u.expanded (DriverUnifiedScope.snapshot .repeated)}
      (DriverUnifiedScope.snapshot .repeated) argv g pop) :
    ∃ e : Execution u f (m.table t) (DriverUnifiedScope.snapshot .repeated), e.Local .repeated ∧
      e.g = g ∧ e.pop = pop ∧
      ∃ shard sent, (m.shards (r.winners pop))[w.index]? = some shard ∧
        d.enrich shard (w.format ⟨1,1,false⟩ false) ∈ sent ∧
        r.bind pop = .error (d.render sent false) ∧
        r.finish pop = .error (d.render sent false) ∧
        u.run (DriverUnifiedScope.snapshot .repeated) argv = .error (d.render sent false) := by
  have disk := DriverScopeDisk.original .repeated
  obtain ⟨h,atIndex,_⟩ := install disk s
  obtain ⟨e,exit,sent,mem,err,run⟩ :=
    DriverRepeatRender.sample (u := u) disk h d clean bind finish entry s.reads.command
  have group : e.g = g := Except.ok.inj (e.entry.opened.symm.trans entry.opened)
  have loaded : r.load g = .ok e.pop := group ▸ e.entry.loaded
  have population : e.pop = pop := Except.ok.inj (loaded.symm.trans entry.loaded)
  rw [population] at err
  exact ⟨e,exit,group,population,h.shard,sent,atIndex,mem,err,entry.result.symm.trans run,run⟩

#print axioms singleton
#print axioms Routing.steps
#print axioms install
#print axioms sample
end LinkReference.Equivalence.DriverRepeatInstall
