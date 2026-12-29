import DriverTablesJoin
import DriverWinnerGatePilot
import DriverClassPrep

/-! The two arms of the stripped caller's finish join. Resolve may use a
replacement mask only after an exclusion write. Require the shard walk on
the original mask only once that possibility has been ruled out. -/
namespace LinkReference.Equivalence.DriverPreparedPair
open CoreLink (Files Snapshot)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Intake paths)
open DriverProductionRoot (Front calls expand Raw)
open DriverProductionGuards (Inspect)
open DriverFreshExits (argv)
open DriverComdatPrep (Projection untouched dedup Branches)
open DriverTablesJoin (Clear Sites excluded)
open DriverWinnerGate (View Fork Agreement base)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {W ε G P R D L : Type}
  (a : DriverShardPrep.Gathering T W) (v : View T) (q : Projection T ε)
  (t : Calls T) (layout : T.Settings → Bool) (tests : Inspect T)
  {r : Native T ε G P R D L} {front : Front T} {fs : Files}
  {bytes : T.Object → ByteArray} {x : T.Settings} {route : String → Nat}

def installed := DriverWinnerGate.install a v (base a q t layout tests)

structure Resolve (r : Native T ε G P R D L) (bytes : T.Object → ByteArray)
    (route : String → Nat) (g : G) (pop : P) where
  replacement : T.Dropped → Option T.Dropped
  written : ∀ d m, replacement d = some m → ∃ u ∈ r.objects pop,
    ∀ path ref, SystemLink.ObjectFile.read path (bytes u) = .ok ref → excluded ref = true
  original : (∀ d, replacement d = none) → Fork a v q t layout tests r bytes route g pop

variable {g : G} {pop : P}

/-- A classifier can return early even with a stale slice. Check the
translated mask projection independently of that return. -/
theorem absentPair {α : Type} {ms : List (Option α)} (bits : α → List Bool)
    (copy : ms.map (Option.map bits) = q.masks (q.pack (untouched 2))) :
    ms = [none,none] := by
  have h := copy.trans (q.copy (untouched 2) (by decide) (by simp [untouched]))
  change _ = [none,none] at h
  obtain ⟨u,us,rfl,one,rest⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨w,ws,rfl,two,last⟩ := List.map_eq_cons_iff.mp rest
  rw [Option.map_eq_none_iff.mp one, Option.map_eq_none_iff.mp two,
    List.map_eq_nil_iff.mp last]

theorem retainedRows {batch : DriverProductionRoot.Inputs T.Object}
    (opened : expand front fs x paths = some batch)
    (size : T.Object → Nat)
    (retained : ∀ i (hi : i < paths.length) b, fs.read paths[i] = some b →
      ∀ u, front.eager x i paths[i] b = some u → size u = Relr.Elf.number b 60 2) :
    DriverClassPrep.Retained size batch := by
  intro row mem
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨len,each⟩ := DriverProductionRoot.expand_iff.mp opened
  have bound : i < paths.length := by omega
  obtain ⟨b,u,read,parsed,atRow⟩ := each i bound
  rw [List.getElem?_eq_getElem hi] at atRow
  rw [Option.some.inj atRow]
  exact retained i bound b read u parsed

theorem unchanged (s : Resolve a v q t layout tests r bytes route g pop)
    (clear : Clear (T := T) bytes (r.objects pop)) : ∀ d, s.replacement d = none := by
  intro d
  cases eq : s.replacement d with
  | none => rfl
  | some m =>
    obtain ⟨u,mem,hit⟩ := s.written _ _ eq
    obtain ⟨path,ref,read,off⟩ := clear u mem
    cases off.symm.trans (hit path ref read)

/-- Derive the winner law of Sites from the actual numbered walks. The
class projection may fail and is required only at the returned mask. -/
theorem sites (s : Resolve a v q t layout tests r bytes route g pop)
    (clear : Clear (T := T) bytes (r.objects pop))
    (classify : ∀ d, r.comdat pop = .ok d →
      (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) d)
    {d z} (mask : r.comdat pop = .ok d) (globals : r.globals pop = .ok z)
    (agree : Agreement v route (r.winners pop)
      ((installed a v q t layout tests).winners (r.settings g) (r.objects pop) d z)) :
    ∃ site : Sites a q r (installed a v q t layout tests) g pop bytes,
      site.replacement = s.replacement := by
  have same := unchanged a v q t layout tests s clear
  let f := s.original same
  refine ⟨⟨f.branches,f.globals,f.mask,classify,s.replacement,s.written,?_⟩,rfl⟩
  intro d' z' hd hz
  cases Except.ok.inj (mask.symm.trans hd)
  cases Except.ok.inj (globals.symm.trans hz)
  erw [same d]
  exact agree.1

/-- The same ordered reads supply the exclusion test, the classifier's
directory lengths and the resolve fork. Return a site usable by
DriverTablesJoin.execution without a separate winner or mask equation. -/
theorem pilot (reads : DriverScopeDisk.Reads fs .caller)
    (workers : DriverProductionObserve.Reads front fs x bytes)
    (intake : Intake r front fs x) (transfer : DriverComdatPrep.Transfer q r fs bytes)
    (settings : ∀ state, (DriverGnuDomain.inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc)
    (resolve : ∀ g pop, Entry r fs argv g pop →
      Nonempty (Resolve a v q t layout tests r bytes route g pop)) :
    let c := installed a v q t layout tests
    ∃ g pop batch, Entry r fs argv g pop ∧ r.settings g = x ∧
      expand front fs (r.settings g) paths = some batch ∧ r.objects pop = batch.map Raw.object ∧
      Clear (T := T) bytes (r.objects pop) ∧
      (∀ native : Branches T.Object ε, dedup q.header native (r.objects pop) = .ok (untouched 2)) ∧
      let d := q.pack (untouched 2)
      r.comdat pop = .ok d ∧ c.kept d = (fun _ _ => true) ∧
      ∀ y, t.classify (r.settings g) (r.objects pop) d = some y →
        (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) d →
        ∃ p : DriverProductionObserve.Prepared (calls front c) (r.settings g) (r.objects pop),
          p.dropped = d ∧ p.classes = y ∧ r.globals pop = .ok p.shards ∧
          r.comdat pop = .ok p.dropped ∧ Agreement v route (r.winners pop) p.winners ∧
          r.classify pop = .ok p.classes ∧
          ∃ site : Sites a q r c g pop bytes, site.replacement p.dropped = none := by
  have clean (g pop) (e : Entry r fs argv g pop) : Clear (T := T) bytes (r.objects pop) := by
    obtain ⟨u,w,files,hu,hw,_⟩ := DriverTablesJoin.population reads workers intake e
    rw [files]
    exact DriverTablesJoin.clearPair (T := T) hu hw
  obtain ⟨g,pop,e,cmd,z,d,hz,hd,agree,make⟩ :=
    DriverWinnerGate.pilot a v q t layout tests (route := route) reads workers intake transfer settings
      (fun g pop e => by
        obtain ⟨s⟩ := resolve g pop e
        exact ⟨s.original (unchanged a v q t layout tests s (clean g pop e))⟩)
  obtain ⟨s⟩ := resolve g pop e
  have clear := clean g pop e
  have same := unchanged a v q t layout tests s clear
  obtain ⟨u,w,files,hu,hw,opened⟩ := DriverTablesJoin.population reads workers intake e
  obtain ⟨gg,pp,again,_,_,fast,live,_⟩ :=
    DriverComdatPrep.pilot q t layout tests reads workers intake transfer settings
  cases Except.ok.inj (e.opened.symm.trans again.opened)
  cases Except.ok.inj (e.loaded.symm.trans again.loaded)
  have mask := (s.original same).mask
  rw [fast] at mask
  have eq : d = q.pack (untouched 2) := Except.ok.inj (hd.symm.trans mask)
  subst d
  refine ⟨g,pop,[⟨"a.o",DriverScopeDisk.first .caller,u⟩,⟨"b.o",LinkShared.second,w⟩],
    e,cmd,by rw [cmd]; exact opened,files,clear,fast,hd,live,?_⟩
  intro y classified native
  obtain ⟨p,glob,drop,cls,win⟩ := make y (by rw [← cmd]; exact classified)
  obtain ⟨site,_⟩ := sites a v q t layout tests s clear (fun d ret => by
    cases Except.ok.inj (hd.symm.trans ret)
    exact native) hd hz agree
  obtain ⟨noWrite,_,_,_,returned⟩ := DriverTablesJoin.projections a q
    (t := installed a v q t layout tests) (layout := layout) (tests := tests) p clear site fast
  exact ⟨p,Except.ok.inj (drop.symm.trans hd),cls,glob,drop,win,returned,site,noWrite⟩

#print axioms absentPair
#print axioms retainedRows
#print axioms unchanged
#print axioms sites
#print axioms pilot
end LinkReference.Equivalence.DriverPreparedPair
