import DriverShardPrep
import DriverComdatPrepPilot

/-! Preparation at one loaded population. The two projections share the
eager objects in occurrence order, even when both buffers are identical.
Classification remains external, applied to the actual packed mask. -/
namespace LinkReference.Equivalence.DriverTablesJoin
open CoreLink (Files Snapshot)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front calls expand Raw)
open DriverProductionObserve (Native Entry Intake Gates paths)
open DriverScopeDisk (Reads first objectA)
open DriverUnifiedScope (InputKind)
open DriverProductionGuards (Inspect connect)
open DriverFreshExits (argv)
open DriverShardPrep
open DriverComdatPrep (Projection Branches untouched dedup table)
open SystemExample (b read_b)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {W ε G P R D L : Type}
  {r : Native T ε G P R D L} {f : Front T} {t : Calls T}
  {x : T.Settings} {fs : Files} {k : InputKind} {bytes : T.Object → ByteArray}
  {route : String → Nat} (a : Gathering T W) (q : Projection T ε)

/-- Input to the first scatter after the local symbol. -/
def names : InputKind → List String
  | .caller => ["_start","f"]
  | .repeated => ["f"]
  | .renamed => ["_start","g"]

def rows (k : InputKind) (route : String → Nat) (s : Nat) :=
  [bucket s 1 ((names k).map route), bucket s 1 [route "f"]]

theorem caller (route : String → Nat) (s : Nat) :
    rows .caller route s = expected route s := by
  simp [rows,names,bucket,expected]

/-- Extend the indexed shard calculation to both refusal inputs. The
same ordered join consumes the two successful worker payloads. -/
theorem shards {u v : T.Object}
    (left : ReadRun a x route 0 u (objectA k))
    (right : ReadRun a x route 1 v b) :
    ∃ z, gather a x [u,v] = some z ∧
      (∀ name ∈ names k ++ ["f"], route name < 16) ∧
      ∀ s, s < 16 → a.rows z s = rows k route s := by
  have l : FileRun a x route 0 u (objectA k) 1 := by
    cases k
    · exact firstOne a (name := "_start") left rfl rfl
    · exact firstOne a (name := "f") left rfl rfl
    · exact firstOne a (name := "_start") left rfl rfl
  have m := firstOne a (name := "f") right rfl rfl
  have one : valid (a.header u) = true := by
    rw [l.header]
    cases k <;>
      change (true && true && (decide ((a.header u).strings ≤ 2147483647) || true)) = true <;>
      simp
  have two : valid (a.header v) = true := by
    rw [m.header]
    change (true && true && (decide ((a.header v).strings ≤ 2147483647) || true)) = true
    simp
  have ns : ((objectA k).symbols.toList.drop 1).map (·.name) = names k := by cases k <;> rfl
  obtain ⟨i,hi,wi⟩ := l.scatter
  obtain ⟨j,hj,wj⟩ := m.scatter
  refine ⟨a.join x [i,j],?_,?_,?_⟩
  · have order : [u,v].indexed = [(0,u),(1,v)] := rfl
    simp [gather,order,one,two,List.mapM_cons,hi,hj,guard]
  · intro name mem
    rcases List.mem_append.mp mem with h | h
    · rw [← ns] at h
      obtain ⟨sym,hs,rfl⟩ := List.mem_map.mp h
      exact l.small sym hs
    · cases List.mem_singleton.mp h
      exact m.small ⟨"f",1,0,0,.inside 1,0,0,0⟩ (.head _)
  · intro s hs
    rw [a.ordered _ _ _ hs,List.map_cons,List.map_cons,List.map_nil,
      wi.exactSlice s hs,wj.exactSlice s hs,rows,← ns,List.map_map]
    rfl

def joined (t : Calls T) (layout : T.Settings → Bool) (tests : Inspect T) :=
  table q (connect (install a t) layout tests)

/-- Recover the actual raw batch of a specified successful load from the
worker equations. No injectivity of object bytes or settings is needed. -/
theorem population {g : G} {pop : P} (reads : Reads fs k)
    (workers : DriverProductionObserve.Reads f fs x bytes)
    (intake : Intake r f fs x) (entry : Entry r fs argv g pop) :
    ∃ u v, r.objects pop = [u,v] ∧ bytes u = first k ∧ bytes v = LinkShared.second ∧
      expand f fs x paths = some [⟨"a.o",first k,u⟩,⟨"b.o",LinkShared.second,v⟩] := by
  obtain ⟨u,v,hu,hv,made⟩ := DriverProductionObserve.batch workers reads.readA reads.readB
  have eq := intake.workers
  rw [DriverProductionObserve.serialGroups,made,entry.opened] at eq
  obtain ⟨p,hp,objs⟩ := intake.loaded g entry.opened
  cases Except.ok.inj (entry.loaded.symm.trans hp)
  have raw : intake.raw g = [⟨"a.o",first k,u⟩,⟨"b.o",LinkShared.second,v⟩] :=
    congrArg Prod.snd (Option.some.inj eq)
  exact ⟨u,v,by rw [objs,raw]; rfl,hu,hv,made⟩

/-- SHF_EXCLUDE (bit 31) is tested by symbol_discard_masks even on
the no-GC arm. Check all section rows, including section zero. -/
def excluded (o : SystemLink.ObjectFile) : Bool :=
  o.sections.toList.any fun s => s.flags.testBit 31

def Clear (bytes : T.Object → ByteArray) (us : List T.Object) : Prop :=
  ∀ u ∈ us, ∃ path ref, SystemLink.ObjectFile.read path (bytes u) = .ok ref ∧ excluded ref = false

theorem clearPair {u v : T.Object} (hu : bytes u = first k) (hv : bytes v = LinkShared.second) :
    Clear (T := T) bytes [u,v] := by
  intro y mem
  rcases List.mem_cons.mp mem with eq | tail
  · subst y
    exact ⟨"a.o",objectA k,by rw [hu,DriverComdatPrep.readFirst],by cases k <;> kernel_rfl⟩
  · cases List.mem_singleton.mp tail
    exact ⟨"b.o",b,by rw [hv,read_b],by kernel_rfl⟩

variable {layout : T.Settings → Bool} {tests : Inspect T}

/-- No ambiguity even if a downstream proof built Prepared independently.
The class calls coincide only after identifying their mask arguments. -/
theorem unique {c : Calls T} {us : List T.Object} (p p' : DriverProductionObserve.Prepared c x us) : p = p' := by
  have d := Option.some.inj (p.comdat.symm.trans p'.comdat)
  have s := Option.some.inj (p.globals.symm.trans p'.globals)
  have y := p.classify
  rw [d] at y
  have h := Option.some.inj (y.symm.trans p'.classify)
  cases p
  cases p'
  dsimp only at d s h
  subst_vars
  rfl

/-- Site laws allow failure. The native branch handlers can differ
from the table's, and no successful winner inputs are supplied here. -/
structure Sites (r : Native T ε G P R D L) (t : Calls T) (g : G) (pop : P)
    (bytes : T.Object → ByteArray) where
  native : Branches T.Object ε
  globals : (r.globals pop).toOption = gather a (r.settings g) (r.objects pop)
  comdat : r.comdat pop = (dedup q.header native (r.objects pop)).map q.pack
  classify : ∀ d, r.comdat pop = .ok d →
    (r.classify pop).toOption = t.classify (r.settings g) (r.objects pop) d
  /-- A replacement requires a write from a section with SHF_EXCLUDE.
  Only the source of a write is needed, regardless of feature shortcuts. -/
  replacement : T.Dropped → Option T.Dropped
  written : ∀ d m, replacement d = some m → ∃ u ∈ r.objects pop,
    ∀ path ref, SystemLink.ObjectFile.read path (bytes u) = .ok ref → excluded ref = true
  winners : ∀ d z, r.comdat pop = .ok d → r.globals pop = .ok z →
    r.winners pop = t.winners (r.settings g) (r.objects pop) ((replacement d).getD d) z

private theorem returned {α : Type} {v : Except ε α} {y : α}
    (eq : v.toOption = some y) : v = .ok y := by
  cases v with
  | error => cases eq
  | ok => exact congrArg Except.ok (Option.some.inj eq)

variable {g : G} {pop : P}

/-- Discharge the first four Gates fields for the very same Prepared.
In particular both native consumers see the mask returned by dedup. -/
theorem projections
    (p : DriverProductionObserve.Prepared (calls f (joined a q t layout tests)) (r.settings g) (r.objects pop))
    (clear : Clear (T := T) bytes (r.objects pop))
    (site : Sites a q r t g pop bytes)
    (fast : ∀ native : Branches T.Object ε, dedup q.header native (r.objects pop) = .ok (untouched 2)) :
    site.replacement p.dropped = none ∧
    r.globals pop = .ok p.shards ∧ r.comdat pop = .ok p.dropped ∧
      r.winners pop = p.winners ∧ r.classify pop = .ok p.classes := by
  have globals := returned (site.globals.trans p.globals)
  have mask : (dedup q.header (q.branches (r.settings g)) (r.objects pop)).toOption.map q.pack =
      some p.dropped := p.comdat
  rw [fast] at mask
  have drop : r.comdat pop = .ok p.dropped := by
    rw [site.comdat,fast]
    exact congrArg Except.ok (Option.some.inj mask)
  have same : site.replacement p.dropped = none := by
    cases eq : site.replacement p.dropped with
    | none => rfl
    | some m =>
      obtain ⟨u,mem,hit⟩ := site.written _ _ eq
      obtain ⟨path,ref,read,off⟩ := clear u mem
      cases off.symm.trans (hit path ref read)
  have win := site.winners _ _ drop globals
  rw [same] at win
  exact ⟨same,globals,drop,win,
    returned ((site.classify _ drop).trans p.classify)⟩

/-- Only local scatter evidence for the reached indices and a class
return at the pilot mask are needed beyond the COMDAT pilot contracts. -/
theorem prepared (t : Calls T) (layout : T.Settings → Bool) (tests : Inspect T)
    (reads : Reads fs k) (workers : DriverProductionObserve.Reads f fs x bytes)
    (intake : Intake r f fs x) (transfer : DriverComdatPrep.Transfer q r fs bytes)
    (settings : ∀ state, (DriverGnuDomain.inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc)
    (scatter : ∀ g, r.expand fs argv = .ok g → ∀ pop, r.load g = .ok pop →
      ∀ i u, (r.objects pop)[i]? = some u → ∀ path ref, paths[i]? = some path →
        SystemLink.ObjectFile.read path (bytes u) = .ok ref →
        ReadRun a (r.settings g) route i u ref)
    (classes : ∀ g, r.expand fs argv = .ok g → ∀ pop, r.load g = .ok pop →
      ∃ y, t.classify (r.settings g) (r.objects pop) (q.pack (untouched 2)) = some y) :
    let c := calls f (joined a q t layout tests)
    ∃ g pop batch, Entry r fs argv g pop ∧ r.settings g = x ∧
      expand f fs (r.settings g) paths = some batch ∧ r.objects pop = batch.map Raw.object ∧
      Clear (T := T) bytes (r.objects pop) ∧ ∃ p : DriverProductionObserve.Prepared c (r.settings g) (r.objects pop),
        p.dropped = q.pack (untouched 2) ∧ c.kept p.dropped = (fun _ _ => true) ∧
        (∀ native : Branches T.Object ε,
          dedup q.header native (r.objects pop) = .ok (untouched 2)) ∧
        (∀ name ∈ names k ++ ["f"], route name < 16) ∧
        (∀ s, s < 16 → a.rows p.shards s = rows k route s) ∧
        ∀ site : Sites a q r t g pop bytes, site.replacement p.dropped = none ∧
          r.globals pop = .ok p.shards ∧ r.comdat pop = .ok p.dropped ∧
          r.winners pop = p.winners ∧ r.classify pop = .ok p.classes := by
  obtain ⟨g,pop,entry,cmd,_,fast,live,_,_,make⟩ :=
    DriverComdatPrep.pilot q (install a t) layout tests reads workers intake transfer settings
  obtain ⟨u,v,files,hu,hv,made⟩ := population reads workers intake entry
  have run := scatter g entry.opened pop entry.loaded
  rw [files] at run
  obtain ⟨z,hz,small,ordered⟩ := shards a
    (run 0 u rfl "a.o" (objectA k) rfl (by rw [hu,DriverComdatPrep.readFirst]))
    (run 1 v rfl "b.o" b rfl (by rw [hv,read_b]))
  obtain ⟨y,hy⟩ := classes g entry.opened pop entry.loaded
  have glob : gather a (r.settings g) (r.objects pop) = some z := by rw [files]; exact hz
  obtain ⟨p,drop,shard,_⟩ := make z y glob hy
  have clear : Clear (T := T) bytes (r.objects pop) := by
    rw [files]
    exact clearPair (T := T) hu hv
  refine ⟨g,pop,[⟨"a.o",first k,u⟩,⟨"b.o",LinkShared.second,v⟩],entry,cmd,?_,files,clear,
    p,drop,?_,fast,small,?_,fun site => projections a q p clear site fast⟩
  · rw [cmd]
    exact made
  · rw [drop]
    exact live
  · rw [shard]
    exact ordered

/-- The remaining continuation laws use the native winner and the
all-live function. Neither successful binding nor diagnosis is required. -/
theorem execution {u : DriverScopeJoin.Caller r} {batch : DriverProductionRoot.Inputs T.Object}
    (entry : Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (opened : expand f fs (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object)
    (p : DriverProductionObserve.Prepared (calls f (joined a q t layout tests)) (r.settings g) (r.objects pop))
    (live : (joined a q t layout tests).kept p.dropped = fun _ _ => true)
    (fast : ∀ native : Branches T.Object ε, dedup q.header native (r.objects pop) = .ok (untouched 2))
    (clear : Clear (T := T) bytes (r.objects pop))
    (site : Sites a q r t g pop bytes)
    (kept : ∀ y, r.bind pop = .ok y → r.kept y = fun _ _ => true)
    (finish : r.finish pop = (r.bind pop).bind (r.bound pop))
    (bind : ∀ d, r.comdat pop = .ok d →
      t.bind (r.settings g) (r.objects pop) d (r.winners pop) = (r.bind pop).toOption.map r.binding)
    (bound : ∀ y, r.bind pop = .ok y → r.bound pop y = (r.diagnose pop y).bind r.checked)
    (diagnose : ∀ y, r.bind pop = .ok y →
      t.undefined (r.settings g) (r.objects pop) (r.binding y) (r.kept y) =
        (r.diagnose pop y).toOption.map fun _ => ()) :
    ∃ e : DriverScopeJoin.Execution u f (joined a q t layout tests) fs,
      e.g = g ∧ e.pop = pop ∧ e.prep.shards = p.shards ∧ e.prep.dropped = p.dropped ∧
      e.prep.classes = p.classes ∧ e.prep.winners = r.winners pop := by
  obtain ⟨_,glob,drop,win,cls⟩ := projections a q p clear site fast
  have same (y) (h : r.bind pop = .ok y) :
      r.kept y = (joined a q t layout tests).kept p.dropped := (kept y h).trans live.symm
  have binding := bind _ drop
  rw [win] at binding
  have gates : Gates r pop p := by
    refine ⟨glob,drop,win,cls,same,finish,binding,bound,?_⟩
    intro y h
    have ok := diagnose y h
    rw [same y h] at ok
    exact ok
  exact ⟨⟨g,pop,entry,cmd,batch,opened,files,p,gates⟩,rfl,rfl,rfl,rfl,rfl,win.symm⟩

#print axioms shards
#print axioms population
#print axioms clearPair
#print axioms prepared
#print axioms unique
#print axioms projections
#print axioms execution
end LinkReference.Equivalence.DriverTablesJoin
