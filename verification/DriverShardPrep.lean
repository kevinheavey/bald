import DriverShardPrepScatter
import DriverScopeJoinRoute
import DriverPositiveExampleInput
import SystemExampleReadSecond

/-! The no-wrap resolve_phase1 fork. Keep the worker payloads opaque, including
slots and key state. Observe only symbol indices in the returned shard slices.
Writes uses the pointwise conclusions of ScatteredNames.scattered. Translation of the
outer Rust caller and the per-file scatter runs are separate obligations. -/
namespace LinkReference.Equivalence.DriverShardPrep
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front calls)
open DriverProductionObserve (Native Entry paths)
open DriverScopeJoin (Execution Caller)
open DriverPositiveExample
open SystemLink (ObjectFile)
open SystemExample (b read_b)
open DriverFreshExits (argv)

structure Header where
  symbols : Nat
  first : Nat
  strings : Nat
  lengths : List Nat

/-- resolve_phase1 and original_lengths_fit, including the large-table fallback. -/
def valid (h : Header) : Bool :=
  decide (h.symbols < 2^32) &&
  h.lengths.length == h.symbols - min h.first h.symbols &&
  (decide (h.strings ≤ 2147483647) || h.lengths.all (· < 2147483647))

structure Gathering (T : Types) (W : Type) where
  header : T.Object → Header
  worker : T.Settings → Nat × T.Object → Option W
  join : T.Settings → List W → T.Shards
  output : W → Scatter
  rows : T.Shards → Nat → List (List (Option Nat))
  ordered : ∀ x ws s, s < 16 → rows (join x ws) s = ws.map fun w => (output w).slice s

variable {T : Types} {W : Type} (a : Gathering T W)

def gather (x : T.Settings) (us : List T.Object) : Option T.Shards := do
  guard (us.length ≤ 2^32 - 3)
  guard (us.all fun u => valid (a.header u))
  return a.join x (← us.indexed.mapM (a.worker x))

/-- Project the first-global split and original metadata from a reader result.
The string table itself need not be small. -/
def metadata (o : ObjectFile) (first strings : Nat) : Header :=
  ⟨o.symbols.size,first,strings,
    (o.symbols.toList.drop first).map fun sym => sym.name.toUTF8.size⟩

variable {x : T.Settings} {route : String → Nat}

/-- Local evidence only. The indexed worker must return the observed slices
for this very object. In particular a defining-offers list is insufficient. -/
structure FileRun (x : T.Settings) (route : String → Nat) (i : Nat)
    (u : T.Object) (o : ObjectFile) (first : Nat) : Prop where
  header : a.header u = metadata o first (a.header u).strings
  small : ∀ sym ∈ o.symbols.toList.drop first, route sym.name < 16
  scatter : ∃ w, a.worker x (i,u) = some w ∧
    Writes (a.output w) first ((o.symbols.toList.drop first).map fun sym => route sym.name)

/-- Use the ordered-binding split exposed by the parser. No specific
first_global, number of nonlocals or spelling is part of this contract. -/
def ReadRun (x : T.Settings) (route : String → Nat) (i : Nat)
    (u : T.Object) (o : ObjectFile) : Prop :=
  ∃ first, (∀ j sym, o.symbols[j]? = some sym → (sym.binding = 0 ↔ j < first)) ∧
    FileRun a x route i u o first

theorem firstOne {i : Nat} {u : T.Object} {o : ObjectFile}
    (run : ReadRun a x route i u o)
    (zero : o.symbols[0]? = some ⟨"",0,0,0,.undefined,0,0,0⟩)
    {name : String} (start : o.symbols[1]? = some ⟨name,1,0,0,.inside 1,0,0,0⟩) :
    FileRun a x route i u o 1 := by
  obtain ⟨first,split,work⟩ := run
  have lo : 0 < first := (split 0 _ zero).mp rfl
  have hi : ¬ 1 < first := fun lt => Nat.one_ne_zero ((split 1 _ start).mpr lt)
  rwa [show first = 1 by omega] at work

theorem homes {u : T.Object} (left : FileRun a x route 0 u PC.a 1) :
    route "_start" < 16 ∧ route "f" < 16 :=
  ⟨left.small ⟨"_start",1,0,0,.inside 1,0,0,0⟩ (.head _),
   left.small ⟨"f",1,0,0,.undefined,0,0,0⟩ (.tail _ (.head _))⟩

def expected (route : String → Nat) (s : Nat) : List (List (Option Nat)) :=
  [(if route "_start" = s then [some 1] else []) ++
    (if route "f" = s then [some 2] else []),
   if route "f" = s then [some 1] else []]

theorem pair {u v : T.Object} (left : FileRun a x route 0 u PC.a 1)
    (right : FileRun a x route 1 v b 1) :
    ∃ z, gather a x [u,v] = some z ∧ ∀ s, s < 16 → a.rows z s = expected route s := by
  have one : valid (a.header u) = true := by
    rw [left.header]
    change (true && true && (decide ((a.header u).strings ≤ 2147483647) || true)) = true
    simp
  have two : valid (a.header v) = true := by
    rw [right.header]
    change (true && true && (decide ((a.header v).strings ≤ 2147483647) || true)) = true
    simp
  obtain ⟨l,hl,sl⟩ := left.scatter
  obtain ⟨r,hr,sr⟩ := right.scatter
  refine ⟨a.join x [l,r],?_,?_⟩
  · have order : [u,v].indexed = [(0,u),(1,v)] := rfl
    simp [gather,order,one,two,List.mapM_cons,hl,hr,guard]
  · intro s hs
    rw [a.ordered _ _ _ hs,List.map_cons,List.map_cons,List.map_nil,
      sl.exactSlice s hs,sr.exactSlice s hs]
    change [bucket s 1 [route "_start",route "f"], bucket s 1 [route "f"]] = _
    simp [bucket,expected]

variable {ε G P R D L : Type} {r : Native T ε G P R D L}
  {f : Front T} {t : Calls T} {fs : CoreLink.Files} {g : G} {pop : P}

/-- Install only the globals projection of the table. -/
def install (t : Calls T) : Calls T := {t with globals := gather a}

/-- Contracts for reached calls, allowing either projection to fail.
The native group and population can depend on the surrounding disk. -/
structure Site (r : Native T ε G P R D L) (t : Calls T) (g : G) (pop : P) : Prop where
  table : t.globals (r.settings g) (r.objects pop) =
    gather a (r.settings g) (r.objects pop)
  native : (r.globals pop).toOption = t.globals (r.settings g) (r.objects pop)

theorem installed (native : (r.globals pop).toOption =
    gather a (r.settings g) (r.objects pop)) (t : Calls T) :
    Site a r (install a t) g pop := ⟨rfl,native⟩

/-- From the actual eager objects, not a replacement population computed
by the reference reader. The reference fixes the metadata of each worker. -/
theorem globals {u v : T.Object} (site : Site a r t g pop)
    (files : r.objects pop = [u,v])
    (left : FileRun a (r.settings g) route 0 u PC.a 1)
    (right : FileRun a (r.settings g) route 1 v b 1) :
    ∃ z, t.globals (r.settings g) (r.objects pop) = some z ∧
      r.globals pop = .ok z ∧ ∀ s, s < 16 → a.rows z s = expected route s := by
  obtain ⟨z,ok,rows⟩ := pair a left right
  have table : t.globals (r.settings g) (r.objects pop) = some z := by
    rw [site.table,files,ok]
  refine ⟨z,table,?_,rows⟩
  have returned := site.native.trans table
  cases h : r.globals pop <;> rw [h] at returned
  · cases returned
  · cases Option.some.inj returned
    rfl

/-- Independent obligations of the other forks at the returned value. -/
structure Other (r : Native T ε G P R D L) (t : Calls T) (g : G) (pop : P)
    (z : T.Shards) where
  dropped : T.Dropped
  classes : T.Classes
  comdat : t.comdat (r.settings g) (r.objects pop) = some dropped
  classify : t.classify (r.settings g) (r.objects pop) dropped = some classes
  off : t.collects (r.settings g) = false
  ordinary : t.overlaps (r.settings g) (r.objects pop)
    (t.winners (r.settings g) (r.objects pop) dropped z) = false

/-- Populate Prepared before supplying any bind or diagnostic facts. -/
private def assemble (f : Front T) {z : T.Shards}
    (table : t.globals (r.settings g) (r.objects pop) = some z)
    (m : Other r t g pop z) :
    DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop) :=
  ⟨z,m.dropped,m.classes,table,m.comdat,m.classify,m.off,m.ordinary⟩

theorem prepared (f : Front T) {u v : T.Object} (site : Site a r t g pop)
    (files : r.objects pop = [u,v])
    (left : ReadRun a (r.settings g) route 0 u PC.a)
    (right : ReadRun a (r.settings g) route 1 v b)
    (other : ∀ z, r.globals pop = .ok z →
      (∀ s, s < 16 → a.rows z s = expected route s) → Nonempty (Other r t g pop z)) :
    ∃ p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop),
      r.globals pop = .ok p.shards ∧ route "_start" < 16 ∧ route "f" < 16 ∧
      ∀ s, s < 16 → a.rows p.shards s = expected route s := by
  have l := firstOne a (name := "_start") left rfl rfl
  obtain ⟨z,table,native,rows⟩ := globals a site files l (firstOne a (name := "f") right rfl rfl)
  obtain ⟨m⟩ := other z native rows
  exact ⟨assemble f table m,native,(homes a l).1,(homes a l).2,rows⟩

structure Remaining (r : Native T ε G P R D L) (t : Calls T) (g : G) (pop : P)
    (z : T.Shards) extends Other r t g pop z where
  drop : r.comdat pop = .ok dropped
  winners : r.winners pop = t.winners (r.settings g) (r.objects pop) dropped z
  classified : r.classify pop = .ok classes
  kept : ∀ y, r.bind pop = .ok y → r.kept y = t.kept dropped
  finish : r.finish pop = (r.bind pop).bind (r.bound pop)
  bind : t.bind (r.settings g) (r.objects pop) dropped (r.winners pop) =
    (r.bind pop).toOption.map r.binding
  bound : ∀ y, r.bind pop = .ok y → r.bound pop y = (r.diagnose pop y).bind r.checked
  diagnose : ∀ y, r.bind pop = .ok y →
    t.undefined (r.settings g) (r.objects pop) (r.binding y) (t.kept dropped) =
      (r.diagnose pop y).toOption.map (fun _ => ())

/-- The two reads suffice on an arbitrary disk. Supply the other forks
and continuation only at a successful native return with these slices. -/
theorem execution {c : Caller r}
    (entry : Entry {r with run := c.run, expanded := c.expanded fs} fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (diskA : fs.read "a.o" = some PC.first) (diskB : fs.read "b.o" = some LinkShared.second)
    {u v : T.Object}
    (eagerA : f.eager (r.settings g) 0 "a.o" PC.first = some u)
    (eagerB : f.eager (r.settings g) 1 "b.o" LinkShared.second = some v)
    (files : r.objects pop = [u,v]) (site : Site a r t g pop)
    (worker : ∀ (i : Nat) path bytes obj ref, paths[i]? = some path → fs.read path = some bytes →
      f.eager (r.settings g) i path bytes = some obj →
      ObjectFile.read path bytes = .ok ref →
      ReadRun a (r.settings g) route i obj ref)
    (rest : ∀ z, r.globals pop = .ok z →
      (∀ s, s < 16 → a.rows z s = expected route s) → Nonempty (Remaining r t g pop z)) :
    ∃ e : Execution c f t fs, e.g = g ∧ e.pop = pop ∧
      ∀ s, s < 16 → a.rows e.prep.shards s = expected route s := by
  obtain ⟨z,table,native,rows⟩ := globals a site files
    (firstOne a (name := "_start") (worker 0 _ _ _ _ rfl diskA eagerA PC.read_a) rfl rfl)
    (firstOne a (name := "f") (worker 1 _ _ _ _ rfl diskB eagerB read_b) rfl rfl)
  obtain ⟨m⟩ := rest z native rows
  have binding := m.bind
  rw [m.winners] at binding
  refine ⟨⟨g,pop,entry,cmd,[⟨"a.o",PC.first,u⟩,⟨"b.o",LinkShared.second,v⟩],?_,files,
    assemble f table m.toOther,
    ⟨native,m.drop,m.winners,m.classified,m.kept,m.finish,binding,m.bound,m.diagnose⟩⟩,
    rfl,rfl,rows⟩
  apply DriverProductionRoot.expand_iff.mpr
  refine ⟨rfl,?_⟩
  rintro (_ | _ | i) hi
  · exact ⟨_,_,diskA,eagerA,rfl⟩
  · exact ⟨_,_,diskB,eagerB,rfl⟩
  · simp [paths] at hi; omega

#print axioms firstOne
#print axioms pair
#print axioms globals
#print axioms prepared
#print axioms execution
end LinkReference.Equivalence.DriverShardPrep
