import DriverCallerGatherTrace
import DriverShardPrep
import DriverScopeDisk
import LinkReferenceDefinitions

/-! The two guards used by DriverSuccessGates.driver. Use DirectRows.size,
rows.size and rows.reads at shard zero for the count and decoder equations.
The worker evidence concerns only the no-wrap collect_occurrences branch.
No winner, binding, diagnostic result or provider lookup is needed. -/
namespace LinkReference.Equivalence.DriverCallerGather
open DriverPositiveExample
open DriverProductionObserve (Native paths)
open DriverProductionRoot (Front Inputs Raw expand expand_iff)
open DriverShardPrep (Gathering FileRun Site expected metadata)
open Relr.Elf.Objects (FileInfo readInfoAs)
open LinkObjects (firstNonlocal orderedBindings)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : LinkRoutes.Types} {W ε G P R D L : Type}
  {r : Native T ε G P R D L} {t : LinkRoutes.Calls T} {front : Front T}
  {disk : CoreLink.Files} {x : T.Settings} {batch : Inputs T.Object}
  {infos : Nat → FileInfo} {n : Nat} {g : G} {pop : P}

/-- The subfields already available from DirectRows. Keep the same infos
function as the walk, including when it is arbitrary outside the batch. -/
structure Decoded {α : Type} (batch : Inputs α) (infos : Nat → FileInfo) (n : Nat) : Prop where
  count : n = (batch.map Raw.bytes).length
  read : ∀ i < n, ∃ bytes, (batch.map Raw.bytes)[i]? = some bytes ∧
    readInfoAs 8 1 bytes = .ok (infos i)

/-- Apply to d.size, d.rows.size and d.rows.reads for d := direct 0 h.
Neither the reference symbol equations nor a chosen provider are needed. -/
theorem decoded {α : Type} {us : Inputs α} {fs : Array SystemLink.ObjectFile}
    (size : fs.size = n) (raw : fs.size = (us.map Raw.bytes).length)
    (reads : ∀ i < fs.size, ∃ bytes path o, (us.map Raw.bytes)[i]? = some bytes ∧
      SystemLink.ObjectFile.read path bytes = .ok o ∧ o.machine = .x86 ∧
      readInfoAs 8 1 bytes = .ok (infos i) ∧ fs[i]!.symbols = o.symbols) :
    Decoded us infos n := by
  refine ⟨size.symm.trans raw,?_⟩
  intro i lt
  obtain ⟨bytes,_,_,hit,_,_,read,_⟩ := reads i (by omega)
  exact ⟨bytes,hit,read⟩

private def check (bytes : ByteArray) : Bool :=
  match readInfoAs 8 1 bytes with
  | .ok info => orderedBindings info && firstNonlocal info == 1 && decide (1 < info.symbols.size)
  | .error _ => false

private theorem pair : check PC.first = true ∧ check LinkShared.second = true :=
  ⟨by decide +kernel,by decide +kernel⟩

/-- Use the original disk reads, independently of hash routing or whether
the collector has returned. This supplies the ordered premise directly. -/
theorem partition (reads : DriverScopeDisk.Reads disk .caller)
    (opened : expand front disk x paths = some batch) (d : Decoded batch infos n) :
    n = 2 ∧ ∀ i < n, (orderedBindings (infos i) = true ∧ firstNonlocal (infos i) = 1) ∧
      1 < (infos i).symbols.size := by
  have raw : batch.map Raw.bytes = [PC.first,LinkShared.second] := by
    have h := DriverProductionRoot.diskBytes opened
    rw [paths,List.mapM_cons,List.mapM_cons,reads.readA,reads.readB] at h
    exact Option.some.inj h.symm
  have count := d.count
  rw [raw] at count
  change n = 2 at count
  refine ⟨count,?_⟩
  intro i lt
  obtain ⟨bytes,atRow,read⟩ := d.read i lt
  rw [raw] at atRow
  have h : check bytes = true := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (show PC.first = bytes from Option.some.inj atRow) ▸ pair.1
    · exact (show LinkShared.second = bytes from Option.some.inj atRow) ▸ pair.2
  simpa only [check,read,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h

/-- Specialize BaldStage.ReadsTables.globals only after proving the
reference check. A local zero row alone would give only a lower bound. -/
theorem boundary {info : FileInfo} {fg : Nat}
    (checked : (orderedBindings info = true ∧ firstNonlocal info = 1) ∧
      1 < info.symbols.size)
    (globals : orderedBindings info = true → ∀ i s, info.symbols[i]? = some s →
      (s.binding = 0 ↔ i < fg)) : fg = 1 := by
  obtain ⟨⟨ordered,first⟩,two⟩ := checked
  have split := (LinkObjects.orderedBindings_iff info).mp ordered
  have eq (i : Nat) (lt : i < info.symbols.size) : i < 1 ↔ i < fg := by
    have atRow := Array.getElem?_eq_getElem lt
    have h := (split.local_iff atRow).trans (globals ordered i _ atRow)
    rwa [first] at h
  have low := eq 0 (by omega)
  have high := eq 1 two
  omega

def route (hash : String → Nat) (name : String) := hash name % 16

variable (a : Gathering T W) (hash : String → Nat)

/-- At a successful eager read, compare sh_info, symbol count and metadata
to the two readers. The returned worker exposes cursor and store steps.
Both output positions and the partition are derived below. -/
structure Worker (x : T.Settings) (i : Nat) (u : T.Object)
    (o : SystemLink.ObjectFile) (info : FileInfo) : Prop where
  globals : orderedBindings info = true → ∀ j s, info.symbols[j]? = some s →
    (s.binding = 0 ↔ j < (a.header u).first)
  header : a.header u = metadata o (a.header u).first (a.header u).strings
  run : ∃ w, a.worker x (i,u) = some w ∧
    Trace (a.output w) (a.header u).first
      ((o.symbols.toList.drop (a.header u).first).map fun sym => route hash sym.name)

theorem file {i u o info} (work : Worker a hash x i u o info)
    (checked : (orderedBindings info = true ∧ firstNonlocal info = 1) ∧
      1 < info.symbols.size) : FileRun a x (route hash) i u o 1 := by
  have header := work.header
  have fg := boundary checked work.globals
  rw [fg] at header
  obtain ⟨w,run,steps⟩ := work.run
  rw [fg] at steps
  refine ⟨header,fun _ _ => Nat.mod_lt _ (by decide),w,run,steps.writes ?_⟩
  intro s mem
  obtain ⟨sym,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.mod_lt _ (by decide)

/-- Region.number ignores its file argument and reads Here. A symbol from
either file suffices for this pair, even when the two routes collide. -/
def Returned (z : T.Shards) (j : Nat) : Prop :=
  ∃ s < 16, ∃ row ∈ a.rows z s, some j ∈ row

theorem nonlocalRow {z : T.Shards}
    (rows : ∀ s < 16, a.rows z s = expected (route hash) s)
    {j : Nat} (hit : Returned a z j) : 1 ≤ j := by
  obtain ⟨s,lt,row,mem,atRow⟩ := hit
  rw [rows s lt,expected] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · by_cases start : route hash "_start" = s <;> by_cases use : route hash "f" = s <;>
      simp [start,use] at atRow <;> omega
  · split at atRow <;> simp at atRow <;> omega

/-- Supply DriverSuccessGates.driver's opened and files equations and
the two decoder projections above. Compare only reached worker calls.
The remaining suffix bridge is provenance of the symbol read by number
from the joined arrays. The later GNU undefined-ID tail is independent. -/
theorem caller (reads : DriverScopeDisk.Reads disk .caller)
    (opened : expand front disk (r.settings g) paths = some batch)
    (files : r.objects pop = batch.map Raw.object) (d : Decoded batch infos n)
    (site : Site a r t g pop)
    (worker : ∀ i (lt : i < paths.length) bytes u o,
      disk.read paths[i] = some bytes →
      front.eager (r.settings g) i paths[i] bytes = some u →
      SystemLink.ObjectFile.read paths[i] bytes = .ok o →
      Worker a hash (r.settings g) i u o (infos i)) :
    (∀ i < n, orderedBindings (infos i) = true) ∧
    ∃ z, t.globals (r.settings g) (r.objects pop) = some z ∧ r.globals pop = .ok z ∧
      (∀ s < 16, a.rows z s = expected (route hash) s) ∧
      ∀ (i : Nat) u, (r.objects pop)[i]? = some u →
        (a.header u).first = 1 ∧ ∀ j, Returned a z j → (a.header u).first ≤ j := by
  obtain ⟨count,split⟩ := partition reads opened d
  obtain ⟨len,rows⟩ := expand_iff.mp opened
  obtain ⟨b,u,rd,hu,ru⟩ := rows 0 (by decide)
  obtain ⟨c,v,re,hv,rv⟩ := rows 1 (by decide)
  have left : b = PC.first := Option.some.inj (rd.symm.trans reads.readA)
  have right : c = LinkShared.second := Option.some.inj (re.symm.trans reads.readB)
  subst b c
  have l := file a hash (worker 0 (by decide) _ _ _ rd hu PC.read_a) (split 0 (by omega))
  have h := file a hash (worker 1 (by decide) _ _ _ re hv SystemExample.read_b) (split 1 (by omega))
  have objs : r.objects pop = [u,v] := by
    rw [files]
    apply List.ext_getElem?
    rintro (_ | _ | i)
    · rw [List.getElem?_map,ru]; rfl
    · rw [List.getElem?_map,rv]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map,len]; simp [paths])]
      rfl
  obtain ⟨z,table,native,slices⟩ := DriverShardPrep.globals a site objs l h
  refine ⟨fun i lt => (split i lt).1.1,z,table,native,slices,?_⟩
  intro i obj pos
  have one : (a.header obj).first = 1 := by
    rw [objs] at pos
    rcases List.mem_cons.mp (List.mem_of_getElem? pos) with rfl | m
    · exact congrArg DriverShardPrep.Header.first l.header
    · have eq : obj = v := List.mem_singleton.mp m
      subst obj
      exact congrArg DriverShardPrep.Header.first h.header
  exact ⟨one,fun _ hit => by rw [one]; exact nonlocalRow a hash slices hit⟩

#print axioms decoded
#print axioms partition
#print axioms boundary
#print axioms file
#print axioms nonlocalRow
#print axioms caller
end LinkReference.Equivalence.DriverCallerGather
