import DriverImageStartup
import DriverImageRoutines

/-! Stripped ld.bfd caller and provider. Count output rows before omitting
empty sections. Coverage includes the two zero-length BSS contributions. -/
namespace LinkReference.Equivalence.DriverPairStartup
open SystemLink.Meaning DriverPositiveExample DriverImageStartup
open DriverProductionObserve (Native Output)
open DriverProductionRoot (Front)
open DriverScopeJoin (Execution Caller)
open DriverFreshExits (argv)
open LinkRoutes (Types Calls)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def names (p : Selection) : List String :=
  p.atoms.toList.map fun x => SystemLink.outputName x.data.name

theorem selected {extra} (allowed : PC.program.allows extra = true) :
    names (PC.program.grown extra) =
      [".text",".data",".bss",".text",".data",".bss"] := by
  rw [(DriverNoGrowPair.selection.unique {} extra).mp allowed,
    (DriverNoGrowPair.unchanged {}).2.1]
  kernel_rfl

/-- Coverage is one-way. No hypothesis excludes generated rows, duplicate
names, nonempty constructors or a RELA section by name. -/
structure Rows (p : Selection) (a : Assignment) where
  rows : List (String × Host)
  capacity : rows.length ≤ 3
  covers : ∀ n ∈ names p, n ∈ rows.map Prod.fst
  indexed : ∀ n s, a.byName n = some s → (n,s) ∈ rows
  rela : ∀ s, a.ifunc.join = some s → (".rela.iplt",s) ∈ rows

private theorem full {xs ys : List String} (once : xs.Nodup)
    (covers : xs ⊆ ys) (capacity : ys.length ≤ xs.length) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using capacity)
    rw [empty]
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp once
    have present : x ∈ ys := covers (by simp)
    refine (List.perm_cons_erase present).trans (.cons x (ih distinct ?_ ?_))
    · intro n mem
      have ne : n ≠ x := fun eq => fresh (eq ▸ mem)
      exact (List.mem_erase_of_ne ne).mpr (covers (List.mem_cons_of_mem _ mem))
    · rw [List.length_erase_of_mem present]
      simp only [List.length_cons] at capacity
      omega

variable {a : Assignment}

def Rows.hosts {extra} (h : Rows (PC.program.grown extra) a)
    (allowed : PC.program.allows extra = true) : Hosts a := by
  refine ⟨h.rows,?_,h.indexed,h.rela⟩
  refine full (by decide) ?_ ?_
  · intro n mem
    apply h.covers
    rw [selected allowed]
    exact List.mem_append_left [".text",".data",".bss"] mem
  · rw [List.length_map]
    exact h.capacity

/-- Recover the room needed by the startup proof from successful checked
alignment. The endpoint values themselves need not be supplied. -/
theorem room (h : Hosts a) (success : a.iplt.isSome = true) :
    a.dot ≤ 2^64 - 8 := by
  simp only [Assignment.iplt,h.absent.1,Option.map_none,Option.getD_none,ite_true] at success
  split at success
  · omega
  · contradiction

def Endpoints (a : Assignment) : Prop :=
  ∀ t ∈ Case.arrays,
    let n := "." ++ t.1
    a.array n = (a.fallback n,a.fallback n)

theorem endpoints (h : Hosts a) : Endpoints a := by
  intro t mem
  simp only [Assignment.array,h.absent.2 t mem]

structure Opened (a : Assignment) (b : ByteArray) (w : SystemLink.Meaning.Places)
    (f : File) : Prop where
  read : File.open b w.startup = .ok f
  bytes : f.bytes = b
  entries : f.view.entries = []
  writes : f.view.writes b = []
  bounds : Endpoints a
  words : Words a ⟨PC.program.grown [],w,f⟩
  constructors : (Case.mk (PC.program.grown []) w f).startsAndStops = true
  parts : ∀ s, DriverNoRoutines.routineName s = true →
    (Case.mk (PC.program.grown []) w f).parts (·.name == s) = some []
  routines : (Case.mk (PC.program.grown []) w f).routines = true
  edges : (Case.mk (PC.program.grown []) w f).edges = true

/-- The obligations still needed on the one file returned by the reader. -/
def Remaining (c : Case) : Prop :=
  DriverOwesJoin.Layout c ∧ c.sections = true ∧ c.slots = true ∧
    c.featured = true ∧ c.resolvers = true ∧ c.guarded = true

variable {T : Types} {ε G P R D L : Type} {n : Native T ε G P R D L}
  {u : Caller n} {front : Front T} {t : Calls T} {fs : CoreLink.Files} {v : R} {d : D}

/-- Use the final round's slots and frames for both projections. The
sparse edge projection uses only names requested by the selection.
A successful reader result is produced before asking for any remaining
condition of the image. -/
theorem joined (disk : DriverScopeDisk.Reads fs .caller) (exec : Execution u front t fs)
    (bound : n.bind exec.pop = .ok v) (diag : n.diagnose exec.pop v = .ok d)
    (o : Output n exec.prep v d)
    (m : Meanings (DriverProductionRoot.Program T) T.Slots (T.Sections × T.Addresses))
    (assignment : T.Addresses → Assignment)
    (rows : Rows (PC.program.grown []) (assignment (n.addresses o.native)))
    (value : String → Nat)
    (edges : (m.places o.plan.slots (t.sections (n.frames o.native),n.addresses o.native)).edge =
      .ofList ((requests PC.program).map fun s => (s,value s)))
    (range : (m.places o.plan.slots (t.sections (n.frames o.native),n.addresses o.native)).startup =
      (assignment (n.addresses o.native)).iplt)
    (success : (assignment (n.addresses o.native)).iplt.isSome = true)
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    let w := m.places o.plan.slots (t.sections o.plan.frames,o.plan.addresses)
    AsksSystemFor DriverGnuDomain.inv fs argv PC.program ∧
    u.run fs argv = .ok o.jobs.image ∧ n.checked d = .ok o.jobs.image ∧
    ∃ k f, w.startup = some (k,k) ∧
      Opened (assignment o.plan.addresses) o.jobs.image w f ∧
      (Relr.Elf.number o.jobs.image 16 2 = 2 → DriverNoInterpreter.NoInterp o.jobs.image →
        w.count = 0 → DriverTraceOwes.noHeader o.jobs.image = true →
        Remaining ⟨PC.program.grown [],w,f⟩ → Shows PC.program o.jobs.image) := by
  let places := fun addr => m.places o.plan.slots (t.sections o.plan.frames,addr)
  have hosts := rows.hosts rfl
  rw [o.frames] at edges range
  obtain ⟨placed,nil⟩ := sparse value edges range (room hosts success)
  obtain ⟨ask,run,same,routines⟩ :=
    DriverImageRoutines.written disk exec bound diag o m (extra := []) rfl headers
  rw [same] at routines
  obtain ⟨checked,k,f,start,read,bytes,entries,writes,words,ctors⟩ :=
    writerStartup o assignment places hosts placed headers
  obtain ⟨parts,right⟩ := routines f read
  have ends := endpoints hosts
  rw [o.addresses] at ends nil
  have clean : (Case.mk (PC.program.grown []) (places o.plan.addresses) f).edges = true := by
    unfold Case.edges
    change (places o.plan.addresses).edge.toList.all _ = true
    rw [show (places o.plan.addresses).edge.toList = [] from nil]
    rfl
  refine ⟨ask,run,checked,k,f,start,⟨read,bytes,entries,writes,ends,words,ctors,parts,right,clean⟩,?_⟩
  intro kind interp count bare rest
  obtain ⟨layout,sections,slots,featured,resolvers,guarded⟩ := rest
  have result := writer o assignment places hosts placed headers kind interp count bare (by
    intro g opened
    cases Except.ok.inj (read.symm.trans opened)
    exact ⟨layout,sections,right,clean,slots,featured,resolvers,guarded⟩)
  obtain ⟨image⟩ := result.2
  exact image.shows

#print axioms selected
#print axioms joined
end LinkReference.Equivalence.DriverPairStartup
