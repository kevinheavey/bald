import DriverStartArrayPair
import DriverImageStartupBounds
import DriverScopeJoinMeaning
import DriverProductionObserveCalls

/-! Startup on the stripped two-object command. Use only the selected
inputs from PC. In particular neither the bases, the startup address nor
the bytes come from the reference writer. -/
namespace LinkReference.Equivalence.DriverImageStartup
open SystemLink.Meaning DriverPositiveExample
open DriverProductionObserve (Sites Output)
open LinkRoutes (Types Calls)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The six input contributions after growth, including both empty BSS
sections. Check normalized names so legacy and priority arrays count too. -/
private def ordinary (p : Selection) : Bool :=
  Case.arrays.all fun t => (List.range p.atoms.size).all fun i =>
    SystemLink.outputName p.atoms[i]!.data.name != "." ++ t.1

private theorem inputs : ordinary (PC.program.grown []) = true := by
  kernel_rfl

/-- Observations of the assigned layout. The name index and the optional
RELA section ID must refer to real rows. A permutation of the three GNU
hosts suffices, with no constraint on storage order or their addresses. -/
structure Hosts (a : Assignment) where
  rows : List (String × Host)
  names : (rows.map Prod.fst).Perm [".text",".data",".bss"]
  indexed : ∀ n s, a.byName n = some s → (n,s) ∈ rows
  rela : ∀ s, a.ifunc.join = some s → (".rela.iplt",s) ∈ rows

theorem Hosts.absent {a : Assignment} (h : Hosts a) :
    a.ifunc.join = none ∧ ∀ t ∈ Case.arrays, a.byName ("." ++ t.1) = none := by
  have known {n s} (m : (n,s) ∈ h.rows) : n ∈ [".text",".data",".bss"] :=
    h.names.subset (List.mem_map_of_mem (f := Prod.fst) m)
  constructor
  · cases e : a.ifunc.join with
    | none => rfl
    | some s => exact absurd (known (h.rela s e)) (by decide)
  · intro t mem
    cases e : a.byName ("." ++ t.1) with
    | none => rfl
    | some s =>
      have bad := known (h.indexed _ s e)
      simp only [Case.arrays,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> exact absurd bad (by decide)

/-- Only requested linker names need be present. Each present value is
the corresponding section_value return, independently of the other. -/
structure Assigned (a : Assignment) (w : SystemLink.Meaning.Places) : Prop where
  start : ∀ t ∈ Case.arrays, ∀ v, w.edge[s!"__{t.1}_start"]? = some v →
    v = (a.array ("." ++ t.1)).1
  stop : ∀ t ∈ Case.arrays, ∀ v, w.edge[s!"__{t.1}_end"]? = some v →
    v = (a.array ("." ++ t.1)).2
  range : w.startup = a.iplt
  room : a.dot ≤ 2^64 - 8

variable {a : Assignment} {w : SystemLink.Meaning.Places}

/-- Only globals owned by the linker request a boundary value. The
pilot has no such request, independently of the native value function.
This discharges both edge projections and the empty edge list used by
the contents proof without installing synthetic symbols. -/
def requests (p : Selection) : List String :=
  p.link.source.globals.toList.filterMap fun g => match g.owner with
    | .layout _ => some g.name
    | _ => none

private theorem noRequests : requests PC.program = [] := by kernel_rfl

theorem sparse (value : String → Nat)
    (edges : w.edge = .ofList ((requests PC.program).map fun n => (n,value n)))
    (range : w.startup = a.iplt) (room : a.dot ≤ 2^64 - 8) :
    Assigned a w ∧ w.edge.toList = [] := by
  rw [noRequests,List.map_nil,Std.HashMap.ofList_nil] at edges
  have absent (n : String) : w.edge[n]? = none := by
    rw [edges]
    exact Std.HashMap.getElem?_emptyWithCapacity
  refine ⟨⟨?_,?_,range,room⟩,by simp [edges]⟩
  all_goals intro t _ v found; rw [absent] at found; contradiction

theorem empty (h : Hosts a) (p : Assigned a w) :
    ∃ k, w.startup = some (k,k) ∧ k % 8 = 0 ∧ a.dot ≤ k ∧ k < a.dot + 8 := by
  rw [p.range]
  exact Assignment.startup h.absent.1 p.room

theorem arrays (h : Hosts a) (p : Assigned a w) (f : File) :
    StaticNoDynamic.EmptyArrays ⟨PC.program.grown [],w,f⟩ := by
  constructor
  · intro t mem i lt name
    have all := inputs
    simp only [ordinary,List.all_eq_true,List.mem_range,bne_iff_ne] at all
    exact False.elim (all t mem i lt name)
  · intro t mem x y first last
    have eq := (a.array_eq_iff ("." ++ t.1)).mpr (by simp [h.absent.2 t mem])
    exact (p.start t mem x first).trans (eq.trans (p.stop t mem y last).symm)

theorem noInputs (w : SystemLink.Meaning.Places) (f : File) (t) (mem : t ∈ Case.arrays) :
    DriverCtorOrder.inputs ⟨PC.program.grown [],w,f⟩ t.1 = [] := by
  unfold DriverCtorOrder.inputs
  rw [List.filter_eq_nil_iff]
  intro i hi
  have all := inputs
  simp only [ordinary,List.all_eq_true,List.mem_range,bne_iff_ne] at all
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact fun e => all t mem i (List.mem_range.mp hi) e.2

/-- Compare the actual assigned interval with the ordered input list.
Neither a generated pointer nor a failed mapped read (a none element)
can occur in the list of emitted words. -/
def Words (a : Assignment) (z : Case) : Prop :=
  ∀ t ∈ Case.arrays,
    let r := a.array ("." ++ t.1)
    DriverStartArrayPair.ordered z t.1 = [] ∧
    DriverStartArrayPair.pointers z r.1 ((r.2-r.1)/8) = []

theorem words (h : Hosts a) (w : SystemLink.Meaning.Places) (f : File) :
    Words a ⟨PC.program.grown [],w,f⟩ := by
  intro t mem
  let z : Case := ⟨PC.program.grown [],w,f⟩
  have none_ : DriverCtorOrder.inputs z t.1 = [] := noInputs w f t mem
  constructor
  · change DriverStartArrayPair.ordered z t.1 = []
    rw [DriverStartArrayPair.ordered,none_,List.mergeSort_nil]
  · simp [DriverStartArrayPair.pointers,Assignment.array,h.absent.2 t mem]

/-- The successful read consumes no startup records or lazy-binding
words. The constructor check runs on exactly that file. -/
theorem opened {b : ByteArray} {f : File} (h : Hosts a) (p : Assigned a w)
    (read : File.open b w.startup = .ok f) :
    f.bytes = b ∧ f.view.entries = [] ∧ f.view.writes b = [] ∧
    (⟨PC.program.grown [],w,f⟩ : Case).startsAndStops = true := by
  obtain ⟨k,range,_⟩ := empty h p
  rw [range] at read
  obtain ⟨_,tags,_,rows⟩ := StaticNoDynamic.startup read
  have nil := rows rfl
  refine ⟨?_,nil,?_,StaticNoDynamic.constructors tags (arrays h p f)⟩
  · unfold File.open at read
    split at read <;> cases read
    rfl
  · rw [SystemLink.View.writes,SystemLink.View.eager,tags,nil]
    rfl

variable {T : Types} {ε G P R D L : Type} {r : Sites T ε G P R D L}
  {c : Calls T} {x us} {prep : DriverProductionObserve.Prepared c x us} {v : R} {d : D}

/-- An inhabited open on the actual writer result, before layout and
contents have been proved. In particular there are no startup words to
decode from the buffer and no startup writes to any of its loads. -/
theorem writerStartup (o : Output r prep v d) (assignment : T.Addresses → Assignment)
    (places : T.Addresses → SystemLink.Meaning.Places)
    (hosts : Hosts (assignment (r.addresses o.native)))
    (placed : Assigned (assignment (r.addresses o.native)) (places (r.addresses o.native)))
    (headers : DriverOpenStatic.Headers o.jobs.image) :
    let w := places o.plan.addresses
    r.checked d = .ok o.jobs.image ∧
    ∃ k f, w.startup = some (k,k) ∧ File.open o.jobs.image w.startup = .ok f ∧
      f.bytes = o.jobs.image ∧ f.view.entries = [] ∧ f.view.writes o.jobs.image = [] ∧
      Words (assignment o.plan.addresses) ⟨PC.program.grown [],w,f⟩ ∧
      (⟨PC.program.grown [],w,f⟩ : Case).startsAndStops = true := by
  rw [o.addresses] at hosts placed
  obtain ⟨k,range,_⟩ := empty hosts placed
  obtain ⟨f,read,_⟩ := headers.opened k
  rw [← range] at read
  obtain ⟨bytes,rows,writes,ok⟩ := opened hosts placed read
  exact ⟨o.result,k,f,range,read,bytes,rows,writes,words hosts _ _,ok⟩

/-- Project the final assignment and the witness from the same address
object consumed by the writer. The other Image obligations remain local. -/
theorem writer (o : Output r prep v d) (assignment : T.Addresses → Assignment)
    (places : T.Addresses → SystemLink.Meaning.Places)
    (hosts : Hosts (assignment (r.addresses o.native)))
    (placed : Assigned (assignment (r.addresses o.native)) (places (r.addresses o.native)))
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (kind : Relr.Elf.number o.jobs.image 16 2 = 2)
    (interp : DriverNoInterpreter.NoInterp o.jobs.image)
    (count : (places o.plan.addresses).count = 0)
    (bare : DriverTraceOwes.noHeader o.jobs.image = true)
    (rest : ∀ f, File.open o.jobs.image (places o.plan.addresses).startup = .ok f →
      let z : Case := ⟨PC.program.grown [],places o.plan.addresses,f⟩
      DriverOwesJoin.Layout z ∧ DriverOwesJoin.Contents z) :
    r.checked d = .ok o.jobs.image ∧ Nonempty (DriverScopeJoin.Image o.jobs.image) := by
  rw [o.addresses] at hosts placed
  obtain ⟨k,range,_⟩ := empty hosts placed
  refine ⟨o.result,⟨⟨[],places o.plan.addresses,k,rfl,range,headers,kind,interp,count,bare,?_⟩⟩⟩
  intro f read
  exact ⟨(rest f read).1,(rest f read).2,(opened hosts placed read).2.2.2⟩

#print axioms sparse
#print axioms writerStartup
#print axioms writer
end LinkReference.Equivalence.DriverImageStartup
