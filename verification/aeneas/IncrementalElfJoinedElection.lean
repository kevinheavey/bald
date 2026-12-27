import IncrementalElfLeads
import IncrementalElfRetainedTargets

/-! Join the owner and liveness projections for ordinary no-GC calls to
promoted functions. The promotion slice and work batch use the same slot
for a winning definition. The current command row can be elsewhere.
Both reference visitors see exactly the same section and string table. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
open ChangedNames (Full Moved Touched)
open IncrementalElfLeads (Output)
namespace IncrementalElfJoined

structure Data where
  tables : IncrementalElfRetained.Tables
  scan : Scan
  commandSlot : Nat → Nat
  spelling : IncrementalElfNames.File → Nat → Spelling
  sectionAt : Site → Section
  address : Nat → Nat → Option Std.U64
  out : Output

def Data.strings (d : Data) : Strings := fun f i => d.spelling f i.val

def Data.walker (d : Data) (u : Site) : IncrementalElfRetained.Scan :=
  let a := d.sectionAt u
  ⟨a.index,a.relas,a.symbols,d.spelling u.1⟩

def Data.live (d : Data) (k i : Nat) := ∃ a, d.address k i = some a

/-- Keep the strong rows, including repetitions. The symbol comes from
the actual candidate at this slot, never from the full link's answer. -/
def Data.defs (d : Data) (n : Spelling) : IncrementalElfRetained.Definitions :=
  let rs := strong (d.scan.candidates n)
  ⟨rs.map fun r => d.scan.slot r.file,
    fun k => (rs.find? fun r => (d.scan.slot r.file).val == k).map fun r => (r.symbol.sec,r.symbol.value),
    d.commandSlot⟩

def Data.patch (d : Data) (jobs : List IncrementalElfNames.File) : Patch :=
  ⟨(· ∈ jobs),IncrementalElfRetained.Retained d.tables d.live,fun _ _ => none⟩

/-- A strong candidate is checked against the input header and the
physical base of the work section. The addition must not wrap. -/
def Placed (d : Data) (k : Std.Usize) (r : Row) : Prop :=
  ∃ u a, d.tables.current[d.commandSlot k.val]? = some u ∧ u.source = .work k.val ∧
    u.file = r.file ∧ r.symbol.sec.val ∈ u.eligible ∧
    d.address k.val r.symbol.sec.val = some a ∧
    (d.out.current.address r).val = a.val + r.symbol.value.val

variable {d : Data} {old new : Image} {jobs : List IncrementalElfNames.File} {c : Cmd}

/-- The two folds agree on file, section and offset even when the weak
rows preceded the winner and the work order differs from command order. -/
theorem election (idx : IncrementalElfRetained.Indexed d.tables)
    (scan : CheckedScan d.scan old new jobs) (rule : Ordinary c d.scan.files)
    (full : Full c new) {n k} (answer : (n,k) ∈ d.scan.answers)
    (placed : ∀ r ∈ strong (d.scan.candidates n), Placed d k r) :
    IncrementalElfRetained.Selected d.tables (d.defs n) ∧
    new.means n = IncrementalElfRetained.meaning d.tables (d.defs n) := by
  obtain ⟨r,one,slot⟩ := accepted.mp (scan.ran n k answer)
  obtain ⟨u,a,get,src,file,mem,_⟩ := placed r (by simp [one])
  have batch := idx u (List.mem_of_getElem? get)
  rw [src] at batch
  have unique : strong (rows d.scan.files (new.said n)) = [r] := by
    have perm := scan.inventory n k answer
    rw [reused scan.work] at perm
    have h : (strong (rows d.scan.files (new.said n))).Perm (strong (d.scan.candidates n)) :=
      perm.symm.filter _
    rw [one] at h
    exact List.perm_singleton.mp h
  have defs : d.defs n = ⟨[k],fun j => if k.val = j then some (r.symbol.sec,r.symbol.value) else none,
      d.commandSlot⟩ := by
    simp only [Data.defs,one,List.map_cons,List.map_nil,slot]
    congr 1
    funext j
    by_cases h : k.val = j
    · subst j; simp [List.find?,slot]
    · simp [List.find?,slot,h,beq_eq_false_iff_ne.mpr h]
  rw [defs]
  constructor
  · exact ⟨k,u,r.symbol.sec,r.symbol.value,by rw [CopyOwners.owner_exact]; rfl,get,src,by simp,mem⟩
  · rw [full.binds,rule,resolve,unique]
    change d.tables.batch[k.val]? = some u.toObject at batch
    have win : CopyOwners.fullLink (IncrementalElfRetained.strong (d.defs n)) .undef none = some (some k) := by rw [defs]; rfl
    rw [defs] at win
    simp [IncrementalElfRetained.meaning,win,batch,file,Row.place]

/-- Conditions on the input rows and on the emitted callback transcript.
Every global callback in this fragment requests a promotion. -/
structure Reads (d : Data) (new : Image) : Prop where
  index : ∀ u, IncrementalElfRetained.Active d.tables u → (d.sectionAt u).index.val = u.2
  localRef : ∀ u, IncrementalElfRetained.Active d.tables u → ∀ i, (new.input u.1).own u.2 i →
    i = u.2 ∨ ∃ j, .Section j ∈ IncrementalElfRetained.refs (d.walker u) ∧ j.val = i
  relocation : ∀ u, IncrementalElfRetained.Active d.tables u → ∀ n, (new.input u.1).uses u.2 n →
    Refers d.strings u (d.sectionAt u) n
  localSlot : ∀ r ∈ d.tables.current, ∀ i ∈ r.eligible, ∀ j,
    .Section j ∈ IncrementalElfRetained.refs (d.walker (r.file,i)) → j.val ∈ r.eligible
  ask : ∀ u, IncrementalElfRetained.Active d.tables u → ∀ j,
    .Name j ∈ IncrementalElfRetained.refs (d.walker u) → d.strings u.1 j ∈ d.scan.answers.map Prod.fst
  placed : ∀ n k, (n,k) ∈ d.scan.answers → ∀ r ∈ strong (d.scan.candidates n), Placed d k r

theorem heard {u n} (h : Refers d.strings u (d.sectionAt u) n) :
    ∃ j, .Name j ∈ IncrementalElfRetained.refs (d.walker u) ∧ d.strings u.1 j = n := by
  obtain ⟨_,row,mem,sym,atRow,global,rfl⟩ := h
  refine ⟨_,List.mem_flatMap.mpr ⟨row,mem,?_⟩,rfl⟩
  simp [Data.walker,SectionTargets.targets,atRow,global]

def references (idx : IncrementalElfRetained.Indexed d.tables)
    (scan : CheckedScan d.scan old new jobs) (rule : Ordinary c d.scan.files)
    (full : Full c new) (h : Reads d new) : IncrementalElfRetained.References d.tables new where
  defs := d.defs
  scan := d.walker
  read u active := ⟨h.index u active,h.localRef u active,fun n use => heard (h.relocation u active n use)⟩
  binding u active n use := by
    obtain ⟨j,mem,rfl⟩ := heard (h.relocation u active n use)
    obtain ⟨⟨_,k⟩,answer,eq⟩ := List.mem_map.mp (h.ask u active j mem)
    simp only at eq
    rw [← eq]
    exact (election idx scan rule full answer (h.placed _ k answer)).2
  valid r mem i inside := by
    refine ⟨_,IncrementalElfRetained.walked _,?_⟩
    intro x hx
    cases x with
    | Section j => exact h.localSlot r mem i inside j hx
    | Name j =>
      have active : IncrementalElfRetained.Active d.tables (r.file,i) := ⟨r,mem,rfl,inside⟩
      obtain ⟨⟨n,k⟩,answer,eq⟩ := List.mem_map.mp (h.ask _ active j hx)
      change n = _ at eq
      subst n
      exact (election idx scan rule full answer (h.placed _ k answer)).1

#print axioms election
#print axioms heard
#print axioms references
end IncrementalElfJoined
