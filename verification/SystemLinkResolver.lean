import SystemLinkHost
import LinkReferenceDynamicHostIndirectProofs
import LinkReferenceDynamicResolverExecutionProofs

/-! Indirect functions in a planned file. The interpreter runs each resolver from the bytes of the
file, in the loader's order, and the slot of the PLT entry then holds its result. A shared object can
also leave names to the program that opens it. -/
namespace SystemLink
open Std Relr.Dynamic Relr.Dynamic.Runtime
open LinkReference.Dynamic (Resolver.Records Extended.Object Extended.Group Extended.Context Provider.executable)
open LinkReference.Dynamic.Resolver (memoryAfter)
open LinkReference.Dynamic.Resolver.Execution (Report Computed Delayed initial scope)

/-- What the loader's work on this file depends on. The name is the one that the reader found. -/
def Image.object (x : Image) (soname : List Nat) (libraries : List Relr.Dynamic.Source) : Extended.Object :=
  let q := x.open_
  let at_ : HashMap Nat LinkReference.Dynamic.Import := HashMap.ofList q.rows
  ⟨soname,libraries,(at_[·]?),q.required⟩

/-- The record that asks the loader to run a resolver and store its result. -/
def Image.Asks (x : Image) (root : Mixed.Image) (k : Key) (n : Nat) : Prop :=
  Provider.executable root (x.defined k) 1 = true ∧
    ∃ r ∈ Resolver.Records root, r.offset = x.jumpSlot n ∧ r.kind = 37 ∧ r.index = 0 ∧ r.addend = x.defined k

/-- An indirect function that other modules find has its resolver's address and size. -/
def Image.Publishes (x : Image) (root : Mixed.Image) (k : Key) (row : Nat) : Prop :=
  ∃ s ∈ root.raw[row]?, s.info%16 = 10 ∧ s.name = (x.wantedSymbol k).name ∧ s.shndx ≠ 0 ∧
    s.value = x.defined k ∧ root.size row = x.tables.rows[row]!.size ∧ Provider.executable root s.value (root.size row) = true

/-- Whether a relocation with this symbol number can run a resolver. -/
def Image.invokes (x : Image) (row : Nat) : Bool :=
  x.tables.rows[row]!.kind == 10 || match (x.tables.rowOf.toList.find? fun r => r.2 == row).map fun r => x.plan.place r.1 with
    | some (.shared l i) => x.plan.link.source.libraries[l]!.symbols[i]!.kind == 10
    | _ => false

/-- The loader fills plain data before it runs a resolver for a data word, then come this
file's own slots, and the PLT is last. -/
def phase (invokes : HashSet Nat) (r : Relr.Dynamic.Runtime.Record) : Nat :=
  if r.plt then 3 else if r.kind == 37 then 2 else if invokes.contains r.index then 1 else 0

def Image.invoking (x : Image) : HashSet Nat := HashSet.ofList ((List.range x.tables.rows.size).filter x.invokes)

/-- What the reader finds about indirect functions. -/
structure Resolvers (x : Image) (root : Mixed.Image) : Prop where
  slots : ∀ s ∈ x.plan.resolvers.toList.zipIdx, x.Asks root s.1 (x.plan.calls.size+s.2)
  published : ∀ r ∈ x.tables.rowOf.toList, x.owns r.1 = true → x.tables.rows[r.2]!.kind = 10 → x.Publishes root r.1 r.2
  ordered : (Resolver.Records root).Pairwise fun r s => phase x.invoking r ≤ phase x.invoking s

instance (x root k n) : Decidable (Image.Asks x root k n) := by unfold Image.Asks; infer_instance
instance (x root k row) : Decidable (Image.Publishes x root k row) := by unfold Image.Publishes; infer_instance

def resolvers (x : Image) (root : Mixed.Image) : Result (PLift (Resolvers x root)) := do
  let slots ← CoreLink.need _ "unexpected resolver slots"
  let published ← CoreLink.need _ "unexpected indirect functions"
  let set := x.invoking
  let ordered ← CoreLink.need ((Resolver.Records root).Pairwise fun r s => phase set r ≤ phase set s) "a resolver runs before the data that it can read"
  return ⟨slots.down,published.down,ordered.down⟩

/-- A planned file, read again as `root`, whose resolvers have run. `main` says that libc is outside
of the model, and `ctx` has the program that opens a shared object. -/
structure Ran (x : Image) (b : ByteArray) (bias : Nat) (libraries : List Relr.Dynamic.Source) (main : Option Nat)
    (ctx : Extended.Context) (root : Mixed.Image) (fuel : Nat) (sites : List Nat) (cache : Bool) where
  sound : Sound x b
  decoded : Mixed.image ⟨b,bias,some (LinkReference.Dynamic.ascii "<main>")⟩ = .ok root
  resolvers : Resolvers x root
  group : Extended.Group (x.object root.dir.soname libraries) main root initial ctx
  report : Report group fuel sites cache

theorem root_source {src : Relr.Dynamic.Source} {root : Mixed.Image} (read : Mixed.image src = .ok root) : root.src = src := by
  unfold Mixed.image at read
  obtain ⟨_,_,read⟩ := Dir.bound read
  split at read <;> try contradiction
  obtain ⟨_,_,read⟩ := Dir.bound read
  repeat' first | contradiction | split at read
  all_goals exact congrArg Mixed.Image.src (Except.ok.inj read).symm

namespace Ran
variable {x : Image} {b : ByteArray} {bias : Nat} {libraries : List Relr.Dynamic.Source} {main : Option Nat}
  {ctx : Extended.Context} {root : Mixed.Image} {fuel : Nat} {sites : List Nat} {cache : Bool}
  {k : Key} {n row : Nat}

/-- The PLT entry of an indirect function jumps through a slot that holds what its resolver returned. The
resolver started in the state that the earlier ones left, and later calls do not change the word. -/
theorem slot (r : Ran x b bias libraries main ctx root fuel sites cache) (mem : (k,n) ∈ x.plan.resolvers.toList.zipIdx) :
    let m := x.plan.calls.size+n
    (∃ v, Facts x b v ∧ ∃ p ∈ v.offset b (x.stub m) x.machine.stubSize,
      (b.extract p (p+x.machine.stubSize)).data = (Plt.entry x.plt x.machine (x.stub m) (x.jumpSlot m) ((x.plan.calls[m]?).any x.plan.distant)).data) ∧
    ∃ a, Computed r.report.startup ⟨bias+x.jumpSlot m,(bias+x.defined k)%2^64,0⟩ a ∧
      Relr.Store.read r.report.demands.last.mem (bias+x.jumpSlot m) 8 = Relr.Dynamic.Runtime.word a := by
  intro m
  constructor
  · obtain ⟨v,_,h⟩ := r.sound
    have lt := List.snd_lt_of_mem_zipIdx mem
    exact ⟨v,h,(h.stubs m (List.mem_range.mpr (by simp at lt; omega))).2⟩
  · obtain ⟨_,c,hc,site,kind,index,pc⟩ := r.resolvers.slots (k,n) mem
    obtain ⟨a,_,ran,stored⟩ := LinkReference.Dynamic.Resolver.Execution.irelativeSlot r.report (List.mem_cons_self ..) hc kind index
    have bias_ : root.src.bias = bias := by rw [root_source r.decoded]
    rw [bias_,site,pc] at ran
    rw [bias_,site] at stored
    exact ⟨a,ran,stored⟩

/-- Whatever the resolvers return, the slot holds the result of this file's own one after any calls. -/
theorem any (r : Ran x b bias libraries main ctx root fuel sites cache) (mem : (k,n) ∈ x.plan.resolvers.toList.zipIdx)
    (answer : Ifunc.Returns) :
    let site := bias+x.jumpSlot (x.plan.calls.size+n)
    ∃ g : Extended.Group (x.object root.dir.soname libraries) main root answer ctx, g.libs = r.group.libs ∧
      ∀ calls, Relr.Store.read (memoryAfter g calls) site 8 = Relr.Dynamic.Runtime.word (answer site ((bias+x.defined k)%2^64)) := by
  obtain ⟨g,same⟩ := LinkReference.Dynamic.Extended.forAnswers r.group answer
  obtain ⟨_,c,hc,site,kind,index,pc⟩ := r.resolvers.slots (k,n) mem
  have stored := (LinkReference.Dynamic.Resolver.irelative g (List.mem_cons_self ..) hc kind index).2
  have bias_ : root.src.bias = bias := by rw [root_source r.decoded]
  rw [bias_,site,pc] at stored
  exact ⟨g,same,stored⟩

/-- Other modules find an indirect function that the file publishes, with its resolver and size. -/
theorem published (r : Ran x b bias libraries main ctx root fuel sites cache) (at_ : x.tables.rowOf[k]? = some row)
    (own : x.owns k = true) (kind : x.tables.rows[row]!.kind = 10) : x.Publishes root k row :=
  r.resolvers.published (k,row) (by simpa using at_) own kind

/-- No resolver runs before the file's plain data has been relocated. -/
theorem ordered (r : Ran x b bias libraries main ctx root fuel sites cache) :
    (Resolver.Records root).Pairwise fun p q => phase x.invoking p ≤ phase x.invoking q :=
  r.resolvers.ordered

/-- A word for an indirect function of a library or of the program that opened the file. Unless it waits
for its first call, it holds what that function's resolver returned. If it waits, `Delayed` says the same about
the first call, in the state at that time. -/
theorem named (r : Ran x b bias libraries main ctx root fuel sites cache) {c : Relr.Dynamic.Runtime.Record}
    (hc : c ∈ Resolver.Records root) (app : LinkReference.Dynamic.Extended.application (x.object root.dir.soname libraries) main root c ctx = true)
    {ref d : Relr.Dynamic.Runtime.Entry} (kind : c.kind = 1 ∨ c.kind = 6 ∨ c.kind = 7)
    (index : atIndex root c.index = some ref) (global : ref.sym.bindLocal = false) (vis : ref.sym.visibility = 0)
    (found : choose false (entries (scope r.group)) ref.sym = .ok (some d)) (ty : d.raw.info%16 = 10) :
    let site := root.src.bias+c.offset
    let addend := if c.kind == 7 then 0 else c.addend
    Selected ((entries (scope r.group)).map Relr.Dynamic.Runtime.Entry.sym) ref.sym d.sym ∧
    if delay (LinkReference.Dynamic.Extended.config initial) root c then Delayed r.report site d.sym.addr (stub root c)
    else ∃ v, Computed r.report.startup ⟨site,d.sym.addr,addend⟩ v ∧
      Relr.Store.read r.report.demands.last.mem site 8 = Relr.Dynamic.Runtime.word (v+addend) :=
  (LinkReference.Dynamic.Resolver.Execution.namedSlot r.report (List.mem_cons_self ..) hc app kind index global vis found ty).2

end Ran

/-- Read a planned file with its libraries and run the resolvers, first those of the startup and
then those of the first calls at these sites. -/
def ran (x : Image) (b : ByteArray) (bias : Nat) (libraries : List Relr.Dynamic.Source) (libc : Bool) (fuel : Nat) (sites : List Nat) (cache : Bool) :
    Result (Σ root, Ran x b bias libraries (if libc then some 0 else none) {} root fuel sites cache) := do
  let sound ← x.audit b
  match read : Mixed.image ⟨b,bias,some (LinkReference.Dynamic.ascii "<main>")⟩ with
  | .error e => throw e
  | .ok root =>
    let checked ← resolvers x root
    let g ← LinkReference.Dynamic.Extended.group (x.object root.dir.soname libraries) _ root initial
    return ⟨root,sound.down,read,checked.down,g,← LinkReference.Dynamic.Resolver.Execution.check g fuel sites cache⟩

/-- A planned shared object in the scope of the program that opens it. Any of them can have
indirect functions. -/
structure OpenedIndirect (x : Image) (b : ByteArray) (bias : Nat) (libraries : List Relr.Dynamic.Source)
    (exe : Option ByteArray) (root : Mixed.Image) where
  sound : Sound x b
  decoded : Mixed.image ⟨b,bias,some (LinkReference.Dynamic.ascii "<main>")⟩ = .ok root
  resolvers : Resolvers x root
  scope : LinkReference.Dynamic.Host.Indirect.Scoped x.open_ (x.object root.dir.soname libraries) root exe initial

def openedIndirect (x : Image) (b : ByteArray) (bias : Nat) (libraries : List Relr.Dynamic.Source) (exe : Option ByteArray) :
    Result (Σ root, OpenedIndirect x b bias libraries exe root) := do
  CoreLink.require x.plan.shared "expected a shared object"
  let sound ← x.audit b
  match read : Mixed.image ⟨b,bias,some (LinkReference.Dynamic.ascii "<main>")⟩ with
  | .error e => throw e
  | .ok root =>
    let checked ← resolvers x root
    return ⟨root,sound.down,read,checked.down,← LinkReference.Dynamic.Host.Indirect.openIn _ _ root exe _⟩

/-- Run the resolvers of a shared object in the scope of the program that opens it. -/
def OpenedIndirect.ran {x : Image} {b : ByteArray} {bias : Nat} {libraries : List Relr.Dynamic.Source} {exe : Option ByteArray} {root : Mixed.Image}
    (o : OpenedIndirect x b bias libraries exe root) (fuel : Nat) (sites : List Nat) (cache : Bool) :
    Result (Ran x b bias libraries none (LinkReference.Dynamic.Host.Indirect.context exe o.scope.hosts) root fuel sites cache) := do
  return ⟨o.sound,o.decoded,o.resolvers,o.scope.group,← LinkReference.Dynamic.Resolver.Execution.check o.scope.group fuel sites cache⟩

/-- `Opened.binding` for such files. The word holds the address of the definition, or for an
indirect function what its resolver returns, whatever that is. -/
theorem OpenedIndirect.binding {x : Image} {b exe : ByteArray} {bias : Nat} {libraries : List Relr.Dynamic.Source} {root : Mixed.Image}
    (o : OpenedIndirect x b bias libraries (some exe) root) (answer : Ifunc.Returns)
    {row : Nat} {i : LinkReference.Dynamic.Import} (asks : (row,i) ∈ x.open_.rows) (strong : x.open_.required i = true) :
    ∃ s : LinkReference.Dynamic.Host.Indirect.Scoped x.open_ (x.object root.dir.soname libraries) root (some exe) answer,
      s.hosts = o.scope.hosts ∧ s.group.libs = o.scope.group.libs ∧
      let all := s.hosts ++ root::s.group.libs
      ∃ e d, atIndex root row = some e ∧ e.sym.name = i.name ∧ d ∈ entries all ∧
        LinkReference.Dynamic.Host.Kind x.open_ row i (LinkReference.Dynamic.Host.Indirect.functionType d.raw) ∧
        (∃ h ∈ s.hosts, d.sym.owner = h.dir.soname) ∧ Selected ((entries all).map Relr.Dynamic.Runtime.Entry.sym) e.sym d.sym ∧
        (∃ r ∈ Resolver.Records root, r.index = row) ∧
        ∀ r ∈ Resolver.Records root, r.index = row → PhysicalRecord root r ∧
          ∀ calls, Relr.Store.read (memoryAfter s.group calls) (root.src.bias+r.offset) 8 =
            Relr.Dynamic.Runtime.word (Relr.Dynamic.Runtime.result (LinkReference.Dynamic.Extended.config answer) root r d calls) := by
  obtain ⟨s,hosts,libs⟩ := o.scope.forAnswers answer
  exact ⟨s,hosts,libs,s.binding asks strong⟩

end SystemLink
