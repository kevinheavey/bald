import LinkDemand
import LinkObjects

/-! Track x86 SIZE separately for selective repair.
A size field consumes the selected symbol's size, never the capacity
of its slot or the address of a forwarding jump. -/
namespace LinkDemand
open LinkPlan LinkClosure LinkLayout LinkReaders

abbrev SizeSite := LinkObjects.SizeSite

def SizeSite.fileId (s : SizeSite) := s.sectionId / LinkIndex.stride
def SizeSite.code (s : SizeSite) := if s.wide then 33 else 32

def SizeSite.field (s : SizeSite) (l : Layout) (lld : Bool) (size : Nat) : Field :=
  let b := atId l s.sectionId
  let kind := if s.wide then Kind.size64 else if lld then Kind.signed32 else Kind.size32
  ⟨kind,b.file + s.offset,b.address + s.offset,size,s.addend⟩

theorem size_place (s : SizeSite) (l : Layout) (r : Resolve) :
    s.field l false (((r s.key).map LinkResolve.Defn.size).getD 0) = place l r s.site := by
  cases wide : s.wide <;> simp [SizeSite.field,LinkObjects.SizeSite.site,place,targetFor,Kind.isSize,wide]

theorem size_expression (s : SizeSite) (l : Layout) (lld : Bool) (size : Nat) :
    (s.field l lld size).expression = (size : Int) + s.addend := by
  cases s with
  | mk id off key wide a =>
    cases wide <;> cases lld <;> simp [SizeSite.field,Field.expression,Field.base]

/-- Both the signed and unsigned 32-bit range checks and full-width
wrapping use the ordinary field writer, including its section bound. -/
theorem size_writer (s : SizeSite) (l : Layout) (lld : Bool) (size len : Nat) :
    let b := atId l s.sectionId
    let f := s.field l lld size
    LinkRepair.Mir.run f.kind b.file len b.address s.offset size s.addend =
      if f.kind.form.admit ((size : Int) + s.addend) && decide (s.offset + f.width ≤ len)
      then some f.write else none := by
  intro b f
  rw [← size_expression s l lld size]
  exact LinkRepair.writer f.kind (by simp only [f,SizeSite.field]; split <;> simp; split <;> simp)
    b.file len b.address s.offset size s.addend

/-- A five-byte E9 entry for a moved body. Aliases of the same body
share this address. The guard on the whole file protects both fields. -/
structure Jump where
  body : Nat
  entry : Nat
  file : Nat
  deriving DecidableEq

def Jump.fields (q : Jump) : List Field :=
  [⟨.literal,q.file,q.entry,0,0xe9⟩, ⟨.pc32,q.file+1,q.entry+1,q.body,-4⟩]

structure Snapshot where
  source : Source
  layout : Layout
  lld : Bool
  sizes : List SizeSite
  symbolSize : Nat → Nat
  length : Nat
  jumps : List Jump

def Snapshot.jump (j : Snapshot) (body : Nat) :=
  j.jumps.find? fun q => q.body == body

def Snapshot.public (j : Snapshot) (body : Nat) :=
  ((j.jump body).map Jump.entry).getD body

def Snapshot.point (j : Snapshot) (k : Nat) :=
  (address j.source j.layout k).map j.public

def Snapshot.reloc (j : Snapshot) (s : Site) : Field :=
  let b := atId j.layout s.owner
  ⟨s.kind,b.file+s.offset,b.address+s.offset,(s.key.bind j.point).getD 0,s.addend⟩

def Snapshot.field (j : Snapshot) (s : SizeSite) :=
  s.field j.layout j.lld (j.symbolSize s.key)

def Snapshot.fields (j : Snapshot) :=
  (liveSites j.source).map j.reloc ++ (j.sizes.map j.field ++ j.jumps.flatMap Jump.fields)

/-- A forwarding entry is private storage for a single jump. The
virtual layout, like the file layout, must not alias a live write. -/
def Routes (b : Snapshot) : Prop :=
  b.fields.Pairwise (fun f g => f.place + f.width ≤ g.place ∨ g.place + g.width ≤ f.place) ∧
  ∀ q ∈ b.jumps,
    (∀ r ∈ b.jumps, r.entry = q.entry → r = q) ∧
    (∃ s ∈ liveSites b.source, (b.reloc s).place = q.body) ∧
    (∀ s ∈ liveSites b.source, ∀ k ∈ s.key.toList,
      ∀ body ∈ (address b.source b.layout k).toList, q.entry ≠ body)

instance (b : Snapshot) : Decidable (Routes b) := by
  unfold Routes
  infer_instance

theorem direct (j : Snapshot) (none : j.jumps = [])
    (separate : ∀ s ∈ liveSites j.source, s.kind.isSize = false) :
    j.fields = plan j.source j.layout (oracle j.source.input) ++ j.sizes.map j.field := by
  simp only [Snapshot.fields,none,List.flatMap_nil,List.append_nil,plan,liveSites]
  congr 1
  apply List.map_congr_left
  intro s live
  have eq : j.public = id := by funext x; simp [Snapshot.public,Snapshot.jump,none]
  cases key : s.key <;>
    simp [Snapshot.reloc,place,Snapshot.point,eq,key,address,Function.comp_def,
      targetFor,separate s live]

def edit (a b : Snapshot) : Edit := ⟨a.source,a.layout,b.source,b.layout,[]⟩

/-- The flag may conservatively stay set after the final SIZE use goes away. -/
def Tracks (j : Snapshot) (flag : Bool) := ∀ _ ∈ j.sizes, flag = true

/-- A producer either retains a binding in its old section, publishes
a replacement entry for the selected definition, or promotes a name.
No assumption about requests, the final set of users or field values. -/
inductive Origin (a b : Snapshot) (p : Attempt) (promotions : List Nat) (k : Nat) : Prop
  | retained (winner : oracle a.source.input k = oracle b.source.input k)
      (base : ∀ defn, oracle a.source.input k = some defn →
        atId a.layout defn.sectionId = atId b.layout defn.sectionId ∧
        a.jump (target a.layout defn) = b.jump (target b.layout defn))
      (size : a.symbolSize k = b.symbolSize k)
  | published (r : Definition) (row : r ∈ p.defs) (key : r.key = k)
      (old : a.point k = some r.pin.address)
      (body : address b.source b.layout k = some r.placed)
      (now : b.point k = some r.entry.1)
      (lookup : ∀ n, p.previous k = some n → n = a.symbolSize k)
      (size : r.size = b.symbolSize k)
  | promoted (mem : k ∈ promotions)

variable {a b : Snapshot} {p : Attempt} {ps : List Nat} {k : Nat}

theorem Origin.public (h : Origin a b p ps k) :
    Described p ps k (a.point k) (b.point k) := by
  cases h with
  | promoted mem => exact .inl mem
  | published r row key old _ now _ _ => exact .inr (.inr ⟨r,row,key,old,now⟩)
  | retained winner base _ =>
    refine .inr (.inl ?_)
    simp only [Snapshot.point,address,← winner]
    cases resolved : oracle a.source.input k with
    | none => rfl
    | some defn =>
      obtain ⟨same,jump⟩ := base defn resolved
      change some (a.public (target a.layout defn)) = some (b.public (target b.layout defn))
      simp only [Snapshot.public,jump]
      simp [target,same]

open LinkAdoption
variable {d : Index} {c : Env} {o : Objects} {rs : List Round} {t : LinkAdoption.State}

structure SizeInputs (a b : Snapshot) (d : Index) (o : Objects) (p : Attempt)
    (t : LinkAdoption.State) : Prop where
  mode : a.lld = b.lld
  source : ∀ s ∈ b.sizes, s.fileId ∈ o.whole ∨
    (s ∈ a.sizes ∧ atId a.layout s.sectionId = atId b.layout s.sectionId)
  uses : ∀ s ∈ b.sizes, Uses d s.fileId s.key
  symbols : ∀ s ∈ b.sizes, Origin a b p t.promotions s.key
  applied : ∀ s ∈ b.sizes, s.fileId ∈ t.whole → Mir.firstSize p.flag true s.code = false

theorem tracks_next (accepted : Accepted d c o rs p t) (sizes : SizeInputs a b d o p t)
    (tracked : Tracks a p.flag) : Tracks b p.flag := by
  intro s mem
  rcases sizes.source s mem with initial | ⟨old,_⟩
  · have allowed := sizes.applied s mem (grows accepted.ran _ initial)
    cases wide : s.wide <;> simp [Mir.firstSize,SizeSite.code,wide] at allowed <;> exact allowed
  · exact tracked s old

theorem size_coverage (accepted : Accepted d c o rs p t) (sizes : SizeInputs a b d o p t)
    (tracked : Tracks a p.flag) {s : SizeSite} (mem : s ∈ b.sizes) (skip : s.fileId ∉ t.whole) :
    s ∈ a.sizes ∧ b.field s = a.field s := by
  obtain ⟨old,base⟩ := (sizes.source s mem).resolve_left (fun h => skip (grows accepted.ran _ h))
  obtain ⟨unseenKey,noPromo⟩ := unseen accepted (sizes.uses s mem) skip
  have same : a.symbolSize s.key = b.symbolSize s.key := by
    cases sizes.symbols s mem with
    | retained _ _ eq => exact eq
    | promoted h => contradiction
    | published r row key _ _ _ lookup size =>
      have value := (stable accepted.done row (key.symm ▸ unseenKey)).2 (tracked s old)
      rw [key] at value
      exact (lookup _ value).symm.trans size
  exact ⟨old,by simp only [Snapshot.field,SizeSite.field,sizes.mode,base,same]⟩

end LinkDemand
