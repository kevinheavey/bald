import BaldDriver
import DriverProductionRootRows

/-! The eager prefix at the types of the output-apply-types translation.
eager_unit_at updates the origin of the parsed file. Its relocation rows
and its decoded tables survive the update. The producing parser, the
assignment of ranks, and the materializer's all-direct branch still need
their own execution proofs. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Bald
open bald_output_apply_types
open CoreLink (Files)
open BaldStage (Inner Parsed Reads Indexed)
open bald_input_origin (Origin)

variable {σ : Type} [Foreign σ] {i : Inner}

abbrev Settings := BaldStage.Settings
abbrev Object (σ : Type) [Foreign σ] := Parsed σ
abbrev Types (i : Inner) (σ : Type) [Foreign σ] := i.types σ

/-- The command returns the ordered direct operands. The parser supplies
the eager object with the rows of relas_for. The origin operation uses
the operand index. It must include any subsequent load-order update
in prepare_population. The direct path must preserve file order. -/
structure Source (σ : Type) [Foreign σ] where
  command : Files → List String → Option (Settings × List String)
  parse : Settings → Nat → String → ByteArray → Option (Object σ)
  origin : Nat → Origin → Origin

def stamp (origin : Nat → Origin → Origin) (n : Nat) (u : Object σ) : Object σ :=
  { u with file := { u.file with origin := origin n u.file.origin } }

def front (i : Inner) (s : Source σ) : Front (Types i σ) where
  command := s.command
  eager x n path b := (s.parse x n path b).map (stamp s.origin n)

abbrev production (s : Source σ) (tail : LinkRoutes.Calls (Types i σ)) :=
  calls (front i s) tail

def asBald (p : Program (Types i σ)) : BaldStage.Program σ :=
  ⟨p.settings,p.files,p.binding,p.live⟩

theorem sameProgram (p : Program (Types i σ)) :
    (asBald p).inner (i := i) = program p := rfl

/-- Both translated symbol lookups return the same outer result, including
a failing index or extended index. No successful decode is needed. -/
theorem stampSymbol (u : Object σ) (origin : Nat → Origin → Origin) (n : Nat)
    (j : Aeneas.Std.Usize) :
    (stamp origin n u).file.sym_shndx j = u.file.sym_shndx j := rfl

/-- In particular sym_shndx in the translated SameSymbol contract uses the
same symbol and extension tables after the write to origin. -/
theorem stampReads {u : Object σ} {b f} (read : Reads u b f) (origin : Nat → Origin → Origin)
    (n : Nat) : Reads (stamp origin n u) b f := by
  refine ⟨⟨read.read,read.bytes,read.sections,read.headers,⟨read.symbols.1,?_⟩,
    read.globals⟩,read.relocations⟩
  intro j a sym row slot
  have h := read.symbols.2 j a sym row slot
  exact ⟨h.spelling,h.sect,h.info,h.other,h.value,h.size⟩

theorem stampIndexed {u : Object σ} {b f look} (indexed : Indexed look u b f)
    (origin : Nat → Origin → Origin) (n : Nat) : Indexed look (stamp origin n u) b f :=
  ⟨indexed.shards,indexed.metas,indexed.groups,indexed.order⟩

variable {s : Source σ} {disk : Files} {args paths : List String} {x : Settings}
  {tail : LinkRoutes.Calls (Types i σ)} {p : Program (Types i σ)}

/-- The pre-bind observation also applies to duplicates. It recovers the
actual local parse at each occurrence, including repeated paths. -/
theorem atObject (cmd : s.command disk args = some (x,paths))
    {os : List (Object σ)}
    (made : LinkRoutes.Ideal.objects (production s tail) disk args = some os) :
    os.length = paths.length ∧ ∀ n (h : n < paths.length), ∃ b u,
      disk.read paths[n] = some b ∧ s.parse x n paths[n] b = some u ∧
      os[n]? = some (stamp s.origin n u) := by
  have first : (front i s).command disk args = some (x,paths) := cmd
  unfold production at made
  rw [objects (front i s) tail first] at made
  obtain ⟨us,batch,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨len,rows⟩ := expand_iff.mp batch
  refine ⟨by erw [List.length_map,len],?_⟩
  intro n h
  obtain ⟨b,v,d,run,row⟩ := rows n h
  change (s.parse x n paths[n] b).map (stamp s.origin n) = some v at run
  obtain ⟨u,parsed,rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨b,u,d,parsed,by erw [List.getElem?_map,row]; rfl⟩

/-- Lift the two local parser obligations to the ordered lists consumed
by binding. The same lookup keys must be used for the whole batch.
This does not equate the acceptance domains of the two ELF readers. -/
theorem reading (cmd : s.command disk args = some (x,paths))
    {os : List (Object σ)} {look : BaldStage.Lookup}
    (made : LinkRoutes.Ideal.objects (production s tail) disk args = some os)
    (localRead : ∀ n (h : n < paths.length) b u f, disk.read paths[n] = some b →
      s.parse x n paths[n] b = some u → Relr.Elf.Objects.readInfoAs 8 1 b = .ok f →
      Reads u b f ∧ Indexed look u b f) :
    ∃ bs, paths.mapM disk.read = some bs ∧
      BaldStage.SameReading os bs ∧ BaldStage.Tabled look os bs := by
  have first : (front i s).command disk args = some (x,paths) := cmd
  unfold production at made
  rw [objects (front i s) tail first] at made
  obtain ⟨us,batch,rfl⟩ := Option.map_eq_some_iff.mp made
  obtain ⟨len,rows⟩ := expand_iff.mp batch
  have each : ∀ r ∈ us, ∀ f, Relr.Elf.Objects.readInfoAs 8 1 r.bytes = .ok f →
      Reads r.object r.bytes f ∧ Indexed look r.object r.bytes f := by
    intro r mem
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atN
    rw [len] at bound
    obtain ⟨b,v,d,run,row⟩ := rows n bound
    change (s.parse x n paths[n] b).map (stamp s.origin n) = some v at run
    obtain ⟨u,parsed,rfl⟩ := Option.map_eq_some_iff.mp run
    cases Option.some.inj (row.symm.trans atN)
    intro f ok
    obtain ⟨read,indexed⟩ := localRead n bound b u f d parsed ok
    exact ⟨stampReads read _ _,stampIndexed indexed _ _⟩
  refine ⟨_,diskBytes batch,?_,?_⟩
  · erw [BaldStage.SameReading,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun r m f h => (each r m f h).1
  · erw [BaldStage.Tabled,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun r m f h => (each r m f h).2

/-- A successful driver selection determines the objects seen by binding.
The disk bytes and the worker call are recovered from the command, even
for repeated paths. No separate parse, origin or row equation is assumed. -/
theorem reached (cmd : s.command disk args = some (x,paths))
    (ok : LinkRoutes.Stage.inputs (production s tail) disk args = some p) :
    (asBald p).settings = x ∧ (asBald p).files.length = paths.length ∧
    ∀ n (h : n < paths.length), ∃ b u,
      disk.read paths[n] = some b ∧ s.parse x n paths[n] b = some u ∧
      (asBald p).files[n]? = some (stamp s.origin n u) := by
  obtain ⟨⟨units,command⟩,made,_⟩ := LinkRoutes.known ok
  have first : (front i s).command disk args = some (x,paths) := cmd
  unfold LinkRoutes.Ideal.command at command
  unfold production at command
  rw [opened (front i s) tail first] at command
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp command
  exact ⟨(congrArg Prod.fst eq).symm,atObject cmd made⟩

#print axioms atObject
#print axioms sameProgram
#print axioms stampSymbol
#print axioms stampReads
#print axioms stampIndexed
#print axioms reading
#print axioms reached
end LinkReference.Equivalence.DriverProductionRoot.Bald
