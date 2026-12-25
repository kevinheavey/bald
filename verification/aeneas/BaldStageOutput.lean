import BaldStageLayout

/-! Stages 87 to 89: the contents of the file. Each stage writes its own
zones of one buffer. What it claims has to hold for every later buffer
that has the same bytes in these zones, so the stages do not depend on
what the others write. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Relr.Elf (number)
variable {σ : Type} [Foreign σ]

/-- The buffers have the same bytes in this zone. -/
def Keeps (zone : Nat → Prop) (old new : ByteArray) : Prop :=
  new.size = old.size ∧ ∀ i, zone i → new.data[i]? = old.data[i]?

/-- Nothing changes outside this zone. -/
def Touches (zone : Nat → Prop) (old new : ByteArray) : Prop := Keeps (¬zone ·) old new

/-- What no program header loads, such as debug information. Every stage
can write there. -/
def tail (a : Addresses) (i : Nat) : Prop := a.finish ≤ i

/-- Output sections that hold input sections. -/
def inputZone (s : Sections) (a : Addresses) (i : Nat) : Prop := ∃ k, k ∉ s.frames ∧ s.note ≠ some k ∧ k ∉ s.metadata ∧ Zone a k i
def frameZone (s : Sections) (a : Addresses) (i : Nat) : Prop := ∃ k ∈ s.frames, Zone a k i
/-- The headers and the notes that Bald writes itself. -/
def headerZone (s : Sections) (a : Addresses) (i : Nat) : Prop :=
  i < a.headers ∨ ∃ k, (s.note = some k ∨ k ∈ s.metadata) ∧ Zone a k i

/-- The output section with the note for a build ID holds zeros, as in a new file. -/
def Blank (s : Sections) (a : Addresses) (b : ByteArray) : Prop :=
  ∀ k, s.note = some k → ∀ i, Zone a k i → b.data[i]? = some 0

/-- The unwind sections hold zeros, as in a new file. Bald's writer doesn't write the terminator of the records. -/
def Fresh (s : Sections) (a : Addresses) (b : ByteArray) : Prop := ∀ i, frameZone s a i → b.data[i]? = some 0

/-- The note for a build ID, with zeros in place of the ID. -/
def Noted (m : Match) (j : LinkObjects.Job) (l : Layout) (b : ByteArray) : Prop :=
  ∀ n, m.note = some n → ∀ x ∈ sites j.source (oracle j.source.input), x.owner = 1 + LinkIndex.stride * n →
    LinkLayout.Holds (Relr.Elf.bytes b) (place l (oracle j.source.input) x)

/-- Stage 87. Every field of the program has its final value. -/
structure Applied (m : Match) (s : Sections) (a : Addresses) (t : Target) (g : Plan) (old new : ByteArray) : Prop where
  touches : Touches (fun i => inputZone s a i ∨ tail a i) old new
  fields : ∀ b, Keeps (inputZone s a) new b → Noted m (g.code t a.block) (g.layout a t) b →
    ValidAt (Sharing.physical (g.code t a.block) g.aliases).source (g.layout a t) b ∧
      ∀ x, t.runtime = some x → ValidAt (Tls.Audit.withParts (g.cut t) (g.tls t) a.block).source (g.layout a t) b
  /-- Control runs through the gaps between the pieces of .init and .fini. -/
  gaps : ∀ b, Keeps (inputZone s a) new b → ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts,
    0 < p.size → 0 < q.size → startup p.name p.flags = true → q.name = p.name → Next g (g.cut t).parts p q →
      let start := (g.base a p).file + p.size
      (g.base a q).file ≤ b.size ∧ StartupAudit.decode ((g.base a q).file - start) (Relr.Store.read (Relr.Elf.bytes b) start ((g.base a q).file - start)) = true

/-- Some field cannot reach its target in this layout. -/
def OutOfReach (a : Addresses) (t : Target) (g : Plan) : Prop :=
  ∃ f ∈ plan (g.whole t a.block).source (g.layout a t) (oracle (g.whole t a.block).source.input),
    f.kind.form.admit f.expression = false

/-- Stage 88. With --eh-frame-hdr the index leads from each live function
to its unwind program. -/
structure Unwound (d : Demand) (s : Sections) (a : Addresses) (t : Target) (g : Plan) (old new : ByteArray) : Prop where
  touches : Touches (fun i => frameZone s a i ∨ tail a i) old new
  index : ∀ x, t.runtime = some x → d.index = true → ∀ b, Keeps (frameZone s a) new b → Table a b →
    Stripped.bounded b = true → b.size ≤ Relr.Mapping.limit → Nonempty (Frames.Audit.Indexed x (g.layout a t) b)

/-- Stage 89. The headers describe the segments and the entry point. -/
structure Headed (m : Match) (s : Sections) (a : Addresses) (t : Target) (g : Plan) (old new : ByteArray) : Prop where
  touches : Touches (fun i => headerZone s a i ∨ tail a i) old new
  table : Table a new
  bounded : Stripped.bounded new = true
  others : ∀ h ∈ loads new, h.segment.kind ≠ 2 ∧ h.segment.kind ≠ 3 ∧ (h.segment.kind = 0x6474e551 → h.flags = 6)
  magic : number new 0 8 % 2^56 = 0x00010102464c457f
  kind : number new 16 2 = 2 ∧ number new 18 2 = 62 ∧ number new 20 4 = 1
  entry : number new 24 8 = a.entry
  header : number new 52 2 = 64
  size : a.finish ≤ new.size ∧ new.size ≤ Relr.Mapping.limit
  noted : ∀ block, Noted m (g.code t block) (g.layout a t) new

end BaldStage
