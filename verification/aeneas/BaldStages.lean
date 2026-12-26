import BaldStageOutput

/-! The stages of a static x86-64 link as functions, the claim that each
stream of the roadmap has to prove, and the whole link. A claim starts
from what earlier stages have established.

The records show only what the claims are about. A Rust stage passes on
more, for example the write plan for merged strings. The function of a later
stage can compute that again from the inputs, so each claim also says that
its inputs are the results of the earlier functions. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open CoreLink (Files)
open LinkResolve hiding Demand
abbrev Linker := LinkReference.Equivalence.Linker
abbrev Asks := LinkReference.Equivalence.Asks
variable {σ : Type} [Foreign σ]

/-- What the first stages find out about the inputs. -/
structure Program (σ : Type) [Foreign σ] where
  settings : Settings
  files : List (Parsed σ)
  binding : Binding σ
  live : Nat → Nat → Bool

/-- One function for each part of Bald's work. A result of none is an error. -/
structure Stages (σ : Type) [Foreign σ] where
  look : Lookup
  arguments : Files → List String → Option (Settings × List (Sequence.Tree Given))
  extract : Files → Settings → List (Sequence.Tree Given) → Option (List (ByteArray × bald_input_origin.Origin))
  /-- The parser, and what its callers then add: the archive and load rank of
  the file, which the bytes do not show. Rust sets them in
  bald-input-expansion-units, bald-input-materialize and bald-elf-archive-prepare. -/
  parse : ByteArray × bald_input_origin.Origin → Option (Parsed σ)
  bind : Settings → List (Parsed σ) → Option (Binding σ)
  live : Settings → List (Parsed σ) → Binding σ → Option (Nat → Nat → Bool)
  /-- The number of table entries, such as GOT slots, that relocations need. -/
  scan : Program σ → Option Nat
  /-- The sizes of the rewritten unwind sections. -/
  unwind : Program σ → Option (List Nat)
  arrange : Program σ → Nat → List Nat → Option Sections
  assign : Program σ → Sections → Option Addresses
  /-- The size of the file. -/
  extent : Program σ → Sections → Addresses → Option Nat
  apply : Program σ → Sections → Addresses → ByteArray → Option ByteArray
  rewrite : Program σ → Sections → Addresses → ByteArray → Option ByteArray
  headers : Program σ → Sections → Addresses → ByteArray → Option ByteArray
  /-- Fill in the build ID. -/
  identify : Settings → ByteArray → Option ByteArray

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def Stages.inputs (s : Stages σ) (files : Files) (args : List String) : Option (Program σ) := do
  let (x,xs) ← s.arguments files args
  let raw ← s.extract files x xs
  let us ← raw.mapM s.parse
  let b ← s.bind x us
  let live ← s.live x us b
  return ⟨x,us,b,live⟩

def Stages.write (s : Stages σ) (p : Program σ) (o : Sections) (a : Addresses) : Option ByteArray := do
  let image ← s.apply p o a (zeros (← s.extent p o a))
  s.identify p.settings (← s.headers p o a (← s.rewrite p o a image))

/-- The link that the stages make together. -/
def Stages.link (s : Stages σ) : Linker := fun files args => do
  let p ← s.inputs files args
  let n ← s.scan p
  let o ← s.arrange p n (← s.unwind p)
  s.write p o (← s.assign p o)

/-! ## The claims -/

/-- The reference links this. -/
def Linked (files : Files) (args : List String) : Prop := (LinkReference.Equivalence.freestanding files args).isSome

/-- The reference can read the inputs. It also checks this before it
defines names of its own, so nothing is claimed about other inputs. -/
def Readable (d : Demand) : Prop := ∃ i ps, Decoded d d.request.options i ps

/-- Bald has the same files as the reference. The names of the linker
itself are not known yet. -/
def Extracted (d : Demand) (x : Settings) (raw : List ByteArray) (m : Match) : Prop :=
  ∀ i ps, Decoded d d.request.options i ps → SameFiles x d raw m i

/-- If the order of loading decides between two files, Bald knows it. -/
def Ranked (d : Demand) (m : Match) (origins : List bald_input_origin.Origin) : Prop :=
  ∀ i ps, Decoded d d.request.options i ps → InOrder m i origins

def Tabled (look : Lookup) (us : List (Parsed σ)) (raw : List ByteArray) : Prop :=
  List.Forall₂ (fun u b => ∀ f, Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → Indexed look u b f) us raw

def SameReading (us : List (Parsed σ)) (raw : List ByteArray) : Prop :=
  List.Forall₂ (fun u b => ∀ f, Relr.Elf.Objects.readInfoAs 8 1 b = .ok f → Reads u b f) us raw

/-- Everything that stages 79 to 82 and 90 say about one link. -/
structure Understood (s : Stages σ) (files : Files) (args : List String) (d : Demand)
    (xs : List (Sequence.Tree Given)) (raw : List ByteArray) (m : Match) (p : Program σ) : Prop where
  asks : Asks files args d
  readable : Readable d
  ran : s.inputs files args = some p
  arguments : Arguments files args p.settings xs
  extracted : Extracted d p.settings raw m
  read : SameReading p.files raw
  bound : ∀ opt i ps, Offers d p.binding.Own opt → Decoded d opt i ps →
    SameFiles p.settings d raw m i ∧ Bound d raw p.files m p.binding opt i ps
  owns : ∀ c j, d.mode = .ordinary → Named.Resolves d.request c j → Backed p.binding.Own c
  live : ∀ opt i ps, Offers d p.binding.Own opt → Decoded d opt i ps → Live d p.files opt m p.live i ps

/-- What Linux and the memory allow. A path has at most 4096 bytes, and a file and the command fit into memory, with two bytes or more
beside the text of each word. An option and its value in one word count as two words, and Bald counts words with 32 bits. Bald counts
what library scripts name with 32 bits, too. No word has 2 GiB or more. -/
structure Sized (files : Files) (args : List String) : Prop where
  disk : ∀ p b, files.read p = some b → p.utf8ByteSize ≤ 4096 ∧ b.size ≤ Aeneas.Std.Usize.max
  /-- Those of glibc have less than 300 bytes. -/
  scripts : ∀ q (src : String), files.read q = some src.toByteArray → (LinkReference.ScriptSource.libraryWords src).isSome → src.utf8ByteSize ≤ 2^20
  command : ∀ words, (CoreLink.Command.expand .gnu 16 args : CoreLink.Snapshot _).run files = .ok words →
    2 * words.length ≤ Aeneas.Std.U32.max ∧ (words.map fun w => 2 + w.utf8ByteSize).sum ≤ Aeneas.Std.Usize.max ∧
    ∀ w ∈ words, w.utf8ByteSize + 64 < 2^31

/-- Stage 90, and that Bald knows every option that the reference knows. -/
structure ArgumentsClaim (s : Stages σ) : Prop where
  sound : ∀ files args d x xs, Sized files args → Asks files args d → s.arguments files args = some (x,xs) →
    Arguments files args x xs
  complete : ∀ files args d, Sized files args → Asks files args d → Linked files args → (s.arguments files args).isSome

/-- Stage 80. -/
structure ExtractClaim (s : Stages σ) : Prop where
  sound : ∀ files args d x xs raw, Asks files args d → s.arguments files args = some (x,xs) →
    Arguments files args x xs → s.extract files x xs = some raw →
      ∃ m, Extracted d x (raw.map Prod.fst) m ∧ Ranked d m (raw.map Prod.snd)
  supplied : ∀ files args d x xs raw, Asks files args d → s.arguments files args = some (x,xs) →
    Arguments files args x xs → s.extract files x xs = some raw → ∀ b ∈ raw, Equivalence.Supplies files args b.1
  complete : ∀ files args d x xs, Asks files args d → s.arguments files args = some (x,xs) →
    Arguments files args x xs → Linked files args → (s.extract files x xs).isSome

/-- Bald converts objects of other formats and marks the images in two
padding bytes of the identification. It would misread an x86-64 object with
these bytes set. Compilers and assemblers leave them zero. -/
def Unmarked (b : ByteArray) : Prop := Relr.Elf.bytes b 14 ≠ 2 ∧ Relr.Elf.bytes b 15 ≠ 1

/-- Stage 79. -/
structure ParseClaim (s : Stages σ) : Prop where
  sound : ∀ b u f, Unmarked b.1 → s.parse b = some u → Relr.Elf.Objects.readInfoAs 8 1 b.1 = .ok f → Reads u b.1 f
  /-- Bald counts the bytes of a name and the members of a group with 32 bits. -/
  indexed : ∀ b u f, b.1.size < 2^32 → s.parse b = some u → Relr.Elf.Objects.readInfoAs 8 1 b.1 = .ok f → Indexed s.look u b.1 f
  /-- The parser starts with an empty origin, and its callers fill it in. Both belong to this function. -/
  origin : ∀ b u, s.parse b = some u → u.file.origin = b.2
  complete : ∀ b, (s.parse b).isSome ∨ Equivalence.Unfit b.1

/-- The first three stages have run. -/
def Read (s : Stages σ) (files : Files) (args : List String) (x : Settings) (raw : List ByteArray)
    (us : List (Parsed σ)) : Prop :=
  ∃ xs loaded, s.arguments files args = some (x,xs) ∧ s.extract files x xs = some loaded ∧
    raw = loaded.map Prod.fst ∧ loaded.mapM s.parse = some us

/-- The names in an object that Bald hashes. Signatures of groups are names of symbols or sections. -/
def Spells (u : Parsed σ) (n : List Nat) : Prop :=
  (∃ x ∈ u.file.symbols.val, text u.file.strtab x.st_name.val = n) ∨
    ∃ h ∈ u.file.sections.val, text u.file.shstrtab h.sh_name.val = n

/-- No two names of this link have the same length and hash. Bald does not
compare the names themselves, so a collision would join two symbols. -/
def Stages.Distinct (s : Stages σ) (us : List (Parsed σ)) : Prop :=
  ∀ u ∈ us, ∀ v ∈ us, ∀ a b, Spells u a → Spells v b → a.length = b.length → s.look.hash a = s.look.hash b → a = b

/-- The condition on a link under which the claims together prove it. The limit of 4 GiB is for one object, not for all of them. -/
def Stages.Clear (s : Stages σ) (files : Files) (args : List String) : Prop :=
  Sized files args ∧ ∀ x raw us, Read s files args x raw us → s.Distinct us ∧ ∀ b ∈ raw, Unmarked b ∧ b.size < 2^32

/-- Stage 81. If every choice of names leaves two definitions of one name,
Bald refuses the link, because its own choice is one of them. -/
structure BindClaim (s : Stages σ) : Prop where
  sound : ∀ files args d x xs raw m us b, Asks files args d → Readable d → Read s files args x raw us → Arguments files args x xs →
    Extracted d x raw m → Ranked d m (us.map (·.file.origin)) → s.Distinct us → SameReading us raw → Tabled s.look us raw → s.bind x us = some b →
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → SameFiles x d raw m i ∧ Bound d raw us m b opt i ps
  /-- The reference places no name of its own that Bald leaves undefined, such as `__dso_handle` in GNU mode. -/
  owns : ∀ files args d x xs raw m us b, Asks files args d → Readable d → Read s files args x raw us → Arguments files args x xs →
    Extracted d x raw m → Ranked d m (us.map (·.file.origin)) → s.Distinct us → SameReading us raw → Tabled s.look us raw → s.bind x us = some b →
      ∀ c j, d.mode = .ordinary → Named.Resolves d.request c j → Backed b.Own c
  refuses : ∀ files args d x xs raw m us b, Asks files args d → Readable d → Read s files args x raw us → Arguments files args x xs →
    Extracted d x raw m → Ranked d m (us.map (·.file.origin)) → s.Distinct us → SameReading us raw → Tabled s.look us raw → s.bind x us = some b →
      ∃ opt i ps, Supplied d b.Own opt ∧ Decoded d opt i ps ∧ ¬Broken.Twice i ps
  complete : ∀ files args d x xs raw m us, Asks files args d → Readable d → Read s files args x raw us → Arguments files args x xs →
    Extracted d x raw m → Ranked d m (us.map (·.file.origin)) → s.Distinct us → SameReading us raw → Tabled s.look us raw → Linked files args → (s.bind x us).isSome

/-- Stage 82. -/
structure LiveClaim (s : Stages σ) : Prop where
  sound : ∀ files args d x xs raw m us b live, Asks files args d → Readable d → Read s files args x raw us → s.bind x us = some b → Arguments files args x xs →
    Extracted d x raw m → SameReading us raw →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps →
      SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → s.live x us b = some live →
    ∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps → Live d us opt m live i ps
  complete : ∀ files args d x xs raw m us b, Asks files args d → Readable d → Read s files args x raw us → s.bind x us = some b → Arguments files args x xs →
    Extracted d x raw m → SameReading us raw →
    (∀ opt i ps, Offers d b.Own opt → Decoded d opt i ps →
      SameFiles x d raw m i ∧ Bound d raw us m b opt i ps) → Linked files args → (s.live x us b).isSome

/-- Stage 86. Bald refuses a link if live code uses a name without a definition.
It may do so later than in the scan: a use of `__tls_get_addr` that no relaxation
removed is refused only when it is applied.
That each field of a selected program has a target is a fact about the reference. -/
structure ScanClaim (s : Stages σ) : Prop where
  refuses : ∀ files args d xs raw m p, Understood s files args d xs raw m p → (s.link files args).isSome →
    ∀ opt i ps, Supplied d p.binding.Own opt → Decoded d opt i ps → ¬Broken.Missing d.request.gc opt i ps
  complete : ∀ files args d xs raw m p, Understood s files args d xs raw m p →
    Linked files args → (s.scan p).isSome ∨ Spared.Strands d.reading d.request

/-- The plan for one target, up to addresses. -/
structure Planned (d : Demand) (raw : List ByteArray) (m : Match) (p : Program σ) (sizes : List Nat)
    (o : Sections) (t : Target) (g : Plan) : Prop where
  knows : Knows p.settings d raw p.files m p.binding p.live t
  scanned : Scanned t
  arranged : Arranged d sizes o m p.binding t g
  merged : Merged o m p.binding t g

/-- Stages 83 and 84 work on one table of sections. Stage 83 settles
which parts the file stores and where the whole parts go. Stage 84 then
divides mergeable sections, without a change to the whole parts. -/
structure ArrangeClaim (s : Stages σ) : Prop where
  whole : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t →
      ∃ (stored joined : List Nat) (place : Nat → Nat × Nat), Mixes t stored ∧ ∀ g : Plan, g.stored = stored →
        (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) → Merged o m p.binding t g →
          Arranged d sizes o m p.binding t g
  entries : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t → ¬Strays o m t →
      ∀ (stored joined : List Nat) (place : Nat → Nat × Nat), Mixes t stored → ∃ g : Plan, g.stored = stored ∧
        (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged o m p.binding t g
  /-- Bald sees such an address only when it applies relocations. -/
  strays : ∀ files args d xs raw m p n sizes o a, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o → s.assign p o = some a →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t → Strays o m t →
      Equivalence.Unmergeable d ∧ ∀ old, s.apply p o a old = none
  complete : ∀ files args d xs raw m p n sizes, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes →
    (s.arrange p n sizes).isSome ∨ Equivalence.Unmergeable d

/-- Stage 85. The addresses decide the values of names such as _end, and
these select one of the targets. -/
structure AssignClaim (s : Stages σ) : Prop where
  sound : ∀ files args d xs raw m p n sizes o a, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    s.assign p o = some a →
    ∃ t, Selects d t ∧ ∀ g, Planned d raw m p sizes o t g → Addressed d raw m o a t g
  complete : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    (s.assign p o).isSome

/-- What stages 87 to 89 start from. Their writers get the file as a slice, so they only have to succeed for a file that fits into one. -/
structure Placed (s : Stages σ) (files : Files) (args : List String) (d : Demand)
    (xs : List (Sequence.Tree Given)) (raw : List ByteArray) (m : Match) (p : Program σ) (sizes : List Nat)
    (o : Sections) (a : Addresses) (t : Target) (g : Plan) : Prop where
  understood : Understood s files args d xs raw m p
  linked : Linked files args
  ran : ∃ n, s.scan p = some n ∧ s.unwind p = some sizes ∧ s.arrange p n sizes = some o ∧ s.assign p o = some a
  planned : Planned d raw m p sizes o t g
  addressed : Addressed d raw m o a t g

/-- Stage 87. -/
structure ApplyClaim (s : Stages σ) : Prop where
  sound : ∀ files args d xs raw m p sizes o a t g old new,
    Placed s files args d xs raw m p sizes o a t g → a.finish ≤ old.size →
    s.apply p o a old = some new → Applied m o a t g old new
  complete : ∀ files args d xs raw m p sizes o a t g old,
    Placed s files args d xs raw m p sizes o a t g → a.finish ≤ old.size → old.size ≤ Aeneas.Std.Usize.max →
    (s.apply p o a old).isSome ∨ OutOfReach a t g

/-- Stage 88. -/
structure UnwindClaim (s : Stages σ) : Prop where
  sound : ∀ files args d xs raw m p sizes o a t g old new,
    Placed s files args d xs raw m p sizes o a t g → a.finish ≤ old.size →
    Fresh o a old → s.rewrite p o a old = some new → Unwound d o a t g old new
  /-- Each record covers a function of the program. -/
  covers : ∀ d x, Frames.Audit.prepare d.request = .ok x → d.mode = .runtime → ∀ files args, Asks files args d →
    Linked files args → Frames.Audit.InCode x
  sizes : ∀ files args d xs raw m p, Understood s files args d xs raw m p →
    Linked files args → (s.unwind p).isSome
  complete : ∀ files args d xs raw m p sizes o a t g old,
    Placed s files args d xs raw m p sizes o a t g → a.finish ≤ old.size → old.size ≤ Aeneas.Std.Usize.max →
    (s.rewrite p o a old).isSome ∨ LinkReference.Equivalence.Wide d (g.whole t a.block)

/-- Stage 89. It writes only the header of the note for a build ID, whose value is zero until the end. -/
structure HeaderClaim (s : Stages σ) : Prop where
  extent : ∀ files args d xs raw m p sizes o a t g,
    Placed s files args d xs raw m p sizes o a t g → ∃ n, s.extent p o a = some n ∧ a.finish ≤ n ∧ n ≤ Aeneas.Std.Usize.max
  sound : ∀ files args d xs raw m p sizes o a t g n old new,
    Placed s files args d xs raw m p sizes o a t g → s.extent p o a = some n → old.size = n →
    Blank o a old → s.headers p o a old = some new → Headed m o a t g old new
  /-- The reference has to read the section headers of the image to find the build ID. -/
  identified : ∀ files args d xs raw m p sizes o a t g n old own new,
    Placed s files args d xs raw m p sizes o a t g → s.extent p o a = some n → old.size = n →
    Blank o a old → s.headers p o a old = some own → Headed m o a t g old own →
    s.identify p.settings own = some new → LinkFinish.Extends own new
  complete : ∀ files args d xs raw m p sizes o a t g n old,
    Placed s files args d xs raw m p sizes o a t g → s.extent p o a = some n → old.size = n →
    Blank o a old → ∃ own new, s.headers p o a old = some own ∧ s.identify p.settings own = some new

/-- Every stream has proved its claim. -/
structure Correct (s : Stages σ) : Prop where
  arguments : ArgumentsClaim s
  extract : ExtractClaim s
  parse : ParseClaim s
  bind : BindClaim s
  live : LiveClaim s
  scan : ScanClaim s
  arrange : ArrangeClaim s
  assign : AssignClaim s
  apply : ApplyClaim s
  unwind : UnwindClaim s
  headers : HeaderClaim s

end BaldStage
