import LinkReferenceSystemEquivalence
import SlotStage

/-! The stages of a link that takes the system stages, and the join. A stage of Bald is a function, and each has a claim. `Pipeline.link`
runs them in order, and `join` proves `SystemEquivalentIf` for it if every claim holds. Nothing here is about translated Rust: the driver of Bald
has to be shown to be such a pipeline.

`owner` names the stage that owes each condition of `Case.conditions`. `every_condition` fails to compile if a condition has no owner. -/
namespace LinkReference.Equivalence
open CoreLink (Files)
open SystemLink SystemLink.Meaning SystemLink.Stages
abbrev Section := SystemLink.Meaning.Section

/-- The stages that write something into the file or decide its form, by the streams that prove them. -/
inductive Stage where
  /-- 122: files, definitions and kept sections. -/
  | selection
  /-- 123: GOT words, PLT entries, copies and what the loader fills. -/
  | slots
  /-- 124: the dynamic section and the tables that it leads to. -/
  | tables
  /-- 125: addresses, segments, symbol values and the program headers. -/
  | layout
  /-- 126: section contents, GOT words, PLT code, dynamic relocations and notes. -/
  | contents
  /-- 127: unwind records and their search table. -/
  | unwinding
  /-- The table for stack traces, of which a link without `.sframe` sections has none. -/
  | traces
  deriving DecidableEq, Repr

/-- Who owes a condition. That is the last stage that it depends on. It can use what the stages before it owe. -/
def owners : List (String × Stage) := [
  ("sections",.contents),("addresses",.layout),("overlaps",.layout),("kept sections",.layout),
  ("entry point",.layout),("constructors",.tables),("startup routines",.contents),("section ranges",.layout),
  ("startup tables",.layout),("names of the linker",.contents),("startup relocations",.contents),("written words",.contents),
  ("GOT words",.contents),("unwinding",.unwinding),("stack traces",.traces),("dynamic section",.tables),("dynamic names",.tables),("loader flags",.tables),
  ("processor features",.contents),("exports",.tables),("dynamic symbols",.tables),("copied variables",.tables),("hash tables",.tables),
  ("resolvers",.contents),("protection",.contents),("program headers",.layout),("pages",.layout)]

def owner (name : String) : Stage := ((owners.lookup name).getD .contents)

/-- The list has each condition, in the order of `Case.conditions`. -/
theorem every_condition (c : Case) : c.conditions.map (·.1) = owners.map (·.1) := rfl

/-- What a stage owes about a file. -/
def Delivers (stage : Stage) (c : Case) : Prop := ∀ x ∈ c.conditions, owner x.1 = stage → x.2 = true

/-- If each stage delivers its conditions, the file is right. -/
theorem delivered {c : Case} (all : ∀ stage, Delivers stage c) : ∀ x ∈ c.conditions, x.2 = true := fun x mem => all _ x mem rfl

/-! ## The stages as functions

`σ` is what Bald knows once names are bound, `τ` the slots with all that Bald keeps about them, and `υ` a layout. The claims compare these with the
Lean linker's `Selection`, `Slots` and `Places` through relations that the streams define. -/

structure Pipeline (σ τ υ : Type) where
  /-- 121, 122 and 128: from the command to the chosen definitions and the kept sections. -/
  select : Files → List String → Option σ
  /-- 123. -/
  scan : σ → Option τ
  /-- 125, with the sizes of the tables of 124 and of the unwind records of 127. -/
  place : σ → τ → Option υ
  /-- 124, 126 and 127 write zones of their own. Together they make the loaded part of the file, with its headers. -/
  write : σ → τ → υ → Option ByteArray
  /-- Section headers, symbols, debug information and the build ID. -/
  finish : σ → υ → ByteArray → Option ByteArray

variable {σ τ υ : Type}

def Pipeline.link (s : Pipeline σ τ υ) : Linker := fun files args => do
  let x ← s.select files args
  let t ← s.scan x
  let l ← s.place x t
  s.finish x l (← s.write x t l)

/-- What Bald's values mean. -/
structure Meanings (σ τ υ : Type) where
  /-- The links that the claims are about, for example those without two names of the same hash, which Bald would take for one. It also has to
  leave out objects of 4 GiB or more, and those with the padding bytes by which Bald knows the files that it converted (`Malformed.huge` and `marked`): Bald can misread these, and `Excused` only allows it to refuse. -/
  on : Files → List String → Prop
  /-- Bald has this program, and keeps these of its sections. -/
  knows : σ → Selection → (Section → Bool) → Prop
  /-- These are its slots. -/
  slots : τ → Slots
  /-- The later stage changes this instruction, by section and number of the relocation. -/
  changes : σ → Section → Nat → Bool
  /-- The addresses that the layout gives, in the words of the claim. The order of the dynamic symbols is settled with the slots. -/
  places : τ → υ → SystemLink.Meaning.Places
  invocation : Invocation := .gnu

/-- What the Lean linker has to have done for a claim to say anything. -/
def Linked (m : Meanings σ τ υ) (files : Files) (args : List String) (p : Selection) : Prop :=
  m.on files args ∧ AsksSystemFor m.invocation files args p ∧ (referenceFor m.invocation files args).isSome

/-- Bald has chosen the program, with these sections more, and keeps those of `kept`. -/
structure Chose (m : Meanings σ τ υ) (files : Files) (args : List String) (p : Selection) (extra : List Section) (kept : Section → Bool) (x : σ) : Prop where
  linked : Linked m files args p
  allowed : p.allows extra = true
  knows : m.knows x (p.grown extra) kept

/-- 122, with 121 and 128 before it. Under `--gc-sections`, Bald can keep more sections than the Lean linker. All later stages are about the program with them. -/
structure SelectClaim (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop where
  sound : ∀ files args p x, Linked m files args p → s.select files args = some x →
    ∃ extra kept, Chose m files args p extra kept x
  complete : ∀ files args p, Linked m files args p → (s.select files args).isSome ∨ Excused p

/-- 123. -/
structure ScanClaim (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop where
  sound : ∀ files args p extra kept x t, Chose m files args p extra kept x → s.scan x = some t → (m.slots t).Enough (p.grown extra) (m.changes x) kept
  complete : ∀ files args p extra kept x, Chose m files args p extra kept x → (s.scan x).isSome ∨ Excused p

/-- Contradicting inputs are refused. Two definitions of a name belong to 122, and a name without one to 123. This is about the whole link, because Bald
refuses a use of `__tls_get_addr` that nothing defines only when it writes the section. The Lean linker refuses these inputs, so no other claim is about them. -/
def Refuses (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop := ∀ files args, m.on files args → ClashesFor m.invocation files args → s.link files args = none

/-- What is known when the layout is done: the start for 124, 126 and 127. -/
structure Ready (s : Pipeline σ τ υ) (m : Meanings σ τ υ) (files : Files) (args : List String) (p : Selection) (extra : List Section)
    (kept : Section → Bool) (x : σ) (t : τ) (l : υ) : Prop where
  chose : Chose m files args p extra kept x
  scanned : s.scan x = some t
  enough : (m.slots t).Enough (p.grown extra) (m.changes x) kept
  placed : s.place x t = some l

/-- A stage delivers its conditions about each file that the writers make at these places. The claims of 124 to 127 say this more precisely, for
every file with their bytes in it. -/
def Owes (s : Pipeline σ τ υ) (m : Meanings σ τ υ) (stage : Stage) : Prop := ∀ files args p extra kept x t l b (f : File),
  Ready s m files args p extra kept x t l → s.write x t l = some b → f.bytes = b → File.open b (m.places t l).startup = .ok f →
    Delivers stage ⟨p.grown extra,m.places t l,f⟩

/-- 124: a row for a limit of the image such as `_end` that the command does not export has the right address, too. 125 gives it (`Case.edges_at`). -/
def Limits (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop := ∀ files args p extra kept x t l b (f : File),
  Ready s m files args p extra kept x t l → s.write x t l = some b → f.bytes = b → File.open b (m.places t l).startup = .ok f →
    Case.bounded ⟨p.grown extra,m.places t l,f⟩ = true

/-- Static programs without a loader have no such rows. -/
theorem Limits.started {s : Pipeline σ τ υ} {m : Meanings σ τ υ} (h : ∀ t l, (m.places t l).startup.isSome = true) : Limits s m :=
  fun _ _ _ _ _ _ t l _ _ _ _ _ opened => Case.bounded_started opened (h t l)

/-- The stages after the scan succeed, and the result can be read. -/
structure Completes (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop where
  place : ∀ files args p extra kept x t, Chose m files args p extra kept x → s.scan x = some t → (s.place x t).isSome ∨ Excused p
  write : ∀ files args p extra kept x t l, Ready s m files args p extra kept x t l → (s.write x t l).isSome ∨ Excused p
  /-- Tags, segments and version tables have the form that a loader needs. -/
  opens : ∀ files args p extra kept x t l b, Ready s m files args p extra kept x t l → s.write x t l = some b → ∃ f, File.open b (m.places t l).startup = .ok f
  finish : ∀ files args p extra kept x t l b, Ready s m files args p extra kept x t l → s.write x t l = some b →
    ∃ c, s.finish x l b = some c ∧ LinkFinish.Extends b c

/-- Every stream has proved its claim. -/
structure Correct (s : Pipeline σ τ υ) (m : Meanings σ τ υ) : Prop where
  select : SelectClaim s m
  scan : ScanClaim s m
  refuses : Refuses s m
  owes : ∀ stage, Owes s m stage
  limits : Limits s m
  completes : Completes s m

theorem File.open_bytes {b : ByteArray} {r : Option (Nat × Nat)} {f : File} (h : File.open b r = .ok f) : f.bytes = b := by
  unfold File.open at h
  split at h <;> cases h
  rfl

/-- The link is right if every stage is. -/
theorem join {s : Pipeline σ τ υ} {m : Meanings σ τ υ} (h : Correct s m) : SystemEquivalentIfFor m.invocation m.on s.link where
  accepts files args p on asks ok := by
    have linked : Linked m files args p := ⟨on,asks,ok⟩
    rcases (h.select.complete files args p linked).symm with e | some_
    · exact .inr e
    obtain ⟨x,chosen⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨extra,kept,chose⟩ := h.select.sound files args p x linked chosen
    rcases (h.scan.complete files args p extra kept x chose).symm with e | some_
    · exact .inr e
    obtain ⟨t,scanned⟩ := Option.isSome_iff_exists.mp some_
    rcases (h.completes.place files args p extra kept x t chose scanned).symm with e | some_
    · exact .inr e
    obtain ⟨l,placed⟩ := Option.isSome_iff_exists.mp some_
    have ready : Ready s m files args p extra kept x t l := ⟨chose,scanned,h.scan.sound files args p extra kept x t chose scanned,placed⟩
    rcases (h.completes.write files args p extra kept x t l ready).symm with e | some_
    · exact .inr e
    obtain ⟨b,written⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨c,finished,_⟩ := h.completes.finish files args p extra kept x t l b ready written
    exact .inl (by simp [Pipeline.link,chosen,scanned,placed,written,finished])
  refuses files args on clash := h.refuses files args on clash
  agrees files args p a b on asks left right := by
    refine ⟨reference_shows asks left,?_⟩
    have linked : Linked m files args p := ⟨on,asks,by simp [left]⟩
    unfold Pipeline.link at right
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at right
    obtain ⟨x,chosen,t,scanned,l,placed,own,written,finished⟩ := right
    obtain ⟨extra,kept,chose⟩ := h.select.sound files args p x linked chosen
    have ready : Ready s m files args p extra kept x t l := ⟨chose,scanned,h.scan.sound files args p extra kept x t chose scanned,placed⟩
    obtain ⟨f,opened⟩ := h.completes.opens files args p extra kept x t l own ready written
    obtain ⟨c,same,extends_⟩ := h.completes.finish files args p extra kept x t l own ready written
    cases finished.symm.trans same
    have bytes := File.open_bytes opened
    exact ⟨own,extends_,extra,m.places t l,f,chose.allowed,opened,delivered fun stage => h.owes stage files args p extra kept x t l own f ready written bytes opened,
      h.limits files args p extra kept x t l own f ready written bytes opened⟩

#print axioms join
end LinkReference.Equivalence
