import LinkReferenceCommand
import LinkReferenceEntityImage
import LinkReferenceFrameAudit

/-! The end-to-end claim about static x86-64 links: Bald and the
reference produce the same program from the same command and files.
Equivalent states it for any linker, viewed as a function. It is
proved here for the reference itself, which shows that the statement
is satisfiable. Proving it for Bald is stream 10 of the roadmap. -/
namespace LinkReference.Equivalence
open CoreLink (Disk Files Snapshot)
open LinkObjects Command

/-- One link as a build system sees it. A refusal carries no output. -/
abbrev Linker := Files → List String → Option ByteArray

def reference : Linker := fun files args =>
  ((Command.link args : Snapshot ByteArray).run files).toOption

/-- The selected inputs that an image has to contain. Section contents,
relocations and symbol winners come from the input files. Names such as
_end stand for addresses in the image itself, so each image supplies its
own load map. Neither its symbol table nor its section names decide
anything unless a boundary symbol asks for a named section. -/
inductive Source (r : Request) (b : ByteArray) : LinkObjects.Job → Prop
  | reference {j} : Entities.link r = .ok b → Entities.resolve r = .ok j → Source r b j
  | mapped {p} : Boundaries.resolve r (some (loads b)) = .ok p → Source r b p.job
  | bounded {p stripped} : SectionBounds.provide r (.audit b stripped) = .ok (some p) → Source r b p.job
  /-- Entries of mergeable sections can be placed one by one. -/
  | divided {j} : Source r b j → Entities.Safe j (Entities.entries j) →
      Source r b (Entities.lower j (Entities.entries j))

/-- The image is the program that the request describes, at some
placement. Through its program headers a loader sees every live section
with each relocation resolved to the prescribed definition, zeros in
BSS, suitable permissions and the requested entry point. Equal bytes may
share storage only in mergeable sections. -/
def Realizes (r : Request) (b : ByteArray) : Prop :=
  ∃ j l, Source r b j ∧ SectionBounds.Loaded j l b

/-- With thread-local storage or a compacted unwind index, the image
must also supply the initial TLS block and one correct index entry for
each live function. -/
def RealizesRuntime (r : Request) (b : ByteArray) : Prop :=
  Runtime.link r = .ok b ∨ Nonempty (Frames.Audit.Accepted r b)

/-- What the command asks for, when it is a static x86-64 link with the
default layout. The planning stages of the reference define this, so
options, archive searches and COMDAT choices are part of the claim. Its
inputs can have extra local symbols, which mark the place of debug
information, and one more object with the note for a build ID. -/
inductive Asks (files : Files) (args : List String) : LinkDelta.Frontend.Mode → Request → Prop
  | intro {s p r mode} : (interpret args : Snapshot State).run files = .ok s →
      (s.job.prepare : Snapshot Planned).run files = .ok p →
      p.image = .static (.image (.regular r mode)) → r.options.script = none → Asks files args mode r

/-- The last stage can move the section headers, add symbols and debug
information behind the program, and fill in a build ID. A loader sees no
difference except for that ID. -/
def Meets (mode : LinkDelta.Frontend.Mode) (r : Request) (b : ByteArray) : Prop :=
  ∃ own, LinkFinish.Extends own b ∧ match mode with
    | .ordinary => Realizes r own
    | .runtime => RealizesRuntime r own

/-- Bald is equivalent to the reference on static x86-64 links. Files are
fixed during a link, so files and arguments determine both outputs. -/
structure Equivalent (bald : Linker) : Prop where
  /-- Neither linker accepts what the other refuses. -/
  accepts : ∀ files args mode r, Asks files args mode r →
    ((bald files args).isSome ↔ (reference files args).isSome)
  /-- Both outputs are the program that the command describes. -/
  agrees : ∀ files args mode r a b, Asks files args mode r →
    reference files args = some a → bald files args = some b → Meets mode r a ∧ Meets mode r b

private theorem link_steps (files : Files) (args : List String) :
    (Command.link args : Snapshot ByteArray).run files =
      ((interpret args : Snapshot State).run files >>= fun s =>
        (s.job.prepare : Snapshot Planned).run files >>= fun p =>
          (Disk.lift (p.build fixedBytes) : Snapshot LinkFinish.Outcome).run files >>= fun x => .ok x.file) := rfl

/-- The output extends the image that the writers of stage 6 checked. -/
theorem reference_link {files args mode r b} (asks : Asks files args mode r)
    (ok : reference files args = some b) :
    ∃ own, LinkDelta.Frontend.fresh (.regular r mode) = .ok own ∧ LinkFinish.Extends own b := by
  obtain ⟨read,planned,static,_script⟩ := asks
  rename_i s p
  have built : ∃ x, p.build fixedBytes = .ok x ∧ x.file = b := by
    unfold reference at ok
    rw [link_steps,read] at ok
    simp only [Bind.bind,Except.bind,planned] at ok
    cases h : p.build fixedBytes with
    | error => rw [h] at ok; cases ok
    | ok x => rw [h] at ok; cases ok; exact ⟨x,rfl,rfl⟩
  obtain ⟨x,built,rfl⟩ := built
  unfold Planned.build at built
  rw [static] at built
  obtain ⟨own,fresh,ran⟩ := LinkEdit.bind_read built
  exact ⟨own,fresh,LinkFinish.Stage.run_extends ran⟩

theorem reference_meets {files args mode r b} (asks : Asks files args mode r)
    (ok : reference files args = some b) : Meets mode r b := by
  obtain ⟨own,built,extends_⟩ := reference_link asks ok
  refine ⟨own,extends_,?_⟩
  cases mode with
  | runtime => exact .inl built
  | ordinary =>
    obtain ⟨j,resolved,_,_,_,_,file⟩ := Entities.checked_image (Entities.link_correct built)
    exact ⟨j,_,.reference built resolved,.inr ⟨_,file⟩⟩

theorem reference_equivalent : Equivalent reference where
  accepts _ _ _ _ _ := .rfl
  agrees _ _ _ _ _ _ asks left right := ⟨reference_meets asks left,reference_meets asks right⟩

/-- The audit establishes the claim for a single image. Checking files
from any linker therefore tests the same property that is to be proved
for every input. -/
theorem audited {r b stripped l} (ok : Entities.audit r b stripped = .ok l) : Realizes r b := by
  rcases Entities.audited ok with plain | ⟨p,found,safe,file⟩
  · rcases SectionBounds.audited plain with ⟨p,found,file⟩ | ⟨p,found,file⟩
    · exact ⟨_,l,.mapped found,file⟩
    · exact ⟨_,l,.bounded found,file⟩
  · exact ⟨_,l,.divided (.mapped found) safe,file⟩

theorem audited_runtime {r b stripped x} (_ : Frames.Audit.audit r b stripped = .ok x) :
    RealizesRuntime r b := .inr ⟨x⟩

end LinkReference.Equivalence
