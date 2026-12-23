import LinkReferenceCapture

/-! What a replay prints: a line for people, or the JSON record that the scripts
in `scripts/verify-validator-*.py` read. Numbers count what was compared. -/
namespace LinkReference.Captured
open Lean
open SystemLink.Compare (noRule)

/-- The numbers for one link. -/
structure Counts where
  operands : Nat
  /-- Objects and shared libraries that take part. -/
  selected : Nat
  fileBytes : Nat
  sections : Nat
  bytes : Nat
  frames : Nat
  /-- References that the loader resolves. -/
  bound : Nat
  /-- Relocations of the compared sections, by type. -/
  relocations : List (Nat × Nat)
  /-- Sections with debug information in the selected objects, which nothing here checks. -/
  debugSections : Nat
  debugRelocations : Nat
  debugBytes : Nat
  /-- Input sections that no reference led to. -/
  missed : List String

private def tally (codes : List Nat) : List (Nat × Nat) :=
  (codes.foldl (fun (m : Std.TreeMap Nat Nat Ord.compare) c => m.insert c (m.getD c 0+1)) {}).toList

def Verified.counts (v : Verified disk args b) : Counts :=
  let link := v.image.plan.link.source
  let report := v.agreement.report
  let compared := report.contents.toList.map fun s => SystemLink.Compare.origin v.image s.atom
  let debug := link.files.toList.flatMap fun f => f.sections.toList.filter fun s => !s.alloc && s.name.startsWith ".debug"
  { operands := v.plan.notes.files.length
    selected := link.files.size+link.libraries.size
    fileBytes := b.size
    sections := report.sections.size
    bytes := (compared.map (·.size)).sum
    frames := report.frames.size
    bound := report.references.size
    relocations := tally (compared.flatMap fun d => d.relocs.toList.map (·.code))
    debugSections := debug.length
    debugRelocations := (debug.map (·.relocs.size)).sum
    debugBytes := (debug.map (·.size)).sum
    missed := report.missed.map fun a => s!"{link.files[a.file]!.path}:({a.data.name})" }

private def Counts.fields (c : Counts) : Nat := (c.relocations.map (·.2)).sum

def Counts.summary (c : Counts) : String :=
  s!"verified {c.sections} sections, {c.fields} relocations, {c.bound} references bound by the loader and {c.frames} frames"

/-- What a pass has shown, by the names of the older validator. Build IDs, debug
information and symbol tables are not among them. -/
def established : List String :=
  ["invocation","mapping","contributions","relocations","protections","tls","unwind","dynamic_linking","symbol_versions"]

private def relocations (c : Counts) : Json :=
  .mkObj (c.relocations.map fun (code,n) => (toString code,.mkObj [("compared",toJson n)]))

private def compared (c : Counts) : List (String × Json) := [
  ("sections",toJson c.sections),("relocation_fields",toJson c.fields),("contributed_bytes",toJson c.bytes),
  ("unwind_records",toJson c.frames),("dynamic_fields",toJson c.bound),("retained_relocations",toJson 0),
  ("folded",toJson 0)]

private def excluded (c : Counts) : List (String × Nat) :=
  [("sections",c.debugSections),("fields",c.debugRelocations),("bytes",c.debugBytes)]

/-- The numbers that are added up over all links. -/
private def totals (c : Counts) : List (String × Json) :=
  compared c ++ [("input_operands",toJson c.operands),("selected_inputs",toJson c.selected),
    ("file_bytes",toJson c.fileBytes)] ++ (excluded c).map fun (name,n) => ("excluded_debug_"++name,toJson n)

/-- One capture and what became of it. -/
structure Stage where
  manifest : Manifest
  command : List String
  counts : Counts

private def Stage.profile (s : Stage) : Json := .mkObj [
  ("driver",toJson s.manifest.driver),("inputs",toJson s.counts.operands),
  ("conditional_options",toJson s.manifest.unchecked),("options_eligible",true)]

private def Stage.json (s : Stage) (number : Nat) : Json := .mkObj <|
  totals s.counts ++ [("stage",toJson number),("options",s.profile),("established",toJson established),
    ("checked_relocations",relocations s.counts),("not_reached",toJson s.counts.missed)]

private def sum (rows : List (List (String × Json))) : Json :=
  let number := fun (j : Json) => (j.getNat?).toOption.getD 0
  .mkObj <| ((rows.head?.getD []).map (·.1)).map fun name =>
    (name,toJson (rows.map fun r => ((r.lookup name).map number).getD 0).sum)

/-- The exit status, a name for it, and the reason. -/
def Fault.status : Fault → UInt32 × String × String
  | .wrong e => (1,"contradiction",s!"contradiction: {e}")
  | .unsupported e => (2,"unsupported",s!"unsupported: {e.dropPrefix noRule}")
  | .evidence e => (3,"missing_or_invalid_evidence",e)
  | .usage e => (3,"usage",e)

/-- The record for captures with these pins, oldest first. `stages` are those that
passed before the fault. -/
def record (argv pins : List String) (stages : List Stage) (fault : Option Fault) : Json :=
  let (code,status,reason) := match fault with
    | none => (0,"verified",none)
    | some f => let (code,status,reason) := f.status; (code,status,some reason)
  let last := if fault.isNone then stages.getLast? else none
  let optional := fun {α : Type} [ToJson α] (x : Option α) => (x.map toJson).getD .null
  let failed := if fault.isSome && !pins.isEmpty then some (stages.length+1) else none
  let shown := if last.isSome then established else []
  .mkObj [
    ("schema","bald.validate.v1"),("checker","lean"),("target","x86_64-linux"),("mode","capture"),
    ("status",status),("exit_code",toJson code.toNat),("first_failure",optional reason),
    ("replay_argv",if fault.isSome then toJson argv else .null),
    ("summary",optional (last.map (·.counts.summary))),("profile",(last.map Stage.profile).getD .null),
    ("required",toJson established),("established",toJson shown),
    ("planned_links",toJson pins.length),("verified_links",toJson stages.length),
    ("stages",.arr (stages.zipIdx.map fun (s,i) => s.json (i+1)).toArray),
    ("verified_totals",sum (stages.map (totals ·.counts))),
    ("capture_sha256",toJson pins),("failed_capture",optional failed),("failed_stage",optional failed),
    ("counts",(last.map fun s => .mkObj (("checked_relocations",relocations s.counts)::compared s.counts)).getD .null),
    ("excluded",(last.map fun s => .mkObj [("non_allocated_dwarf",
      .mkObj ((excluded s.counts).map fun (name,n) => (name,toJson n)))]).getD .null),
    ("malformed_input",.null)]

end LinkReference.Captured
