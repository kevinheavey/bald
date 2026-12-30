import WasmLinkReadObject
import CoreLinkArchive

/-! The entry points for reading WebAssembly files: linker inputs of every
kind, and finished modules. -/
namespace WasmLink
open CoreLink Tables

/-- The facts for a dynamic loader, which looks for them only at the start. -/
def dylinkOf (m : Module) (sections : Array Section) : Result (Option Dylink) := do
  unique m "dylink.0"
  let info ← dylink.among "dylink.0" m.customs
  if info.isSome then
    require ((sections[0]?).any (·.id == 0) && (m.customs[0]?).any (·.name == "dylink.0"))
      "dylink.0 is not the first section"
  return info

/-- Read a finished module, such as a linker's output. -/
def readView (path : String) (b : ByteArray) : Result View := label path do
  let (module, sections) ← readLayout b
  return { module, dylink := ← dylinkOf module sections }

/-- Read an object file or a shared module. -/
def readInput (path : String) (b : ByteArray) : Result Input := label path do
  require (b.extract 0 4 != ⟨#[0x42, 0x43, 0xc0, 0xde]⟩) "LLVM bitcode needs LTO"
  let (module, sections) ← readLayout b
  match ← dylinkOf module sections with
  | some info => return .shared path module info
  | none =>
    let file ← decodeObject path module sections
    audit file
    return .object file.marked

/-- Read a file named on the command line, which may be an archive. -/
def readFile [Disk m] (path : String) (whole : Bool := false) : m Input := do
  let b ← Disk.read path
  if Archive.recognizes b then
    let members ← Archive.load path b
    return .archive path (← Disk.lift (members.mapM fun f => readObject f.path f.data)) whole
  Disk.lift (readInput path b)

/-- Every object file that reaches a linker is well formed. -/
theorem readInput_wellFormed {path : String} {b : ByteArray} {file : ObjectFile}
    (h : readInput path b = .ok (.object file)) : WellFormed file := by
  have h := label_ok h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨⟨module, sections⟩, _, h⟩ := bind_ok.1 h
  obtain ⟨info, _, h⟩ := bind_ok.1 h
  cases info with
  | some info => simp [Pure.pure, Except.pure] at h
  | none =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, audited, h⟩ := bind_ok.1 h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Input.object.injEq] at h
    exact h ▸ marked_wellFormed (audit_ok audited)

/-- `readView` gives what `Tables.view_exact` says about a written module. -/
theorem readView_ok {path : String} {b : ByteArray} {v : View} (h : readView path b = .ok v) :
    view b = .ok v := by
  have h := label_ok h
  obtain ⟨⟨module, sections⟩, read, h⟩ := bind_ok.1 h
  obtain ⟨info, found, h⟩ := bind_ok.1 h
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold dylinkOf at found
  obtain ⟨_, _, found⟩ := bind_ok.1 found
  obtain ⟨info', same, found⟩ := bind_ok.1 found
  have : info' = info := by
    split at found
    · obtain ⟨_, _, found⟩ := bind_ok.1 found
      simpa [Pure.pure, Except.pure] using found
    · simpa [Pure.pure, Except.pure, Bind.bind, Except.bind] using found
  subst this
  simp [view, (readLayout_ok read).1, same, Bind.bind, Except.bind, Pure.pure, Except.pure]

end WasmLink
