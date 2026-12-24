import LinkReferenceCommand
import LinkReferenceArchScriptAudit
import LinkPicFixedAudit
import LinkPicScriptAudit
import LinkPicRuntimeAudit
import LinkReferenceOverlayAudit
import LinkReferenceScriptPhdrRuntimeAudit
import LinkReferenceEmptyAudit
import LinkReferenceFrameAudit
import LinkReferenceStripped

/-! Check an existing image against a static job. A check demands the
reference's own layout. An audit accepts any layout that places the
same contents correctly, such as one chosen by another linker. -/
namespace LinkReference.StaticAudit
open LinkObjects StaticLink

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def check (job : Command.Job) (name : String) : IO Unit := do
  let (target,stage,notes) ← StaticLink.prepare job
  notes.print
  let candidate ← IO.FS.readBinFile name
  -- Our own link supplies the metadata to compare with. A random build ID
  -- can only be taken as it is.
  let own ← if stage.idle then pure candidate else IO.ofExcept target.fresh
  let finished ← IO.ofExcept (stage.run ((LinkFinish.identityOf candidate).getD Command.fixedBytes) own)
  let opened := finished.open candidate
  let b := opened.image
  match target with
  | .object own => expect (own == b) "object differs from the reference output"
  | .image (.declared spec j machine flags) =>
    expect (ScriptPhdr.check spec j machine flags b) "image does not satisfy the declared layout"
  | .image (.declaredRuntime spec x) =>
    expect (ScriptPhdr.Metadata.check spec x b) "image does not satisfy the declared runtime layout"
  | .image (.overlay x) => expect (x.check b) "image does not satisfy the overlay layout"
  | .image (.regular r .runtime) => reference (Runtime.check r b)
  | .image (.regular r .ordinary) => reference (Entities.check r b)
  | .image (.arch x) => reference ((← IO.ofExcept x.image).check b)
  | .pic opts r => reference (Pic.check opts r b)
  | .combined opts r => reference (Pic.Combined.check opts r b)
  | .fixed x => reference (Static.check x b)
  expect opened.metadata "symbol table or metadata differs from the reference output"
where
  reference (ok : Bool) := expect ok "image does not satisfy the reference layout"

private def declared (draft : ScriptPhdr.Draft) (input : Input) (b : ByteArray) (stripped : Bool) :
    ResultOf Unit := do
  let j ← match input with
    | .inl (_,.pic _) | .inl (_,.combined _) | .inl (_,.fixed _) => throw "explicit PHDRS are unsupported for PIC links"
    | .inl (r,.runtime) =>
      let spec ← ScriptPhdr.describe draft r.options true
      return ← ScriptPhdr.Metadata.audit spec r b stripped
    | .inl (r,.ordinary) =>
      let _ ← EmptyArrays.audit r b stripped
      ScriptPhdr.ordinary (some draft) r (.audit b stripped)
    | .inr p => Prod.fst <$> Arch.audit p b stripped
  ScriptPhdr.audit (← ScriptPhdr.describe draft j.options) j b

/-- A segment with only zero-filled data takes no bytes from the file, so its offset can lie behind the end. The audits
want every offset inside the file. Zeros behind the end change nothing that the loader maps. -/
private def reached (b : ByteArray) : ByteArray :=
  let offsets := (LinkFinish.programs b).filterMap fun h => if h.kind == 1 && h.filesz == 0 then some h.offset else none
  let stop := offsets.foldl max b.size
  if stop ≤ b.size+2^26 then b ++ ⟨Array.replicate (stop-b.size) 0⟩ else b

/-- A script can depend on sizes another linker chose, so placement
starts from the image under audit. -/
private def imageView (b : ByteArray) (stripped : Bool) : View where
  finish := false
  file := some b
  arch := .image b stripped
  bounds := .audit b stripped
  runtime := Frames.Audit.Script.observe b
  pie opt lower opts := do return (← Pic.Audit.scripted opt lower opts b stripped,opts)

/-- Bald computes the TLS module base in two other ways. Plan the link
again with each one if the usual instructions do not match. -/
private def recognize (job : Command.Job) (b : ByteArray) (stripped : Bool) (first : ResultOf Unit) :
    IO Unit := do
  let .error reason := first | return ()
  for gap in [0,Pic.Audit.External.blockSize b] do
    let p ← plan {job with options.moduleGap := some gap} (imageView b stripped)
    if let .inl (r,.combined opts) := p.input then
      if (Pic.Audit.External.audit opts r b stripped).isOk then return ()
  throw (IO.userError reason)

def audit (job : Command.Job) (name : String) (stripped : Bool) : IO Unit := do
  if job.finish.relocatable then throw (IO.userError "--audit is unsupported with -r")
  if job.finish.icf.isSome then throw (IO.userError "--audit is unsupported with --icf")
  let b := reached (← IO.FS.readBinFile name)
  let p ← plan job (imageView b stripped)
  p.notes.print
  if p.overlays.isEmpty && p.draft.isNone then
    match p.input with
    | .inl (r,.combined opts) =>
      if !(opts.pie && r.options.script.isSome) then
        return ← recognize job b stripped (Pic.Audit.External.audit opts r b stripped)
    | .inl (r,.runtime) =>
      return ← recognize job b stripped (do let _ ← Frames.Audit.audit r b stripped)
    | _ => pure ()
  IO.ofExcept do
    if !p.overlays.isEmpty then
      let (j,machine,flags) ← overlay p.input
      return ← Overlay.audit p.overlays j b stripped machine flags
    if let some d := p.draft then return ← declared d p.input b stripped
    match p.input with
    | .inl (_,.fixed _) =>
      throw "external static audit is unsupported with library startup files, use --check for the reference image"
    | .inl (r,.combined opts) => Pic.Audit.runtimePie opts r b stripped
    | .inl (r,.pic opts) =>
      -- PIE audits choose between the bootstrap and an external
      -- layout while the plan resolves the script.
      unless opts.pie do
        let _ ← Pic.Fixed.audit r b opts.relax stripped
    | .inl (r,.runtime) => let _ ← Frames.Audit.audit r b stripped
    | .inl (r,.ordinary) => let _ ← EmptyArrays.audit r b stripped
    | .inr p => let _ ← Arch.audit p b stripped

end LinkReference.StaticAudit
