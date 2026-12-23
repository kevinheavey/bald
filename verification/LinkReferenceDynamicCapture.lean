import DynInvocation
import LinkReferenceDynamicCollectedJob
import LinkReferenceDynamicProgramRetention

/-! Recover the object population and ordinary link job from command
arguments and saved inputs, before inspecting the output. DSO arguments
must name earlier publications in the same inventory. -/
namespace LinkReference.Dynamic.Publication.Capture
open Relr.Dynamic Relr.Elf

structure Command where
  base : Invocation.Command
  script : VersionScript
  loader : Option Name
  runpath : Name
  now : Bool
  output : OutputOptions

def Command.order (c : Command) : Selection.Order :=
  if c.base.job.opts.cmd.lld then .lld else .gnu

def Command.soname (c : Command) :=
  if c.loader.isSome then ascii "<main>" else ascii c.base.output

def script (fs : Invocation.Files) (name : String) (lld : Bool) : Except String VersionScript := do
  let some (_,b) := fs.find? (·.1 == name) | throw "missing version script"
  let some text := String.fromUTF8? b | throw "invalid version script encoding"
  VersionScript.parse text lld

def parse (r : Invocation.Request) (prior : Invocation.Files) : Except String Command := do
  let "--flavor" :: mode :: "--eh-frame-hdr" :: "-o" :: out :: gc :: policy ::
      hash :: "-z" :: time :: "-z" :: protect :: rest := r.argv | throw "bad program command"
  need (mode == "ld.lld" || mode == "ld.bfd") "unsupported driver"
  need (policy == "--as-needed" || policy == "--no-as-needed") "expected retention policy"
  need (gc == "--gc-sections" || gc == "--no-gc-sections") "expected collection policy"
  need (time == "now" || time == "lazy") "expected binding time"
  need (protect == "relro" || protect == "norelro") "expected protection policy"
  let style ← match hash with
    | "--hash-style=both" => pure HashStyle.both
    | "--hash-style=gnu" => pure HashStyle.gnu
    | "--hash-style=sysv" => pure HashStyle.sysv
    | _ => throw "expected hash style"
  let (packed,rest) := match rest with
    | "-z"::"pack-relative-relocs"::xs => (true,xs)
    | xs => (false,xs)
  let "-rpath"::path::rest := rest | throw "missing search path"
  let (name,script,interp,inputs) ← match rest with
    | "-shared"::"-soname"::name::xs => do
      let (rules,xs) ← match xs with
        | opt::tail => do
          if opt.startsWith "--version-script=" then
            let file := (opt.drop "--version-script=".length).toString
            pure (← script r.files file (mode == "ld.lld"),tail)
          else pure ({},xs)
        | [] => throw "empty shared link"
      pure (name,rules,none,xs)
    | "-pie"::"--dynamic-linker"::loader::xs => do
      let "."::"-rpath-link"::rev := xs.reverse | throw "expected the captured library directory"
      pure (out,{},some (ascii loader),rev.reverse)
    | _ => throw "expected an ordinary shared object or PIE"
  let base ← Invocation.collect (r.files++prior) mode policy out name inputs
  need (!base.job.opts.cmd.report && base.job.opts.cmd.start.isNone) "unsupported report or placement"
  need (r.files.all fun f => number f.2 0 4 != 0x464c457f || number f.2 16 2 != 3) "DSOs must come from the command graph"
  need (base.job.libraries.all fun b => prior.any (·.2 == b)) "expected earlier DSO commands"
  let base := {base with job.opts.sweep := gc == "--gc-sections"}
  return ⟨base,script,interp,ascii path,time == "now",
    {hashStyle := style, relro := protect == "relro", packRelative := packed}⟩

def Command.inputs (c : Command) (os : List ByteArray) :=
  os.map (fun b => (false,InputFile.raw b)) ++
    c.base.job.libraries.map (fun b => (c.base.job.opts.asNeeded,InputFile.raw b))

def Command.prepare (c : Command) (os : List ByteArray) (prior : Invocation.Files) :
    Except String (Selection.Inputs × Job) := do
  let runtime := (prior.filter fun (_,b) => !c.base.job.libraries.contains b).map fun (n,b) =>
    InputFile.mk b (some (ascii n))
  let xs := c.inputs os
  if c.base.job.opts.sweep then
    return ← GcOrdinary.prepare c.order xs runtime c.soname none c.loader c.now
      (some c.runpath) c.script .ordinary c.output false false
  let fs ← Selection.prepare c.order xs runtime none [] c.script
  return (fs,← prepareMany c.soname none c.loader fs.objects fs.direct fs.runtime c.now
    (some c.runpath) c.script .ordinary c.output (scope := fs.scope c.order))

/-- An unconditionally retained list bypasses the as-needed pass
in the linker. Still derive its occurrence identities for the MIR. -/
def candidates (c : Command) (os : List ByteArray) (fs : Selection.Inputs) :=
  match fs.selection with
  | some ds => Except.ok ds
  | none => Selection.candidates c.order (c.inputs os) none [] c.script

def objects (c : Command) (x : Link.Input) :=
  (Link.population c.base.job.opts.cmd x).mapM fun f =>
    match x.bodies[f.id-1]? with
    | some b => Except.ok b
    | none => Except.error "bad selected ordinal"

structure Plan (r : Invocation.Request) (prior : Invocation.Files) where
  command : Command
  parsed : parse r prior = .ok command
  groups : ProofInput.Groups
  archives : command.base.job.archives.mapM (ProofInput.readGroup command.base.job.opts.cmd.lld) = .ok groups
  input : Link.Input
  inventory : ProofInput.input command.base.job groups = .ok input
  agreed : !command.base.job.opts.cmd.lld || Link.agreement command.base.job.opts.cmd input
  chosen : List ByteArray
  selected : objects command input = .ok chosen
  files : Selection.Inputs
  job : Job
  planned : command.prepare chosen prior = .ok (files,job)
  same : files.objects = chosen
  libraries : List Selection.Library
  uses : candidates command chosen files = .ok libraries
  fits : libraries.length ≤ 2^32
  predicted : (Selection.selected libraries).map Selection.Library.soname = job.needed

def predict (r : Invocation.Request) (prior : Invocation.Files) : Except String (Plan r prior) := do
  let ⟨c,pr⟩ ← Extended.witness (parse r prior)
  let ⟨gs,ar⟩ ← Extended.witness (c.base.job.archives.mapM (ProofInput.readGroup c.base.job.opts.cmd.lld))
  let ⟨x,inv⟩ ← Extended.witness (ProofInput.input c.base.job gs)
  let ⟨bs,sel⟩ ← Extended.witness (objects c x)
  let ⟨(fs,j),made⟩ ← Extended.witness (c.prepare bs prior)
  let ⟨ds,cs⟩ ← Extended.witness (candidates c bs fs)
  if ok : (!c.base.job.opts.cmd.lld || Link.agreement c.base.job.opts.cmd x) ∧
      fs.objects = bs ∧ ds.length ≤ 2^32 ∧ (Selection.selected ds).map Selection.Library.soname = j.needed then
    return ⟨c,pr,gs,ar,x,inv,ok.1,bs,sel,fs,j,made,ok.2.1,ds,cs,ok.2.2.1,ok.2.2.2⟩
  throw "archive population or dependency prediction differs"

end LinkReference.Dynamic.Publication.Capture
