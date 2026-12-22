import LinkHistoryDynamicAgreement

/-! Parse the actual argv emitted by the instrumented driver for the
canonical LLD test commands. Runtime-only snapshots are a separate
loader input. Direct and transitive native DSOs must be the preceding
publications of their respective paths. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind casesToCheck)
open Relr.Elf

def name (key : Nat) := s!"lib{key}.so"

def keyOf (s : String) : Except String Nat := do
  let some i := ((s.drop 3).dropEnd 3).toString.toNat? | throw "bad library key"
  need (decide (0 < i ∧ s = name i)) "expected canonical DSO path"
  return i

structure Invocation where
  args : List String
  read : String → Option ByteArray
  runtime : List Nat

private def file (v : Invocation) (s : String) : Except String ByteArray :=
  match v.read s with
  | some b => .ok b
  | none => .error "missing input snapshot"

private def inputs (v : Invocation) : Bool → List String → Except String (List Input)
  | _, [] => .ok []
  | _, "--as-needed" :: rest => inputs v true rest
  | _, "--no-as-needed" :: rest => inputs v false rest
  | asNeeded, x :: rest => do
    let head ← if x.endsWith ".o" then do pure (Input.object (← file v x))
      else do pure (Input.library (← keyOf x) asNeeded)
    return head :: (← inputs v asNeeded rest)

def Invocation.requestStarting (v : Invocation) (first : String) : Except String Request := do
  let "--no-fork"::"--threads=1"::"--stats"::"--incremental"::"--build-id=none"::
    "--eh-frame-hdr"::"-z"::mode::"-z"::protection::hash::tags::args := v.args
    | throw "unknown dynamic invocation"
  let now ← match mode with
    | "now" => pure true | "lazy" => pure false | _ => throw "unknown binding time"
  let relro ← match protection with
    | "relro" => pure true | "norelro" => pure false | _ => throw "unknown protection"
  let hashStyle ← match hash with
    | "--hash-style=gnu" => pure HashStyle.gnu
    | "--hash-style=sysv" => pure HashStyle.sysv
    | "--hash-style=both" => pure HashStyle.both
    | _ => throw "unknown hash style"
  let newDtags ← match tags with
    | "--enable-new-dtags" => pure true | "--disable-new-dtags" => pure false
    | _ => throw "unknown tag style"
  let (packRelative,args) := match args with
    | "-z"::"pack-relative-relocs"::rest => (true,rest)
    | _ => (false,args)
  let (runpath,args) := match args with
    | "-rpath"::p::rest => (some (ascii p),rest)
    | _ => (none,args)
  let (binding,args) := match args with
    | "-Bsymbolic"::rest => (LocalBinding.all,rest)
    | "-Bsymbolic-functions"::rest => (LocalBinding.functions,rest)
    | _ => (LocalBinding.ordinary,args)
  let (dst,soname,interp,args) ← match args with
    | "-pie"::"--dynamic-linker"::loader::rest =>
      pure (0,ascii "<main>",some (ascii loader),rest)
    | "-shared"::"-soname"::s::rest => do
      pure (← keyOf s,ascii s,none,rest)
    | _ => throw "missing DSO or PIE mode"
  let (script,args) ← match args with
    | "--version-script"::path::rest => do
      let some text := String.fromUTF8? (← file v path) | throw "invalid version map"
      pure (← VersionScript.parse text true,rest)
    | _ => pure (({} : VersionScript),args)
  let "-o"::"warm"::head::rest := args | throw "missing main input or output"
  need (head == first) "unexpected first input"
  let objects ← inputs v false (head::rest)
  return {
    dst,soname,inputs := objects,runtime := v.runtime,interp,now,runpath,
    script,binding,output := {hashStyle,newDtags,relro,packRelative}}

def Invocation.request (v : Invocation) := v.requestStarting "main.o"

def keys (r : Request) :=
  (r.inputs.filterMap fun x => match x with
    | .object _ => none
    | .library key _ => some key) ++ r.runtime

def Current (s : Project) (v : Invocation) (r : Request) :=
  ∀ i ∈ keys r, (s.native i).isSome = true ∧
    (s.native i).map ByteArray.data = (v.read (name i)).map ByteArray.data

instance (s v r) : Decidable (Current s v r) := by
  unfold Current
  infer_instance

end LinkHistoryDynamic
