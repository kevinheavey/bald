import LinkReferenceArchArchive

/-! Carry input names through ordered search only when a script asks for
them. Use the very same extraction trace as the regular linker. -/
namespace LinkReference.ScriptOrigins
open LinkObjects LinkResolve Relr.Elf Relr.Dynamic

private def label (b : ByteArray) : ResultOf String := do
  let some name := String.fromUTF8? b | throw "invalid UTF-8 archive member label"
  return name

def regular (b : ByteArray) (names : Ar.LongNames) : Nat → Nat → ResultOf (List String)
  | 0,pos => do
    need (pos == b.size) "invalid archive member list"
    return []
  | fuel+1,pos => do
    if pos == b.size then return []
    let (_,next,n) ← Ar.headerAt b pos (.member names)
    return (← label n) :: (← regular b names fuel next)

def memberPath (path : String) (fs : Thin.Files) (h : Thin.Header) : ResultOf String := do
  if let some pos := h.origin then
    let some b := fs.lookup h.path | throw "missing nested archive"
    let (names,_) ← Ar.memberStart b (← Thin.firstMember b)
    let (_,_,name) ← Ar.headerAt b pos (.member names)
    return ← label name
  let file := System.FilePath.mk h.path
  if file.isAbsolute then return h.path
  let some parent := (System.FilePath.mk path).parent | return h.path
  return (parent / file).toString

/-- Thin archives can reference a file more than once, including objects
at different offsets in a single nested archive. Visit every header. -/
def archiveNames (path : String) : Archive → ResultOf (List String)
  | .regular b => do
    let (names,start) ← Ar.memberStart b (← Thin.firstMember b)
    regular b names ((b.size-start)/60) start
  | .bsd b => do
    let d ← Bsd.directory b true
    (← Bsd.rows b d).mapM fun h => label h.label
  | .thin b fs => do
    let d ← Thin.directory b true
    (← Thin.positions b d).mapM fun pos => do
      memberPath path fs (← Thin.header b d.names pos)

def origins (paths : List String) (xs : List Whole.Input) : ResultOf (List Script.Origin) := do
  need (paths.length == xs.length) "missing script input path"
  let rows ← (paths.zip xs).mapM fun (path,x) => do
    match x with
    | .object _ => return [Script.Origin.mk path none]
    | .archive a => return (← archiveNames path a).map (fun n => ⟨path,some n⟩)
  return rows.flatten

abbrev Named := List (ByteArray × Script.Origin)

def pick (base : Nat) (labels : List Script.Origin) : Sequence.Pick Named :=
  fun files picked => do
    need (files.length == labels.length) "invalid archive member count"
    picked.mapM (Sequence.member base (files.zip labels))

structure Target where
  backend : Option Arch.Backend := none
  mode : ReadMode := .reference

def closeGroup (t : Target) (opt : LinkOptions) (reg : List ByteArray) (libs : List Archive)
    (labels : List Script.Origin) : ResultOf Named :=
  match t.backend with
  | some arch => Arch.search arch opt reg libs (pick reg.length labels)
  | none => Sequence.search opt reg libs t.mode (pick reg.length labels)

/-- Closed groups contribute members in extraction order. With a final
lazy group the source slots remain in physical archive order instead. -/
def lower (t : Target) (opt : LinkOptions) (gc : Bool) (reg : Named) (paths : List String) :
    List Sequence.Stage → ResultOf Request
  | [] => do
    need paths.isEmpty "unexpected script input path"
    let slots := reg.map (some ∘ Prod.snd)
    return ⟨reg.map Prod.fst,[],gc,{opt with origins := slots.toArray},.code⟩
  | .required xs::tail => do
    let reader := (t.backend.map (Arch.reader · opt)).getD (@unitFile)
    let more ← Whole.expand reg.length xs t.mode reader
    let labels ← origins (paths.take xs.length) xs
    need (more.length == labels.length) "invalid whole archive member count"
    lower t opt gc (reg ++ more.zip labels) (paths.drop xs.length) tail
  | .mixed items::tail => do
    let files := Sequence.inputs items
    let labels ← origins (paths.take files.length) files
    let add := pick reg.length labels
    let more ← match t.backend with
      | some arch => Sequence.mixed opt (reg.map Prod.fst) items t.mode (Arch.reader arch opt) Arch.Got.supply add
      | none => Sequence.mixed opt (reg.map Prod.fst) items t.mode indexUnit id add
    lower t opt gc (reg ++ more) (paths.drop files.length) tail
  | .group libs::tail => do
    let labels ← origins (paths.take libs.length) (libs.map Whole.Input.archive)
    let remaining := paths.drop libs.length
    if t.backend.isNone && tail.isEmpty then
      need remaining.isEmpty "unexpected script archive path"
      let slots := (reg.map Prod.snd ++ labels).map some
      return ⟨reg.map Prod.fst,libs,gc,{opt with origins := slots.toArray},.code⟩
    let more ← closeGroup t opt (reg.map Prod.fst) libs labels
    lower t opt gc (reg ++ more) remaining tail

/-- An unqualified literal file refers to an input path. Unlike a
wildcard it cannot silently name a nonexistent input (for example, a
misspelled data directive parsed as a file specification). -/
def needed (opt : LinkOptions) (paths : List String) : ResultOf Bool := do
  let some cs := opt.script.bind Script.script | return false
  if !Script.qualified cs then return false
  for a in Script.selectors cs do
    let .select s := a | continue
    let some (.files f _) := s.scope | continue
    let .file (.exact name) := f.file | continue
    need (paths.contains name) s!"unsupported script input {name}"
  return true

def ordinary (opt : LinkOptions) (gc : Bool) (paths : List String)
    (stages : List Sequence.Stage) (mode : ReadMode) : ResultOf Request := do
  let stages := if opt.script.isSome && opt.archiveMode == .gnu then
      stages ++ [.required []]
    else stages
  if ← needed opt paths then lower {mode} opt gc [] paths stages
  else Sequence.lower opt gc [] stages mode

def architecture (arch : Arch.Backend) (opt : LinkOptions) (paths : List String)
    (stages : List Sequence.Stage) : ResultOf (List ByteArray × LinkOptions) := do
  if !(← needed opt paths) then return (← Arch.lower arch opt [] stages,opt)
  let r ← lower {backend := some arch} opt false [] paths stages
  return (r.regular,r.options)

end LinkReference.ScriptOrigins
