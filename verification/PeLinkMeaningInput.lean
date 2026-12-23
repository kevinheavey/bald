import PeLinkGather
import CoreLinkSearch
import PeLinkImageRuntime

/-! The command line and the input files of a link that some linker has done.
This adds to the readers of our own linker what only a checker needs so far:
libraries, exports, delayed imports and the other machines. Options that
say nothing about the program are ignored, such as those for debug files. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Std

/-- A name that the command line, a definition file or an object exports. -/
structure Ask where
  name : String
  /-- What it stands for: a symbol, or a name in another DLL. -/
  target : ExportTarget ⊕ String
  ordinal : Option Nat := none
  /-- The DLL exports only the ordinal. -/
  nameless : Bool := false
  /-- An object file or `/export` gave the name, as i386 symbols have it. -/
  decorated : Bool := false
  deriving Repr

/-- The name that others import. LLD leaves only `__stdcall` names of i386 as they are. -/
def Ask.plain (a : Ask) (style : Style) (m : Machine) : Ask :=
  if a.decorated && style == .microsoft && m == .i386 && a.name.startsWith "_" && !a.name.contains '@' then
    {a with name := (a.name.drop 1).toString} else a

instance : Inhabited Ask := ⟨⟨"",.inr "",none,false,false⟩⟩

structure Options where
  job : Job
  library : Bool := false
  noEntry : Bool := false
  exports : List Ask := []
  /-- Export every definition of the command line's own objects. MinGW does this
  if nothing else says what to export. -/
  exportAll : Bool := false
  /-- Names that this leaves out. -/
  excluded : List String := []
  /-- DLLs that are loaded at the first call, in lower case. -/
  delayed : List String := []
  /-- What the DLL calls itself. -/
  title : Option String := none
  /-- Functions and constants with equal contents may share an address. -/
  folds : Bool := false
  /-- The command gives the address of the image. -/
  based : Bool := false
  /-- GNU ld, and not one that only takes its options. -/
  bfd : Bool := false
  /-- Later links may patch the file, so there can be room for more between the parts of a table. -/
  incremental : Bool := false
  deriving Inhabited

/-- The machine of the output, once the inputs are read. -/
def Options.machine (o : Options) : Machine := o.job.target

/-! ## Exports -/

private def readOrdinal (s : String) : Result Nat := match s.toNat? with
  | some n => .ok n
  | none => .error s!"invalid ordinal {s}"

/-- `NAME[=TARGET]`. A target with a dot is in another DLL. -/
private def readTarget (s : String) : Ask :=
  match s.splitOn "=" with
  | [name,target] =>
    ⟨name,if (target.splitOn ".").length > 1 && !target.startsWith "." then .inl (.forward target) else .inr target,none,false,false⟩
  | _ => ⟨s,.inr s,none,false,false⟩

/-- The value of `/export`. None for one that only import libraries mention. -/
def readExport (s : String) : Result (Option Ask) := do
  let first::rest := s.splitOn "," | return none
  let mut ask := {readTarget first with decorated := true}
  for r in rest do
    if r.startsWith "@" then ask := {ask with ordinal := some (← readOrdinal (r.drop 1).toString)}
    else match r.toLower with
      | "noname" => ask := {ask with nameless := true}
      | "data" | "constant" | "private" => pure ()
      | _ => throw s!"unsupported export {s}"
  return some ask

/-- Words of a line, where `=` and a quoted name are words too. -/
private def wordsOf (line : String) : List String :=
  let rec go (quoted : Bool) (word : List Char) (out : List String) : List Char → List String
    | [] => (if word.isEmpty then out else String.ofList word.reverse :: out).reverse
    | c::cs =>
      let done := if word.isEmpty then out else String.ofList word.reverse :: out
      if c == '"' then go (!quoted) word out cs
      else if quoted then go quoted (c::word) out cs
      else if c == ';' then done.reverse
      else if c.isWhitespace then go false [] done cs
      else if c == '=' then go false [] ("=" :: done) cs
      else go false (c::word) out cs
  go false [] [] line.toList

private def exportLine (style : Style) : List String → Result Ask
  | name::rest => do
    let (ask,rest) := match rest with
      | "="::target::rest => (readTarget s!"{name}={target}",rest)
      | rest => (readTarget name,rest)
    let rec flags (ask : Ask) : List String → Result Ask
      | [] => .ok ask
      | "="::"="::_::rest => flags ask rest
      | "@"::n::rest => do flags {ask with ordinal := some (← readOrdinal n)} rest
      | w::rest =>
        if w.startsWith "@" then do flags {ask with ordinal := some (← readOrdinal (w.drop 1).toString)} rest
        else if w == "NONAME" then flags {ask with nameless := true} rest
        else if ["DATA","CONSTANT","PRIVATE"].contains w then flags ask rest
        else .error s!"unsupported export {name} {w}"
    let ask ← flags ask rest
    -- GNU ld drops the suffix of a function that pops its arguments only on request.
    let _ := style
    return ask
  | [] => .error "empty export"

/-- A module definition file. -/
def Options.define (o : Options) (text : String) : Result Options := do
  let mut o := o
  let mut inside := false
  for line in text.splitOn "\n" do
    match wordsOf line with
    | [] => pure ()
    | "EXPORTS"::rest =>
      inside := true
      if !rest.isEmpty then o := {o with exports := o.exports ++ [← exportLine o.job.style rest]}
    | "LIBRARY"::rest =>
      inside := false
      o := {o with library := true, title := rest.head?.map fun n => if (n.splitOn ".").length > 1 then n else n ++ ".dll"}
    | "NAME"::rest => inside := false; o := {o with title := rest.head? <|> o.title}
    | words =>
      if !inside then throw s!"unsupported statement in a definition file: {" ".intercalate words}"
      o := {o with exports := o.exports ++ [← exportLine o.job.style words]}
  return o

/-! ## Options

Everything that `PeLinkOptions` refuses and this understands is taken out of
the arguments. The rest goes there. -/

/-- Operands that stand for the ends of a group. No path is like them. -/
def opens : String := "(\n"
def closes : String := ")\n"

/-- What remains to be parsed, and the definition files to read. -/
structure Split where
  options : Options
  rest : List String := []
  definitions : List String := []

private def gnuIgnored : List String :=
  ["kill-at","enable-auto-image-base","disable-auto-image-base","insert-timestamp","build-id","strip-all-symbols","verbose","v","t","trace",
   "k","leading-underscore","no-leading-underscore","no-demangle","demangle","incremental","no-incremental","appcontainer"]
private def gnuIgnoredValues : List String := ["Map","pdb","threads","reproduce","error-limit","mllvm","Xlink","dependency-file","implib","out-implib"]

private def Options.lower (o : Options) (names : List String) : Options := {o with delayed := o.delayed ++ names.map (·.toLower)}

private partial def splitGnu (s : Split) : List String → Result Split
  | [] => .ok s
  | arg::rest => do
    let keep := fun (s : Split) => splitGnu {s with rest := arg::s.rest} rest
    if !arg.startsWith "-" then
      return ← if arg.toLower.endsWith ".def" then splitGnu {s with definitions := s.definitions ++ [arg]} rest else keep s
    let bare := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
    let key::more := bare.splitOn "=" | keep s
    let value := if more.isEmpty then none else some ("=".intercalate more)
    -- The value of an option is in the same argument or in the next.
    let taking := fun (f : String → Result Options) => do match value, rest with
      | some v, _ => splitGnu {s with options := ← f v} rest
      | none, v::rest => splitGnu {s with options := ← f v} rest
      | none, [] => throw s!"option {arg} needs a value"
    let o := s.options
    let set := fun o => splitGnu {s with options := o} rest
    match key, value with
    | "(", none | "start-group", none => if o.bfd then splitGnu {s with rest := opens::s.rest} rest else set o
    | ")", none | "end-group", none => if o.bfd then splitGnu {s with rest := closes::s.rest} rest else set o
    | "shared", none | "dll", none | "Bshareable", none => set {o with library := true}
    | "export-all-symbols", none => set {o with exportAll := true}
    | "exclude-symbols", _ => taking fun v => .ok {o with excluded := o.excluded ++ v.splitOn ","}
    | "delayload", _ => taking fun v => .ok (o.lower [v])
    | "icf", some v => splitGnu {s with options := {o with folds := v != "none"}, rest := "--icf=none"::s.rest} rest
    | "guard-cf", _ | "guard-longjmp", _ => throw s!"unsupported option {arg}"
    | _, _ =>
      if gnuIgnored.contains key then set o
      else if gnuIgnoredValues.contains key then taking fun _ => .ok o
      else match rest with
        -- Keep a separate value with its option, since it may look like another one.
        | v::rest => if ["e","entry","u","undefined","o","L","l","plugin","image-base"].contains bare then
            splitGnu {s with rest := v::arg::s.rest} rest else keep s
        | [] => keep s

private def windowsIgnored : List String :=
  ["debug","map","mapinfo","manifest","manifestuac","manifestfile","manifestdependency","manifestinput","lldmap","implib","release",
   "build-id","debugtype","opt:lldtailmerge","order","call-graph-profile-sort","stub","noexp","noimplib","functionpadmin","lldmingw",
   "auto-import","runtime-pseudo-reloc","demangle","pdbstream","pdbsourcepath","swaprun","reproduce","linkrepro","delay","driver","emitpogophaseinfo"]

private def splitWindows (s : Split) (arg : String) : Result Split := do
  let o := s.options
  let keep := {s with rest := arg::s.rest}
  if !(arg.startsWith "/" || arg.startsWith "-") then return keep
  -- `lld-link` also takes some options with two dashes, and Bald others.
  let (name,value) := splitOption (if arg.startsWith "--" then (arg.drop 1).toString else arg)
  match name, value with
  | "dll", none => return {s with options := {o with library := true}}
  | "noentry", none => return {s with options := {o with noEntry := true}}
  | "export", some v => return {s with options := {o with exports := o.exports ++ (← readExport v).toList}}
  | "def", some v | "deffile", some v => return {s with definitions := s.definitions ++ [v]}
  | "delayload", some v => return {s with options := o.lower [v]}
  | "guard", some v => if v.toLower == "no" then return keep else throw s!"unsupported option {arg}"
  | "stats", none | "no-fork", none => return s
  | "debug", some "dwarf" => return keep
  | "opt", some v =>
    let folds := (v.toLower.splitOn ",").foldl (fun on w =>
      if w == "icf" || w == "safeicf" || w.startsWith "icf=" then true else if w == "noicf" then false else on) o.folds
    return {s with options := {o with folds}, rest := (if v.toLower.startsWith "lldtailmerge" || v.toLower.startsWith "nolldtailmerge" then [] else [arg]) ++ s.rest}
  | _, _ => return if windowsIgnored.contains name then s else keep

def parseOptions (style : Style) (bfd visual : Bool) (args : List String) : Result (Options × List String) := do
  -- `lld-link` folds equal functions unless it writes debug information.
  let debugs := args.any fun a => ["/debug","-debug"].contains a.toLower || (a.toLower.startsWith "/debug:" || a.toLower.startsWith "-debug:") && !a.toLower.endsWith ":none"
  let incremental := args.any fun a => ["/incremental","-incremental","--incremental"].contains a.toLower
  let patches := visual && incremental
  -- Microsoft's linker folds them whenever it drops what is unused.
  let drops := args.foldl (init := !debugs && !patches) fun on a =>
    if !(a.toLower.startsWith "/opt:" || a.toLower.startsWith "-opt:") then on else
      (a.toLower.drop 5).toString.splitOn "," |>.foldl (init := on) fun on w => if w == "ref" then true else if w == "noref" then false else on
  let start : Split := ⟨{bfd, incremental, job := style.job, folds := style == .microsoft && if visual then drops else !debugs},[],[]⟩
  let s ← match style with
    | .gnu => splitGnu start args
    | .microsoft => args.foldlM splitWindows start
  let o := s.options
  let rest := s.rest.reverse
  -- With `/debug` alone nothing is left out or folded, and for Microsoft's linker with `/incremental` too.
  let rest := if style == .microsoft && (debugs || patches) then "/opt:noref"::rest else rest
  let j ← finish (← parse style rest)
  -- `Gathered.referent` finds data of DLLs itself.
  return ({o with job := {j with automatic := false}, based := j.base != 0},s.definitions)

/-- One word of a `.drectve` section. -/
def Options.directive (o : Options) (arg : String) : Result Options := do
  let (name,value) := splitOption arg
  match name, value with
  | "export", some v => return {o with exports := o.exports ++ (← readExport v).toList}
  | "exclude-symbols", some v => return {o with excluded := o.excluded ++ v.splitOn ","}
  | "guardsym", _ | "guard", _ | "defaultlib", none => return o
  | _, _ => return {o with job := ← Link.directive o.job arg}

/-! ## Files -/

/-- The import records that a library for a DLL would have. MinGW linkers take the DLL itself. -/
def importsOf (path : String) (b : ByteArray) : Result (Array Input) := do
  let ⟨v,_⟩ ← inspect b
  let some library := v.exportName | throw s!"{path} exports nothing"
  return v.exports.flatMap fun x => (x.names.map fun name =>
    let code := match x.target with
      | .address a => v.regions.any fun r => r.execute && r.address ≤ a && a < r.address+r.size
      | .forward _ => true
    Input.import ⟨path,v.machine,library,v.machine.decorate name,if code then .code else .data,.named name 0⟩).toArray

def readFile [Disk m] (path : String) (b : ByteArray) (whole : Bool) : m Input := do
  if (b.extract 0 2).toList == [0x4d,0x5a] then return .archive path (← Disk.lift (label path (importsOf path b))) whole
  readInput path b whole

/-- Names that every link defines, as C spells them. -/
def madeNames : List String :=
  ["__ImageBase","__image_base__","_image_base__","__RUNTIME_PSEUDO_RELOC_LIST__","__RUNTIME_PSEUDO_RELOC_LIST_END__",
   "__safe_se_handler_table","__safe_se_handler_count"]

/-- The first file of each link. MinGW's lists of constructors are sections like any
other. The section of the first symbols is only a mark: `Thing.made` says what they are. -/
def ownFile (style : Style) (m : Machine) : ObjectFile :=
  let file := linker style m
  let bare := fun (name : String) => if m = .i386 then (name.drop 1).toString else name
  let w := m.width
  let word := fun (n : Nat) (s : Section) => {s with size := w, align := some w, data := le w (if n = 0 then 0 else 2^(8*w)-1)}
  let list := ".ctors .ctors.~ .dtors .dtors.~".splitOn " "
  let sections := (file.sections.filter fun s => s.name == Link.headers || list.contains s.name).map fun s =>
    if s.name == Link.headers then s else word (if s.name.endsWith "~" then 0 else 1) s
  let global := fun name location => (⟨m.decorate name,location,0,2,false,none⟩ : Symbol)
  let lists := if style == .gnu then
      [global "__CTOR_LIST__" (.inside 1),global "___CTOR_LIST__" (.inside 1),
       global "__DTOR_LIST__" (.inside 3),global "___DTOR_LIST__" (.inside 3)] else []
  let plain := file.symbols.filter fun s => s.location == .absolute && !madeNames.contains (bare s.name)
  ⟨"<linker>",none,sections,(madeNames.map (global · (.inside 0)) ++ lists).toArray ++ plain.map fun s => {s with name := m.decorate (bare s.name)},[],0,#[]⟩

/-- The function that loads a DLL late. The C runtime defines it. -/
def Options.helper (o : Options) : String :=
  o.machine.decorate (if o.machine = .i386 then "__delayLoadHelper2@8" else "__delayLoadHelper2")

/-- Everything that a link starts from, once names are resolved. -/
structure Gathered where
  options : Options
  /-- The symbol of the entry point, if there is one. -/
  entry : Option String
  resolved : Resolved
  deriving Inhabited

/-- The entry point and subsystem. -/
def Options.start (o : Options) (j : Job) (inputs : List Input) : Result (Option String × Nat) := do
  let subsystem := if j.style == .gnu then 3 else 2
  if o.noEntry then return (none,j.subsystem.getD subsystem) else
  if o.library then
    let usual := match j.style, j.target with
      | .gnu, .i386 => "DllMainCRTStartup@12"
      | .gnu, _ => "DllMainCRTStartup"
      | .microsoft, .i386 => "_DllMainCRTStartup@12"
      | .microsoft, _ => "_DllMainCRTStartup"
    Link.start {j with entry := some (j.entry.getD usual), subsystem := some (j.subsystem.getD subsystem)} inputs
  else Link.start j inputs

/-- The spelling of a name in object files: with the underscore of i386, and there
perhaps with the size of the arguments. -/
def spelling (m : Machine) (known : String → Bool) (names : List String) (name : String) : String :=
  if known name || m ≠ .i386 then name else
    let plain := "_" ++ name
    if known plain then plain else (names.find? fun n => n.startsWith (plain ++ "@")).getD plain

/-- For GNU ld a name on the command line needs a definition even if objects can do without. -/
def Options.strengthen (o : Options) (lenient : List String) : Input → Input
  | .object f => .object { f with symbols := f.symbols.map fun s =>
      if o.bfd && s.weak.isSome && o.job.roots.contains s.name && !lenient.contains s.name then {s with weak := none} else s }
  | x => x

private def missing (r : Resolved) : List String := r.table.undefined

/-- A file that GNU ld may load. -/
structure Candidate where
  file : Input
  /-- Load it even if nothing needs it. -/
  whole : Bool
  /-- The names by which the library lists it. -/
  names : List String
  /-- The library, and the position in it. -/
  id : String × Nat

/-- What GNU ld loads. It goes through each library where the command names it, and through a
group until that gives nothing more. A name that is still missing afterwards is an error for it. Bald then
looks in all libraries. -/
def bfdSearch : Search (Resolved × HashSet (String × Nat)) Candidate where
  wants | (r,loaded), x => x.whole || !loaded.contains x.id && x.names.any fun name =>
    -- Unlike LLD, it takes a definition from a library over the fallback of a weak external.
    let open_ := fun name => (r.table.find? name).any fun g => g.chosen.all (·.claim matches .fallback) && g.strict
    open_ name || name.startsWith "__imp_" && open_ (name.drop 6).toString && !(r.table.find? name).any (·.chosen.isSome)
  load | (r,loaded), x => return (← r.load x.file,loaded.insert x.id)

/-- Files between the ends of groups. -/
private def grouped (all : List (List α)) (now : Option (List α)) : List (α ⊕ Bool) → List (List α)
  | [] => (match now with | some g => g.reverse::all | none => all).reverse
  | .inl x :: rest => match now with
    | some g => grouped all (some (x::g)) rest
    | none => grouped ([x]::all) none rest
  | .inr open_ :: rest => grouped (match now with | some g => g.reverse::all | none => all) (if open_ then some [] else none) rest

def gatherBfd [Disk m] (rules : Rules m) (added : Machine → ObjectFile) (j : Job) : m Link.Gathered := do
  let mut cache : HashMap String Input := {}
  let mut found : List (Input ⊕ Bool) := []
  for o in j.inputs do
    let whole := match o with
      | .file _ w | .library _ _ w => w
    if let .file path _ := o then
      if path == opens || path == closes then found := .inr (path == opens) :: found; continue
    let path ← Link.find j o
    let x ← match cache[path]? with
      | some x => pure x
      | none => rules.read path (← Disk.read path) false
    cache := cache.insert path x
    found := .inl (match x with | .archive p ms _ s => .archive p ms whole s | x => x) :: found
  let files := found.reverse
  let inputs := files.filterMap (·.getLeft?)
  let machine := j.machine <|> (inputs.findSome? fun
    | .object o => o.machine
    | _ => none)
  let j ← Disk.lift (j.settle (machine.getD .x64))
  let (entry,subsystem) ← Disk.lift (rules.start j inputs)
  let members := fun (path : String) (ms : Array Input) (whole sorted : Bool) =>
    -- The sorted index of a Windows library lists only the first member with a name.
    (ms.foldl (init := (([] : List Candidate),({} : HashSet String))) fun (l,seen) x =>
      let names := if sorted then x.names.filter (!seen.contains ·) else x.names
      (⟨x,whole,names,path,l.length⟩::l,if sorted then seen.insertMany names else seen)).1.reverse
  let pool : Input → List Candidate := fun
    | .archive path ms whole sorted => members path ms whole sorted
    | x => [⟨x,true,[],"",0⟩]
  let groups := grouped [] none (files.map (·.map pool id))
  let r ← Disk.lift (do (← ({} : Resolved).load (.object (added j.target))).ask (j.roots.toList ++ entry.toList))
  let (r,loaded) ← Disk.lift (bfdSearch.run (r,{}) groups)
  let libraries := files.filterMap fun
    | .inl (.archive path ms false sorted) => some (members path ms false sorted)
    | _ => none
  let r ← if (r.table.undefined).isEmpty then pure r else
    Disk.lift do return (← bfdSearch.run (r,loaded) [libraries]).1
  let c : Choosing := {resolved := r, alternates := j.alternates.toList, guessed := fun _ => j.target == .i386 && j.conventions}
  let (c,_) ← Disk.lift (c.substitute (c.alternates ++ c.guesses))
  let k ← Disk.lift (rules.directed j c.resolved)
  return ⟨{k with subsystem := some subsystem},entry,c.resolved⟩

def Options.gather [Disk m] (o : Options) : m Gathered := do
  -- Directives add options, which a job has no room for. They are read again at the end.
  let quiet := fun (j : Job) (r : Resolved) => do
    let o ← r.files.foldlM (init := {o with job := j}) fun o => fun
      | .object f => label f.path ((f.directives.flatMap Command.splitWindows).foldlM Options.directive o)
      | .import _ => .ok o
    return o.job
  let rules := fun (lenient : List String) => (⟨o.start,quiet,fun path b whole => do
    return o.strengthen lenient (← readFile path b whole)⟩ : Rules m)
  let own := ownFile o.job.style
  let gatherWith := if o.bfd then gatherBfd else Link.gatherWith
  let first ← gatherWith (rules []) own o.job
  let lenient := if o.bfd then (missing first.resolved).filter o.job.roots.contains else []
  let rules := rules lenient
  let first ← if lenient.isEmpty then pure first else gatherWith rules own o.job
  let all ← Disk.lift (first.resolved.files.foldlM (init := {o with job := first.job}) fun o => fun
    | .object f => (f.directives.flatMap Command.splitWindows).foldlM Options.directive o
    | .import _ => .ok o)
  let known := fun n => (first.resolved.table.find? n).any (·.chosen.isSome)
  let names := first.resolved.table.globals.toList.map (·.name)
  let all := {all with job := first.job}
  let spell := spelling all.machine known names
  -- MinGW finds data of a DLL under the name of its address slot.
  let slots := if o.job.style == .gnu then (missing first.resolved).map ("__imp_" ++ ·) else []
  let asked := all.exports.filterMap fun a => a.target.getRight?.map spell
  let helper := if all.delayed.isEmpty then [] else [all.helper]
  let more := (slots ++ asked ++ helper).filter (!known ·)
  let final ← if more.isEmpty then pure first else gatherWith rules own {o.job with roots := o.job.roots ++ more.toArray}
  let exports := all.exports.map fun a => {a.plain o.job.style all.machine with target := a.target.map id spell}
  let job := if o.library && !o.based then
      {final.job with base := if final.job.target = .i386 then 0x10000000 else 0x180000000} else final.job
  let job ← Disk.lift (movable job)
  return ⟨{all with job, exports, folds := all.folds},final.entry,final.resolved⟩

/-- Read the inputs of the link that `args` describes. With `bfd` they are for GNU ld and with `visual` for Microsoft's
linker, where LLD would read them differently. -/
def load [Disk m] (style : Style) (bfd visual : Bool) (searches args : List String) : m Gathered := do
  let args ← Command.expand (if style == .gnu then .gnu else .windows) 16 args
  let (o,definitions) ← Disk.lift (parseOptions style bfd visual args)
  let mut o := {o with job.searches := o.job.searches ++ searches.toArray}
  for path in definitions do
    o ← Disk.lift (label path (o.define (← Disk.text path)))
  let g ← o.gather
  let limit := if !bfd then 32 else if g.options.job.target == .x64 then 16 else 4
  return {g with resolved.files := lowerCommons limit g.options.job.alignments g.resolved.table g.resolved.files}

end PeLink.Meaning
