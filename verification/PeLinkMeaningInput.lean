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
  /-- What only import libraries need: `data`, `constant` and `private`, in this order. -/
  marks : List String := []
  /-- Only an object asks for it. -/
  directive : Bool := false
  deriving Repr

def Ask.wish (a : Ask) : Wish :=
  let (target,forward) := match a.target with
    | .inl (.forward t) => (t,true)
    | .inl (.address n) => (toString n,true)
    | .inr s => (s,false)
  ⟨a.name,target,forward,a.ordinal,a.nameless,a.marks,a.directive⟩

def Ask.mark (a : Ask) (word : String) : Ask := {a with marks := ["data","constant","private"].filter fun m => m == word || a.marks.contains m}

/-- The name that others import. LLD leaves only `__stdcall` names of i386 as they are. -/
def Ask.plain (a : Ask) (style : Style) (m : Machine) : Ask :=
  if a.decorated && style == .microsoft && m == .i386 && a.name.startsWith "_" && !a.name.contains '@' then
    {a with name := (a.name.drop 1).toString} else a

instance : Inhabited Ask := ⟨⟨"",.inr "",none,false,false,[],false⟩⟩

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
  /-- The file that lists symbols in the order that their sections shall have. -/
  orderFile : Option String := none
  /-- What it says about the inputs (`rankOf`). -/
  ranks : HashMap String Nat := {}
  deriving Inhabited

/-- The machine of the output, once the inputs are read. -/
def Options.machine (o : Options) : Machine := o.job.target

/-- LLD's `--kill-at`, which only i386 has. It cuts the names of requests before it merges them. GNU ld cuts names at the end (`Link.asked`). -/
def Options.cuts (o : Options) : Bool := !o.bfd && o.job.killAt && o.machine == .i386

/-! ## Exports -/

/-- Nothing reads a number after NONAME. `read` is how it is written. -/
def Ask.number (a : Ask) (read : String → Result Nat) (s : String) : Result Ask := do
  require (!a.nameless) s!"an ordinal after NONAME for export {a.name}"
  return {a with ordinal := some (← ordinalOf s (← read s))}

/-- `NAME[=TARGET]`. A target with a dot is in another DLL. LLD takes `=NAME` for `NAME`. -/
def readTarget (s : String) : Result Ask := do
  let (name,rest) := s.toList.span (· != '=')
  let ask : Ask := match rest with
    | [] => ⟨s,.inr s,none,false,false,[],false⟩
    | _::target =>
      let t := String.ofList target
      if name.isEmpty && !target.contains '.' then ⟨t,.inr t,none,false,false,[],false⟩
      else ⟨String.ofList name,if target.contains '.' then .inl (.forward t) else .inr t,none,false,false,[],false⟩
  require (!ask.name.isEmpty && ask.target != .inr "") "an export without a name"
  return ask

/-- A word after the name in `/export`. -/
def exportWord (whole : String) (ask : Ask) (w : String) : Result Ask :=
  match w.toList with
  | '@'::n => ask.number number (String.ofList n)
  | _ => match w.toLower with
    | "noname" => .ok {ask with nameless := true}
    | "data" | "constant" | "private" => .ok (ask.mark w.toLower)
    | _ => .error s!"unsupported export {whole}"

/-- The value of `/export`. -/
def readExport (s : String) : Result (Option Ask) :=
  match fields s ',' with
  | [] => .ok none
  | first::rest => do return some (← rest.foldlM (exportWord s) {← readTarget first with decorated := true})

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

/-- A line of GNU ld's. -/
private def exportLine : List String → Result Ask
  | name::rest => do
    let (ask,rest) ← match rest with
      | "="::target::rest => do pure (← readTarget s!"{name}={target}",rest)
      | rest => do pure (← readTarget name,rest)
    let rec flags (ask : Ask) : List String → Result Ask
      | [] => .ok ask
      | "="::"="::other::_ => .error s!"unsupported other name {other} for export {name}"
      | "@"::n::rest => do flags (← ask.number Definition.number n) rest
      | w::rest =>
        if w.startsWith "@" then do flags (← ask.number Definition.number (w.drop 1).toString) rest
        else if w == "NONAME" then flags {ask with nameless := true} rest
        else if ["DATA","CONSTANT","PRIVATE"].contains w then flags (ask.mark w.toLower) rest
        else .error s!"unsupported export {name} {w}"
    flags ask rest
  | [] => .error "empty export"

/-- What LLD's DLL has of an export. The name after `==` is only for the import library. -/
def entryAsk (e : Definition.Entry) : Result Ask := do
  require e.exportAs.isNone s!"unsupported other name for export {e.name}"
  let target := e.target.getD e.name
  return ⟨e.name,if e.target.any (fun t => t != e.name && t.contains '.') then .inl (.forward target) else .inr target,e.ordinal,e.nameless,false,
    (if e.data then ["data"] else []) ++ (if e.constant then ["constant"] else []) ++ (if e.hidden then ["private"] else []),false⟩

/-- Everything in a definition file but exports and names. -/
def Options.sized (o : Options) (d : Definition) : Result Options := do
  return {o with job := ← Link.define o.job {d with name := none, exports := #[]}, based := o.based || d.base.any (· != 0)}

/-- A module definition file. -/
def Options.define (o : Options) (data : ByteArray) : Result Options := do
  if !o.bfd then
    -- LLD only names the import library after what is in it.
    let f ← Definition.File.read (spell data)
    return ← {o with exports := o.exports ++ (← f.entries.mapM entryAsk)}.sized {base := f.base, stack := f.stack, heap := f.heap, version := f.version}
  let some text := String.fromUTF8? data | throw "not UTF-8"
  let offer := fun words => do
    let a ← exportLine words
    gnuTarget a.wish.target
    return a
  let mut o := o
  let mut inside := false
  let mut sizes := false
  for line in text.splitOn "\n" do
    match wordsOf line with
    | [] => pure ()
    | "EXPORTS"::rest =>
      inside := true
      if !rest.isEmpty then o := {o with exports := o.exports ++ [← offer rest]}
    | "LIBRARY"::rest =>
      inside := false
      o := {o with library := true, title := (rest.head?.filter (· != "BASE")).map fun n => if (n.splitOn ".").length > 1 then n else n ++ ".dll"}
    | "NAME"::rest => inside := false; o := {o with title := ((rest.head?.filter (· != "BASE")).map fun n => if (n.splitOn ".").length > 1 then n else n ++ ".exe") <|> o.title}
    | "VERSION"::_ | "HEAPSIZE"::_ | "STACKSIZE"::_ => inside := false; sizes := true
    | words =>
      if !inside then throw s!"unsupported statement in a definition file: {" ".intercalate words}"
      o := {o with exports := o.exports ++ [← offer words]}
    if (wordsOf line).contains "BASE" then sizes := true
  if !sizes then return o
  -- Our own linker's reader knows these.
  o.sized (← Definition.parse text)

/-! ## Options

Everything that `PeLinkOptions` refuses and this understands is taken out of
the arguments. The rest goes there. -/

/-- What remains to be parsed, and the definition files to read. -/
structure Split where
  options : Options
  rest : List String := []
  definitions : List String := []

private def gnuIgnored : List String :=
  ["enable-auto-image-base","disable-auto-image-base","insert-timestamp","build-id","strip-all-symbols","verbose","v","t","trace",
   "leading-underscore","no-leading-underscore","no-demangle","demangle","incremental","no-incremental","appcontainer"]
private def gnuIgnoredValues : List String := ["Map","pdb","threads","reproduce","error-limit","mllvm","Xlink","dependency-file","implib","out-implib"]

private def Options.lower (o : Options) (names : List String) : Options := {o with delayed := o.delayed ++ names.map (·.toLower)}

private partial def splitGnu (s : Split) : List String → Result Split
  | [] => .ok s
  | arg::rest => do
    let keep := fun (s : Split) => splitGnu {s with rest := arg::s.rest} rest
    if !arg.startsWith "-" then
      return ← if arg.toLower.endsWith ".def" then splitGnu {s with definitions := (if s.options.bfd then s.definitions else []) ++ [arg]} rest else keep s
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
    | "exclude-symbols", _ => taking fun v => .ok {o with excluded := o.excluded ++ listItems o.bfd v}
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
   "build-id","debugtype","opt:lldtailmerge","call-graph-profile-sort","stub","noexp","noimplib","functionpadmin",
   "auto-import","runtime-pseudo-reloc","demangle","pdbstream","pdbsourcepath","swaprun","reproduce","linkrepro","delay","driver","emitpogophaseinfo"]

private def splitWindows (s : Split) (arg : String) : Result Split := do
  let o := s.options
  let keep := {s with rest := arg::s.rest}
  if !(arg.startsWith "/" || arg.startsWith "-") then return keep
  -- `lld-link` also takes some options with two dashes, and Bald others.
  let (name,value) := splitOption (if arg.startsWith "--" then (arg.drop 1).toString else arg)
  match name, value with
  | "dll", none => return {s with options := {o with library := true}}
  | "lldmingw", none => return {s with options := {o with job := {o.job with mingw := true}}}
  | "noentry", none => return {s with options := {o with noEntry := true}}
  | "export", some v => return {s with options := {o with exports := o.exports ++ (← readExport v).toList}}
  | "def", some v | "deffile", some v => return {s with definitions := [v]}
  | "delayload", some v => return {s with options := o.lower [v]}
  | "guard", some v => if v.toLower == "no" then return keep else throw s!"unsupported option {arg}"
  | "order", some v => if v.startsWith "@" then return {s with options := {o with orderFile := some (v.drop 1).toString}} else throw s!"unsupported option {arg}"
  | "stats", none | "no-fork", none => return s
  | "debug", some "dwarf" => return keep
  | "opt", some v =>
    let folds := (v.toLower.splitOn ",").foldl (fun on w =>
      if w == "icf" || w == "safeicf" || w.startsWith "icf=" then true else if w == "noicf" then false else on) o.folds
    return {s with options := {o with folds}, rest := (if v.toLower.startsWith "lldtailmerge" || v.toLower.startsWith "nolldtailmerge" then [] else [arg]) ++ s.rest}
  | _, _ => return if windowsIgnored.contains name then s else keep

def parseOptions (style : Style) (bfd visual : Bool) (args : List String) : Result (Options × List String) := do
  let debugs := args.any fun a => ["/debug","-debug"].contains a.toLower || (a.toLower.startsWith "/debug:" || a.toLower.startsWith "-debug:") && !a.toLower.endsWith ":none"
  let incremental := args.any fun a => ["/incremental","-incremental","--incremental"].contains a.toLower
  let patches := visual && incremental
  -- Equal functions are folded if what is unused is dropped. With debug information that takes an option.
  let drops := args.foldl (init := !debugs && !patches) fun on a =>
    if !(a.toLower.startsWith "/opt:" || a.toLower.startsWith "-opt:") then on else
      (a.toLower.drop 5).toString.splitOn "," |>.foldl (init := on) fun on w => if w == "ref" then true else if w == "noref" then false else on
  let start : Split := ⟨{bfd, incremental, job := style.job, folds := style == .microsoft && drops},[],[]⟩
  let s ← match style with
    | .gnu => splitGnu start args
    | .microsoft => args.foldlM splitWindows start
  let o := s.options
  let rest := s.rest.reverse
  -- With `/debug` alone nothing is left out or folded, and for Microsoft's linker with `/incremental` too.
  let rest := if style == .microsoft && (debugs || patches) then "/opt:noref"::rest else rest
  let j ← finish (← parse style rest bfd visual)
  let j := {j with mingw := o.job.mingw}
  -- `Gathered.referent` finds data of DLLs itself.
  return ({o with job := {j with automatic := false}, based := j.base != 0},s.definitions)

/-- One word of a `.drectve` section. -/
def Options.directive (o : Options) (arg : String) : Result Options := do
  heard o.bfd arg
  let (name,value) := splitOption arg
  match name, value with
  | "export", some v => do
    let v ← if o.bfd then gnuDirective v else pure v
    let new := (← readExport v).toList
    return {o with exports := o.exports ++ new.map ({· with directive := true})}
  | "exclude-symbols", some v => return {o with excluded := o.excluded ++ listItems o.bfd v}
  | "guardsym", _ | "guard", _ | "defaultlib", none => return o
  | _, _ => return {o with job := ← Link.directive o.job arg}

/-! ## Files -/

/-- The import records that a library for a DLL would have. MinGW linkers take the DLL itself. -/
def importsOf (path : String) (b : ByteArray) : Result (Array Input) := do
  let ⟨v,_⟩ ← inspect b
  require v.library "a program cannot be linked against"
  let some library := v.exportName | throw "it exports nothing"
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
  let word := fun (n : Nat) (s : Section) => {s with size := w, align := some 1, data := le w (if n = 0 then 0 else 2^(8*w)-1)}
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
  /-- Why there can be no such link, if the files contradict each other. Only a link that was read with `lax` can have this. -/
  clash : Option String := none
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
perhaps with the size of the arguments. A `__fastcall` function has an `@` in place of the underscore. -/
def spelling (m : Machine) (known : String → Bool) (names : List String) (name : String) : String :=
  if known name || m ≠ .i386 then name else
    let plain := "_" ++ name
    if known plain then plain else (names.find? fun n => isStdcall plain n || isStdcall ("@" ++ name) n).getD plain

def Options.gather [Disk m] (o : Options) (lax : Bool := false) : m Gathered := do
  -- Directives add options, which a job has no room for. They are read again at the end.
  let quiet := fun (j : Job) (r : Resolved) => do
    let o ← r.files.foldlM (init := {o with job := j}) fun o => fun
      | .object f => label f.path ((f.words o.bfd).foldlM Options.directive o)
      | .import _ => .ok o
    return o.job
  let rules := fun (lenient : List String) => (⟨o.start,quiet,fun path b whole => do
    let x ← readFile path b whole
    return if o.bfd then strengthen o.job.roots lenient x else x,lax⟩ : Rules m)
  let own := ownFile o.job.style
  let gatherWith := fun rules own => if o.bfd then gatherBfd rules fun m => [own m] else Link.gatherWith rules own
  let first ← gatherWith (rules []) own o.job
  let lenient := if o.bfd then first.resolved.table.undefined.filter o.job.roots.contains else []
  let rules := rules lenient
  let first ← if lenient.isEmpty then pure first else gatherWith rules own o.job
  let all ← Disk.lift (first.resolved.files.foldlM (init := {o with job := first.job}) fun o => fun
    | .object f => (f.words o.bfd).foldlM Options.directive o
    | .import _ => .ok o)
  let known := fun n => (first.resolved.table.find? n).any (·.chosen.isSome)
  let names := first.resolved.table.globals.toList.map (·.name)
  let all := {all with job := first.job}
  let spell := spelling all.machine known names
  -- MinGW finds data of a DLL under the name of its address slot. `bfdSearch` does so itself.
  let slots := if o.job.style == .gnu && !o.bfd then first.resolved.table.undefined.map ("__imp_" ++ ·) else []
  let asked := all.exports.filterMap fun a => a.target.getRight?.map spell
  let helper := if all.delayed.isEmpty then [] else [all.helper]
  let more := (slots ++ asked ++ helper).filter (!known ·)
  let final ← if more.isEmpty then pure first else gatherWith rules own {o.job with roots := o.job.roots ++ more.toArray}
  let exports := all.exports.map fun a =>
    let a := a.plain o.job.style all.machine
    {a with name := if all.cuts then cut false a.name else a.name, target := a.target.map id spell}
  let exports := if o.bfd then (mergeGnu Ask.wish (fun a r => {a with ordinal := r.ordinal, nameless := r.nameless}) exports).chosen else
    (mergeWindows Ask.wish ({· with directive := false}) exports).chosen
  let job := if o.library && !o.based then
      {final.job with base := if final.job.target = .i386 then 0x10000000 else 0x180000000} else final.job
  let job ← Disk.lift (movable job (all.library || !exports.isEmpty || all.exportAll))
  return ⟨{all with job, exports, folds := all.folds},final.entry,final.resolved,none⟩

/-- The place of each name in an order file, given the names that lead a group. The other names don't count. LLD gives a name the
number of those before it, so one that is listed twice counts where it is last, and one after it can get the same number. -/
def rankOf (leads : String → Bool) (names : List String) : HashMap String Nat :=
  names.foldl (init := {}) fun ranks name => if leads name then ranks.insert name ranks.size else ranks

/-- The names in an order file. Those of C functions lack the underscore of i386. -/
def orderNames (o : Options) (text : String) : List String :=
  ((text.splitOn "\n").map fun line => line.trimAscii.toString).filterMap fun name =>
    if name.isEmpty || name.startsWith "#" then none else
    some (if o.machine != .i386 || name.startsWith "@" || name.startsWith "?" || (name.splitOn "@@").length > 1 || !o.job.mingw && name.contains '@' then name else "_" ++ name)

/-- The symbol that names the group of a section. One that goes with another section has none. -/
def headOf (o : ObjectFile) (s : Section) : Option String := do return (← o.symbols[← (← s.comdat).leader]?).name

/-- Read the inputs of the link that `args` describes. With `bfd` they are for GNU ld and with `visual` for Microsoft's
linker, where LLD would read them differently. With `lax`, definitions that contradict each other are no error. -/
def load [Disk m] (style : Style) (bfd visual : Bool) (searches args : List String) (lax : Bool := false) : m Gathered := do
  let args ← Command.expand (if style == .gnu then .gnu else .windows) 16 args
  let (o,definitions) ← Disk.lift (parseOptions style bfd visual args)
  let mut o := {o with job.searches := o.job.searches ++ searches.toArray}
  for path in definitions do
    o ← Disk.lift (label path (o.define (← Disk.read path)))
  let g ← o.gather lax
  let ranks ← match g.options.orderFile with
    | none => pure {}
    | some path => do
      let text ← Disk.text path
      let heads := g.resolved.files.foldl (init := (∅ : HashSet String)) fun heads f => match f with
        | .object o => o.sections.foldl (init := heads) fun heads s => (headOf o s).elim heads heads.insert
        | .import _ => heads
      pure (rankOf heads.contains (orderNames g.options text))
  let limit := if !bfd then 32 else if g.options.job.target == .x64 then 16 else 4
  return {g with clash := g.resolved.clash, options.ranks := ranks, resolved.files := lowerCommons limit g.options.job.alignments g.resolved.table g.resolved.files}

end PeLink.Meaning
