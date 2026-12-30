import ShortObject

/-! Which files a command links, for GNU ld's order of searching. The first part reads the words of the command and
finds the files, and the second says which archive members are loaded. -/
namespace Short

abbrev Name := List Nat

def ascii (s : String) : Name := s.toList.map Char.toNat

/-! ## Archives -/

/-- The digits at the start of a text. -/
def decimal (s : Name) : Nat := (s.takeWhile fun c => 48 ≤ c && c < 58).foldl (fun n c => 10*n+(c-48)) 0

def slice (b : ByteArray) (p n : Nat) : Name := (List.range n).map fun i => byte b (p+i)

/-- The headers of an archive from `p` on, as place and size of the contents with the 16 bytes for the name. A header
has 60 bytes, and contents start at even places. In a thin archive only the special members have contents. -/
def headersIn (b : ByteArray) (thin : Bool) : (fuel p : Nat) → List (Name × Nat × Nat)
  | 0, _ => []
  | fuel+1, p => if b.size < p+60 then [] else
    let name := slice b p 16
    let size := decimal (slice b (p+48) 10)
    let own := !thin || name.take 2 == ascii "/ " || name.take 2 == ascii "//"
    (name,p+60,size) :: headersIn b thin fuel (if own then p+60+size+size%2 else p+60)

/-- The files in an archive. `/` and `//` are the index and the table of long names. A thin archive has only the names
of its files, as `/` with a place in that table, relative to its own directory. -/
def members (files : Name → Option ByteArray) (directory : Name) (b : ByteArray) : List ByteArray :=
  let thin := slice b 0 8 == ascii "!<thin>\n"
  let rows := headersIn b thin b.size 8
  let long := ((rows.find? fun r => r.1.take 2 == ascii "//").map (·.2.1)).getD 0
  (rows.filter fun r => r.1.take 2 != ascii "/ " && r.1.take 2 != ascii "//" && r.1.take 7 != ascii "/SYM64/").filterMap fun (name,p,n) =>
    if thin then
      let path := (textIn b b.size (long+decimal (name.drop 1))).takeWhile (· != 10) |>.dropLast
      files (if path.head? == some 47 then path else directory ++ path)
    else some (b.extract p (p+n))

/-! ## The words of a command -/

/-- A file before it is known whether it takes part, and whether it does in any case. -/
abbrev Candidate := Object × Bool

/-- An archive, or a single object, and then those that are searched together: the ones of a group, or just one. -/
abbrev Pool := List Candidate
abbrev Group := List Pool

/-- What the command asks for, apart from the files. -/
structure Request where
  entry : Name := ascii "_start"
  /-- `--gc-sections`: a section that nothing needs may be missing. -/
  collect : Bool := false
  /-- `--eh-frame-hdr` -/
  index : Bool := false
  /-- `-pie`: the program can be at any address. -/
  moves : Bool := false
  /-- `-u`: names that count as referred to. -/
  asked : List Name := []
  /-- `--defsym`: names with the address of another name, if there is one, plus a number. -/
  defined : List (Name × Option Name × Int) := []
  /-- Whether LLD's rules hold, or GNU ld's. The name of the linker says so, or `--flavor`. -/
  lld : Option Bool := none
  /-- `--wrap` -/
  wrapped : List Name := []
  /-- `-shared` -/
  shared : Bool := false
  /-- `-dynamic-linker`: the program that loads this one. -/
  loader : Option Name := none
  /-- `-soname`: the name by which others ask for this library. -/
  soname : Option Name := none
  /-- `-rpath`, in order: where the loader searches for the libraries, in a DT_RUNPATH or, with `--disable-new-dtags`, in a DT_RPATH. -/
  paths : List Name := []
  oldPaths : Bool := false
  /-- The words after `-z`, in order. -/
  settings : List String := []
  /-- `--version-script`, and the files after `--dynamic-list` -/
  script : Option ByteArray := none
  lists : List ByteArray := []
  /-- `--export-dynamic-symbol`: patterns for more names that others can find. -/
  shown : List Name := []
  /-- `-E`: other files can find all names of the program. -/
  exports : Bool := false
  /-- `-Bsymbolic` binds the names of a library to its own definitions, and `-Bsymbolic-functions` those of functions. -/
  symbolic : Bool := false
  symbolicFunctions : Bool := false
  /-- The functions that run before and after all others, usually `_init` and `_fini`. -/
  init : Name := ascii "_init"
  fini : Name := ascii "_fini"

structure Command where
  request : Request := {}
  /-- `-L`, in order. -/
  directories : List Name := []
  whole : Bool := false
  /-- `-l` only finds archives. Without this it finds a shared library first. -/
  static : Bool := false
  /-- `--as-needed`: a shared library only takes part if a name is needed from it. -/
  optional : Bool := false
  /-- What `--push-state` saved: `whole`, `static` and `optional`. -/
  saved : List (Bool × Bool × Bool) := []
  /-- What has been read so far. While a group is open, `outer` has what stands before it. -/
  items : List Group := []
  outer : Option (List Group) := none
  /-- The names that `--defsym` refers to, each with the number of groups before it. -/
  asks : List (Nat × Name) := []

/-- Options that don't change what a program is, alone and with a value behind them. -/
def ignored : List String :=
  ["-O1","--no-copy-dt-needed-entries","--no-undefined-version","--allow-shlib-undefined","--no-allow-shlib-undefined","--build-id",
   "-nostdlib","--trace","-t","--stats","--fatal-warnings","-s","-S","--strip-all","--strip-debug","--no-gc-sections","-X","-x",
   "--sort-common","--warn-common","--no-warn-execstack","--no-warn-rwx-segments","--print-gc-sections","--print-memory-usage","--no-keep-memory","-no-keep-memory","--cref","--verbose","--no-relax","-q","--emit-relocs"]
def ignoredPrefixes : List String := ["--hash-style=","-plugin-opt=","--build-id=","--sysroot=","-Map=","--threads=","--compress-debug-sections=","--sort-common=","--sort-section=","--package-metadata="]
def ignoredValues : List String := ["-o","-m","-plugin","-Map","--sysroot","-rpath-link"]

/-- The words of a small linker script, such as `GROUP ( /lib/libm-2.39.a /lib/libmvec.a )`, without comments. A sign is a word of its own. -/
def scriptWords (b : ByteArray) (signs : List String := ["(",")"]) : List String := Id.run do
  let text := String.ofList ((slice b 0 b.size).map Char.ofNat)
  let text := "".intercalate (((text.splitOn "/*").zipIdx).map fun (part,i) =>
    if i == 0 then part else "".intercalate ((part.splitOn "*/").drop 1))
  return ((signs.foldl (fun t s => t.replace s s!" {s} ") text).split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")

/-- A shared library among the files of a link. `ShortDynamic` adds the names that it has. Its only section here has the name of the file, and it
counts as a member of an archive if it can be left out. -/
def library (path : Name) (b : ByteArray) (optional : Bool) : Object :=
  { (default : Object) with bytes := b, member := optional, sections := #[{ (default : Section) with name := path }] }

/-- An object, which always takes part, a shared library, or an archive. With `--whole-archive` all members take part. `word` is how
the command names the file. -/
def pool (files : Name → Option ByteArray) (whole : Bool) (path : Name) (b : ByteArray) (optional : Bool := false) (word : Name := path) : Option Pool :=
  if slice b 0 4 == [127,69,76,70] then some [if num b 16 2 = 3 then (library (if (ascii "-l").isPrefixOf word then (path.reverse.takeWhile (· != 47)).reverse else word) b optional,!optional) else (readObject b false,true)]
  else if slice b 0 8 == ascii "!<arch>\n" || slice b 0 8 == ascii "!<thin>\n" then
    -- An archive can hold files for other tools.
    some (((members files (path.reverse.dropWhile (· != 47)).reverse b).filter fun m => slice m 0 4 == [127,69,76,70]).map fun m => (readObject m true,whole))
  else none

/-- `NAME=NUMBER`, `NAME=OTHER` or `NAME=OTHER+NUMBER`, where the last sign can also be a minus. -/
def definition (s : String) : Option (Name × Option Name × Int) := do
  let [name,value] := s.splitOn "=" | none
  let number := fun (t : String) => if t.startsWith "0x" then
      (t.toList.drop 2).foldlM (fun n c => ("0123456789abcdef".toList.idxOf? c.toLower).map (16*n+·)) 0 else t.toNat?
  let other := fun (t : String) => if t.isEmpty || t.front.isDigit || !t.all (fun c => c.isAlphanum || c == '_' || c == '.') then none else some (ascii t)
  match value.splitOn "+", value.splitOn "-", number value with
  | _, _, some n => some (ascii name,none,n)
  | [a,k], _, _ => return (ascii name,some (← other a),← number k)
  | _, [a,k], _ => return (ascii name,some (← other a),-(← number k))
  | _, _, _ => return (ascii name,some (← other value),0)

/-- The files that a script names. It can also write `AS_NEEDED ( FILE... )`. `look` finds a file. -/
def scriptFiles (files : Name → Option ByteArray) (look : Name → Option (Name × ByteArray)) (whole : Bool) : (optional : Bool) → List String → Option (List Pool)
  | _, [] => some []
  | _, "AS_NEEDED" :: "(" :: ws => scriptFiles files look whole true ws
  | _, ")" :: ws => scriptFiles files look whole false ws
  | optional, w :: ws => do
    let (path,b) ← look (ascii w)
    return (← pool files whole path b optional (ascii w)) :: (← scriptFiles files look whole optional ws)

/-- What a file of the command is. A script names other files, as a `GROUP` or one by one. -/
def item (files : Name → Option ByteArray) (look : Name → Option (Name × ByteArray)) (whole : Bool) (path : Name) (b : ByteArray) (optional : Bool := false) (word : Name := path) : Option (List Group) :=
  match pool files whole path b optional word with
  | some p => some [[p]]
  | none =>
    let words := scriptWords b
    let words := if words.head? == some "OUTPUT_FORMAT" then (words.dropWhile (· != ")")).drop 1 else words
    match words with
    | kind :: "(" :: rest =>
      if rest.getLast? != some ")" || !["GROUP","INPUT"].contains kind then none else do
        let ps ← scriptFiles files look whole optional rest.dropLast
        return if kind == "GROUP" then [ps] else ps.map ([·])
    | _ => none

/-- `-lNAME` is `libNAME.so` or `libNAME.a` in the first directory that has one, and `-l:NAME` is the file `NAME`. -/
def find (files : Name → Option ByteArray) (static : Bool) (directories : List Name) (name : Name) : Option (Name × ByteArray) :=
  let names := if name.head? == some 58 then [name.drop 1] else
    ((if static then [".a"] else [".so",".a"]).map fun e => ascii "lib" ++ name ++ ascii e)
  directories.findSome? fun d => names.findSome? fun file => (files (d ++ [47] ++ file)).map (d ++ [47] ++ file,·)

/-- A file that a script names: by its path, or like `-l` in the directories of the command. -/
def lookup (files : Name → Option ByteArray) (static : Bool) (directories : List Name) (word : Name) : Option (Name × ByteArray) :=
  if (ascii "-l").isPrefixOf word then find files static directories (word.drop 2)
  else ((files word).map (word,·)).or (find files static directories (58 :: word))

/-- Options with a value for programs that have a loader. -/
def Request.option (files : Name → Option ByteArray) (r : Request) (name value : String) : Option Request :=
  match name with
  | "dynamic-linker" => some {r with loader := some (ascii value)}
  | "soname" | "h" => some {r with soname := some (ascii value)}
  | "rpath" => some {r with paths := r.paths ++ [ascii value]}
  | "z" => some {r with settings := r.settings ++ [value]}
  | "init" => some {r with init := ascii value}
  | "fini" => some {r with fini := ascii value}
  | "version-script" => if r.script.isSome then none else (files (ascii value)).map fun b => {r with script := some b}
  | "dynamic-list" => (files (ascii value)).map fun b => {r with lists := r.lists ++ [b]}
  | "export-dynamic-symbol" => some {r with shown := r.shown ++ [ascii value]}
  | _ => none

/-- The same without a value. -/
def Request.switch (r : Request) : String → Option Request
  | "shared" | "Bshareable" => some {r with shared := true}
  | "no-dynamic-linker" => some {r with loader := none}
  | "disable-new-dtags" => some {r with oldPaths := true}
  | "enable-new-dtags" => some {r with oldPaths := false}
  | "E" | "export-dynamic" => some {r with exports := true}
  | "no-export-dynamic" => some {r with exports := false}
  | "Bsymbolic" => some {r with symbolic := true}
  | "Bsymbolic-functions" => some {r with symbolic := false, symbolicFunctions := true}
  | "Bno-symbolic" => some {r with symbolic := false, symbolicFunctions := false}
  | "no-undefined" => some {r with settings := r.settings ++ ["defs"]}
  | _ => none

/-- `--defsym`. Inside a group it has no meaning here. -/
def Command.define (c : Command) (d : Name × Option Name × Int) : Option Command :=
  if c.outer.isSome then none else some {c with request := {c.request with defined := c.request.defined ++ [d]}, asks := c.asks ++ d.2.1.toList.map (c.items.length,·)}

/-- Read the words from left to right. An option that isn't here has no meaning in this description. -/
def Command.read (files : Name → Option ByteArray) (c : Command) : List String → Option Command
  | [] => if c.outer.isNone then some c else none
  | w :: ws =>
    let file := fun (x : Option (Name × ByteArray)) => do
      let (path,b) ← x
      Command.read files {c with items := c.items ++ (← item files (lookup files c.static c.directories) c.whole path b c.optional (ascii w))} ws
    let set := fun (r : Request) => Command.read files {c with request := r} ws
    -- An option can have its value behind a sign or in the next word.
    let name := (w.dropWhile (· == '-')).toString
    let joined := if w.startsWith "-" then
        (match name.splitOn "=" with
          | n :: v :: vs => c.request.option files n ("=".intercalate (v :: vs))
          | _ => none) else none
    if ignored.contains w || ignoredPrefixes.any (w.startsWith ·) then c.read files ws
    else if let some r := joined.or (if w.startsWith "-" then c.request.switch name else none) then set r
    else if w.startsWith "--defsym=" then
      (definition (w.drop 9).toString).bind fun d => (c.define d).bind (·.read files ws)
    else if w.startsWith "--wrap=" then set {c.request with wrapped := c.request.wrapped ++ [ascii (w.drop 7).toString]}
    else match w with
      | "-static" | "-Bstatic" | "-non_shared" | "-dn" => Command.read files {c with static := true} ws
      | "-Bdynamic" | "-dy" | "-call_shared" => Command.read files {c with static := false} ws
      | "--as-needed" => Command.read files {c with optional := true} ws
      | "--no-as-needed" => Command.read files {c with optional := false} ws
      | "--push-state" => Command.read files {c with saved := (c.whole,c.static,c.optional) :: c.saved} ws
      | "--pop-state" => match c.saved with
        | (whole,static,optional) :: saved => Command.read files {c with whole, static, optional, saved} ws
        | [] => none
      | "--gc-sections" => set {c.request with collect := true}
      | "-pie" | "--pie" | "--pic-executable" => set {c.request with moves := true}
      | "-no-pie" | "--no-pie" => set {c.request with moves := false}
      | "--eh-frame-hdr" => set {c.request with index := true}
      | "--whole-archive" => Command.read files {c with whole := true} ws
      | "--no-whole-archive" => Command.read files {c with whole := false} ws
      | "--start-group" | "-(" => if c.outer.isSome then none else Command.read files {c with outer := some c.items, items := []} ws
      | "--end-group" | "-)" => c.outer.bind fun before => Command.read files {c with outer := none, items := before ++ [c.items.flatten]} ws
      | _ =>
        if w.startsWith "-l" then file (find files c.static c.directories (ascii (w.drop 2).toString))
        else if w.startsWith "-L" && w != "-L" then Command.read files {c with directories := c.directories ++ [ascii (w.drop 2).toString]} ws
        else if !w.startsWith "-" then file ((files (ascii w)).map (ascii w,·))
        else match ws with
          | [] => none
          | v :: ws =>
            let set := fun (r : Request) => Command.read files {c with request := r} ws
            if ignoredValues.contains w then c.read files ws
            else if let some r := c.request.option files name v then set r
            else if w == "--flavor" then if v == "ld.lld" || v == "ld.bfd" then set {c.request with lld := some (v == "ld.lld")} else none
            else if w == "-L" then Command.read files {c with directories := c.directories ++ [ascii v]} ws
            else if w == "-e" || w == "--entry" then set {c.request with entry := ascii v}
            else if w == "--defsym" then (definition v).bind fun d => (c.define d).bind (·.read files ws)
            else if w == "--wrap" then set {c.request with wrapped := c.request.wrapped ++ [ascii v]}
            else if w == "-u" || w == "--undefined" then set {c.request with asked := c.request.asked ++ [ascii v]}
            else none

/-- Whether the linker with this name follows LLD's rules. `ld` can be GNU ld or Bald, so it needs `--flavor`. -/
def follows (linker : String) : Option Bool :=
  match (linker.splitOn "/").getLast? with
  | some "bald" | some "ld.lld" => some true
  | some "ld.bfd" => some false
  | _ => none

/-- A whole command: the name of the linker, and then the other words. -/
def Command.of (files : Name → Option ByteArray) : List String → Option Command
  | [] => none
  | linker :: words => (Command.read files {request := {lld := follows linker}} words).filter (·.request.lld.isSome)

/-! ## Which members are loaded -/

/-- Some loaded file, or the command, needs this name, and no loaded file has a definition of it. A weak reference doesn't need its name. -/
def missing (asked : List Name) (x : Inputs) (n : Name) : Bool :=
  (asked.contains n || x.any fun o => o.symbols.any fun s => s.name == n && s.bind != 0 && s.bind != 2 && s.place == 0) &&
    (List.range x.size).all fun o => x[o]!.symbols.all fun s => s.name != n || strength x o s == 0

/-- The loaded files have only COMMON storage for this name, and no ordinary definition. -/
def tentative (x : Inputs) (n : Name) : Bool :=
  let has := fun k => (List.range x.size).any fun o => x[o]!.symbols.any fun s => s.name == n && strength x o s == k
  has 2 && !has 3

/-- A file of an archive is loaded for a definition of a missing name, or for the ordinary definition of a variable that
only has COMMON storage so far. -/
def wanted (asked : List Name) (x : Inputs) (m : Candidate) : Bool :=
  m.2 || m.1.symbols.any fun s => s.bind != 0 && s.place != 0 &&
    (missing asked x s.name || s.bind != 2 && !s.common && s.kind != 2 && tentative x s.name)

/-- The loaded files, and those left. -/
abbrev Search := Inputs × Pool

/-- Look at each file once, in order. -/
def pass (asked : List Name) (x : Inputs) : Pool → Search
  | [] => (x,[])
  | m :: ms => if wanted asked x m then pass asked (x.push m.1) ms else let r := pass asked x ms; (r.1,m :: r.2)

/-- Do something `n` times. -/
def often (n : Nat) (f : α → α) (a : α) : α := (List.range n).foldl (fun a _ => f a) a

/-- Look at a file or archive until nothing more is loaded. That needs no more turns than there are files. -/
def exhaust (asked : List Name) (x : Inputs) (p : Pool) : Search := often p.length (fun s => pass asked s.1 s.2) (x,p)

/-- The same for each file of a group in turn. -/
def turn (asked : List Name) : Inputs → Group → Inputs × Group
  | x, [] => (x,[])
  | x, p :: ps => let r := exhaust asked x p; let rest := turn asked r.1 ps; (rest.1,r.2 :: rest.2)

def settle (asked : List Name) (x : Inputs) (g : Group) : Inputs :=
  (often (g.map List.length).sum (fun s => turn asked s.1 s.2) (x,g)).1

/-- The files of a link, in order. Each group is settled once, where it stands. -/
def select (own : Inputs) (asked : List Name) (items : List Group) : Inputs := items.foldl (settle asked) own

/-- The strongest definition of a name, as in `strength`. -/
def strongest (x : Inputs) (n : Name) : Nat :=
  (List.range x.size).foldl (fun k o => x[o]!.symbols.foldl (fun k s => if s.name = n then max k (strength x o s) else k) k) 0

/-! ### LLD's rules

LLD remembers the archive members that it doesn't need yet. A file that needs a name of one loads that member, and then, one after
the other, the members that this one needs. Groups make no difference. -/

/-- The names that a file needs. -/
def Object.needs (o : Object) : List Name := (o.symbols.toList.filter fun s => s.bind != 0 && s.bind != 2 && s.place == 0).map (·.name)

/-- Load what these names need. Of several members with a name, only the first counts. The mark of a member says that it is loaded.
`n` is at least the number of names that can come up. -/
def fetch : (n : Nat) → Search → List Name → Search
  | 0, s, _ | _, s, [] => s
  | k+1, (x,left), n :: ns =>
    match left.findIdx? fun m => m.1.symbols.any fun s => s.name == n && s.bind != 0 && s.place != 0 with
    | none => fetch k (x,left) ns
    | some i => let m := left[i]!
      if m.2 || !missing [n] x n then fetch k (x,left) ns else fetch k (x.push m.1,left.set i (m.1,true)) (m.1.needs ++ ns)

def isLibrary (o : Object) : Bool := num o.bytes 16 2 == 3

/-- The command or an object has a strong reference to the name. If no object refers to it, the first library with the name decides.
So a strong reference of a library gives way to a weak one of an object. (The definition of a library has its real binding as its value.) -/
def needed (asked : List Name) (x : Inputs) (n : Name) : Bool :=
  let strong := fun (library : Bool) => x.toList.filterMap fun o => if isLibrary o != library then none else
    (o.symbols.find? fun s => s.name == n && s.bind != 0 && (library || s.place == 0)).map fun s => if s.place == 0 then s.bind != 2 else s.value != 2
  asked.contains n || (strong false).contains true || (strong false).isEmpty && (strong true).head? == some true

/-- LLD waits for a definition of this name. -/
def awaited (asked : List Name) (x : Inputs) (n : Name) : Bool := strongest x n == 0 && needed asked x n

/-- For LLD, a name is weak if its definition in an object is, or if no object defines it and it isn't needed. -/
def isWeak (asked : List Name) (x : Inputs) (n : Name) : Bool :=
  let own := strongest (x.filter (!isLibrary ·)) n
  own == 1 || own == 0 && !needed asked x n && x.any (·.symbols.any fun s => s.name == n && s.bind != 0)

/-- What LLD does at the end for `--wrap f`, if any file or archive has the name `f`: it looks for `__wrap_f`, then for `f` if a loaded object or the command refers to
`__real_f`, but for neither if `f` is weak. LLD also loads members for `f` and `__real_f` that nothing refers to in the end, but Bald doesn't. The list has the names `f` for which this happened, and whether `f` was weak. -/
def fetchWrapped (n : Nat) (asked : List Name) : Search × List (Name × Bool) → Name → Search × List (Name × Bool) := fun (s,used) f =>
  let has := fun (y : Symbol) => y.name == f && y.bind != 0
  let refers := fun (s : Search) => asked.contains (ascii "__real_" ++ f) || s.1.any fun o => !isLibrary o && o.symbols.any fun y => y.name == ascii "__real_" ++ f && y.bind != 0 && y.place == 0
  if !(s.1.any (·.symbols.any has) || s.2.any (·.1.symbols.any fun y => has y && y.place != 0)) then (s,used) else
  let weak := isWeak asked s.1 f
  let s := if weak then s else fetch n s [ascii "__wrap_" ++ f]
  let s := if isWeak asked s.1 f || !refers s then s else fetch n s [f]
  (s,used ++ [(f,weak)])

/-- The files of a link in the order in which LLD loads them, and the names of `--wrap` that count. It looks for the names of `-u` from the start, and
for `late` ones at the end. -/
def selectAhead (asked late wrapped : List Name) (files : Pool) : Inputs × List (Name × Bool) :=
  let n := 1+late.length+3*wrapped.length+(files.map (·.1.symbols.size)).sum
  let s := files.foldl (fun (x,left) m =>
    if m.2 || m.1.symbols.any fun s => s.bind != 0 && s.place != 0 && awaited asked x s.name then fetch n (x.push m.1,left) m.1.needs
    else (x,left ++ [(m.1,false)])) (#[],[])
  let r := wrapped.eraseDups.foldl (fetchWrapped n (asked ++ late)) (fetch n s late,[])
  (r.1.1,r.2)

/-- The names that the command itself defines, as a file before all others. It doesn't ask for a stack with code. -/
def Request.own (r : Request) : Inputs :=
  if r.defined.isEmpty then #[] else #[{ (default : Object) with
    sections := #[{ (default : Section) with name := ascii ".note.GNU-stack" }]
    symbols := (r.defined.map fun (name,other,plus) => ({ (default : Symbol) with
      name, bind := 1, place := 0xfff1, value := (plus % 2^64).toNat, same := other.map (·,plus) } : Symbol)).toArray }]

/-- With `--wrap f`, a reference to `f` means `__wrap_f`, and one to `__real_f` means `f`. -/
def renamed (wrapped : List Name) (n : Name) : Name :=
  if wrapped.contains n then ascii "__wrap_" ++ n else (wrapped.find? fun f => ascii "__real_" ++ f == n).getD n

/-- GNU ld gives the new names to references in files that don't define the old ones. -/
def Request.wrap (r : Request) (o : Object) : Object :=
  { o with symbols := o.symbols.map fun s => if s.place != 0 then s else {s with name := renamed r.wrapped s.name} }

/-- LLD gives them to all references. If the file defines the old name, they get an entry of their own behind the others. A reference to `__wrap_f` is
weak if `f` was. -/
def redirect (wrapped : List (Name × Bool)) (o : Object) : Object := if isLibrary o then o else
  let renamed := renamed (wrapped.map (·.1))
  let bind := fun (n : Name) (old : Nat) => (wrapped.lookup n).elim old fun weak => if weak then 2 else 1
  let moves := fun (s : Symbol) => s.bind != 0 && s.place != 0 && renamed s.name != s.name
  { o with
    symbols := o.symbols.map (fun s => if s.bind == 0 || s.place != 0 then s else {s with name := renamed s.name, bind := bind s.name s.bind}) ++
      o.symbols.mapIdx fun i s => if moves s && o.relocs.any (·.any (·.symbol == i)) then { (default : Symbol) with name := renamed s.name, bind := bind s.name 1 } else default
    relocs := o.relocs.map (·.map fun r => if moves o.symbols[r.symbol]! then {r with symbol := o.symbols.size + r.symbol} else r) }

/-- The names that the command itself needs: the entry symbol, unless a shared library has none, and those of `-u`. -/
def Request.names (r : Request) : List Name := (if r.shared && r.entry == ascii "_start" then [] else [r.entry]) ++ r.asked

/-- The kind of thing that the files define under a name. -/
def kindOf (x : Inputs) (n : Name) : Option Nat := (List.range x.size).findSome? fun o =>
  (x[o]!.symbols.find? fun s => s.name == n && strength x o s != 0 && strength x o s == strongest x n).map (·.kind)

/-- A name that `--defsym` makes equal to an indirect function is an indirect function too. -/
def aliased (x : Inputs) : Inputs :=
  let same := fun (s : Symbol) => if s.same.any (fun (n,plus) => plus == 0 && kindOf x n == some 10) then {s with kind := 10} else s
  x.map fun o => {o with symbols := o.symbols.map same}

/-- The files of a command with `--defsym`. If no file before mentions the name that it refers to, the name counts as needed from there on, as if a file
that only needs this name stood there. -/
def Command.selectAsked (c : Command) (items : List Group) : Inputs :=
  let needing := fun (n : Name) => ({ (default : Object) with symbols := #[{ (default : Symbol) with name := n, bind := 1 }] } : Object)
  let new := fun (x : Inputs) (n : Name) => !x.any (·.symbols.any fun s => s.name == n && s.bind != 0)
  let own := c.request.own
  own ++ (items.zipIdx.foldl (fun x (g,i) =>
    settle c.request.names (x ++ ((c.asks.filter fun a => a.1 == i && new x a.2).map (needing ·.2)).toArray) g) own).filter (·.bytes.size != 0)

/-- For LLD, each library takes part where it first stands, even behind `--as-needed`. It can be left out in the end if all its places are behind that. -/
def onceEach (files : Pool) : Pool :=
  let library := fun (m : Candidate) => isLibrary m.1
  let same := fun (m k : Candidate) => library k && k.1.sections[0]!.name == m.1.sections[0]!.name
  (files.zipIdx.filter fun (m,i) => !library m || !(files.take i).any (same m)).map fun (m,_) =>
    if library m then ({m.1 with member := (files.filter (same m)).all (·.1.member)},true) else m

/-- The files and the request of a command. `opened` can add what `library` leaves out. With LLD's rules, `--defsym` for a name of
`--wrap` isn't covered yet. -/
def Command.inputs (files : Name → Option ByteArray) (words : List String) (opened : Object → Object := id) : Option (Inputs × Request) :=
  (Command.of files words).bind fun c =>
    let r := c.request
    let all := c.items.flatten.flatten
    if r.lld = some true then
      let mixed := (r.defined.flatMap fun d => d.1 :: d.2.1.toList).any fun n =>
        r.wrapped.any fun f => [f,ascii "__wrap_" ++ f,ascii "__real_" ++ f].contains n
      if mixed then none else
      let late := (if r.shared && r.entry == ascii "_start" then [] else [r.entry]) ++ r.defined.filterMap (·.2.1)
      let (x,used) := selectAhead r.asked late r.wrapped (onceEach (all.map fun m => (if isLibrary m.1 then opened m.1 else m.1,m.2)))
      some ((aliased (r.own ++ if used.isEmpty then x else x.map (redirect used))).map fun o => {o with lld := true},r)
    else
    let items := c.items.map (·.map (·.map fun m => (opened (r.wrap m.1),m.2)))
    some (if r.defined.isEmpty then select #[] r.names items else aliased (c.selectAsked items),r)

end Short
