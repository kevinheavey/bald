import ShortCheckDynamic

/-! `ShortMain --command PROGRAM[,PROGRAM]... WORD...` says for each program whether it is correct for the words of a linker's command.
`--like PROGRAM[,PROGRAM]... WORD...` finds the layout of the first program and checks all of them for it.
`--files WORD...` only prints the names that each file defines which takes part, in order.

`ShortMain ENTRY[,gc][,index][,pie] PROGRAM[,PROGRAM]... OBJECT... +MEMBER...` says for each program whether it is a correct link of these
files. A plus marks a file that comes from an archive.

`ShortMain --map PROGRAM FILE` writes what the model of the kernel puts into memory to a file, and prints the address, size and
access of each segment. A test compares this with a process.

`ShortMain --process K PATH@BIAS@NUMBER@BELOW...` prints what the model of the loader puts into the words of file K. The files of the process are in the order
in which the loader searches them. NUMBER and BELOW are for thread-local variables, as in `Module`.

`ShortMain --same ENTRY[,gc][,index][,pie] PROGRAM,PROGRAM... OBJECT... +MEMBER...` finds the layout of the first program and checks all of them for it.

`ShortMain --places ENTRY[,gc][,index][,pie] PROGRAM OBJECT... +MEMBER...` prints the address and size of each piece of a section in the program. -/
open Short Short.Check

def verify (g : Bound) (c : Request) (path : String) : IO Bool := do
  let b ← IO.FS.readBinFile path
  let r : Except String Layout := do
    let l ← (solve g b c).mapError ("search: " ++ ·)
    check g b l c
    return l
  match r with
  | .ok l =>
    let n := (l.kept.map fun q => g.x[q.1]!.relocs[q.2]!.length).sum
    let chosen := if c.moves then ((entries b).filter (·.kind == 37)).length else l.choices.length
    IO.println s!"correct {path}: {l.kept.length} sections, {n} references, {chosen} resolvers"
    return true
  | .error e => IO.println s!"wrong {path}: {e}"; return false

/-- Look only at the layout of the first program, and name the clause that fails for each. -/
def compare (g : Bound) (c : Request) (paths : List String) : IO UInt32 := do
  let first :: _ := paths | return 2
  let l ← IO.ofExcept (solve g (← IO.FS.readBinFile first) c)
  for path in paths do
    match check g (← IO.FS.readBinFile path) l c with
    | .ok _ => IO.println s!"correct {path}"
    | .error e => IO.println s!"wrong {path}: {e}"
  return 0

/-- The checker for a command: whether it finds a layout, and whether a file is right for one. A program without a loader has other rules. -/
def judge (x : Inputs) (c : Request) (b : ByteArray) : Inputs × Except String Layout × (ByteArray → Layout → Except String Unit) :=
  if c.shared || !(Short.libraries x).isEmpty || (headers b).any (·.kind == 3) then
    let t := names (taken x b) c
    let known := t.base
    (t.own.x,t.solve (reading b known),fun b l => match t.failures (reading b known) l with
      | [] => .ok ()
      | fs => .error ("; ".intercalate (fs.map fun f => s!"[{f.1}] {f.2}")))
  else
    let g := bind x
    (x,solve g b c,fun b l => check g b l c)

/-- `like` checks each file for the layout of the first. -/
def command (like : Bool) (x : Inputs) (c : Request) (paths : List String) : IO UInt32 := do
  let mut layout : Option Layout := none
  let mut ok := true
  for path in paths do
    let b ← IO.FS.readBinFile path
    let (own,found,right) := judge x c b
    let r : Except String Layout := do
      let l ← match layout with
        | some l => pure l
        | none => found.mapError ("search: " ++ ·)
      right b l
      return l
    match r with
    | .ok l =>
      if like then layout := some l
      let n := (l.kept.map fun q => own[q.1]!.relocs[q.2]!.length).sum
      IO.println s!"correct {path}: {l.kept.length} sections, {n} references, {(entries b).length} entries for the loader"
    | .error e =>
      IO.println s!"wrong {path}: {e}"
      ok := false
      if like && layout.isNone then return 1
  return if ok then 0 else 1

def read (files : List String) : IO Inputs := files.toArray.mapM fun f => do
  let member := f.startsWith "+"
  return readObject (← IO.FS.readBinFile (if member then (f.drop 1).toString else f)) member

def places (c : Request) (path : String) (x : Inputs) : IO Unit := do
  let l ← IO.ofExcept (solve (bind x) (← IO.FS.readBinFile path) c)
  for (o,s) in l.kept do
    let t := x.at_ (o,s)
    let mut first := 0
    for i in [:t.size] do
      if i+1 == t.size || l.place o s (i+1) != l.place o s i+1 then
        unless t.threads && t.zeros || l.omits o s i do IO.println s!"{l.place o s first} {i+1-first}"
        first := i+1

def map (path out : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  -- The addresses are those in the file, before any relocation.
  let r := {ready (num b 16 2 == 3) b 0 [] with sites := {}}
  let mut bytes := .empty
  for h in r.loads do
    let first := h.address/page*page
    let size := up page (h.address+h.size)-first
    IO.println s!"{first} {size} {r.access first}"
    for i in [:size] do
      match r.memory (first+i) with
      | some (.byte c) => bytes := bytes.push c.toUInt8
      | _ => throw (.userError "no memory")
  let chosen := if num b 16 2 == 3 then ((entries b).filter (·.kind == 37)).map fun e => ⟨e.site,e.addend⟩ else lists b
  for c in chosen do IO.println s!"resolver {c.site} {c.resolver}"
  if num b 16 2 == 3 then for e in entries b do if e.kind == 8 then IO.println s!"relative {e.site} {e.addend}"
  IO.FS.writeBinFile out bytes

/-- What the model of the loader puts into file `k` of a process. Each file is PATH@BIAS@NUMBER@BELOW, in the order of the search. -/
def process (k : Nat) (files : List String) : IO Unit := do
  let p : Process ← files.mapM fun f => match f.splitOn "@" with
    | [path,bias,number,below] => return {file := ← IO.FS.readBinFile path, bias := bias.toNat!, number := number.toNat!, below := below.toNat!}
    | _ => throw (.userError "expected PATH@BIAS@NUMBER@BELOW")
  let m := p[k]!
  for e in entries m.file do
    let a := m.bias+e.site
    match e.kind, m.target (p.find k) e, m.filled (p.find k) e with
    | 5, some f, _ => IO.println s!"copy {a} {e.width m.file} {f.address}"
    | 36, some f, _ => IO.println s!"descriptor {a} {(f.2.value+e.addend : Int)-f.1.below}"
    | _, _, some (.number v) => IO.println s!"number {a} {v}"
    | _, _, some (.chosen f) => IO.println s!"chosen {a} {f}"
    | kind, _, _ => IO.println s!"nothing {a} {kind}"

/-- All files that a command can name: those on it, libraries in its directories, and the files that scripts name. -/
def gather (words : List String) : IO (Std.HashMap Name ByteArray) := do
  let directories := ((words.filter (·.startsWith "-L")).map (·.drop 2 |>.toString)) ++ ((words.zip (words.drop 1)).filter (·.1 == "-L")).map (·.2)
  let libraries := (words.filter (·.startsWith "-l")).flatMap fun w => directories.map fun d =>
    let n := (w.drop 2).toString
    if n.startsWith ":" then s!"{d}/{n.drop 1}" else s!"{d}/lib{n}."
  let libraries := libraries.flatMap fun p => if p.endsWith "." then [p ++ "so",p ++ "a"] else [p]
  let mut out := {}
  let mut todo := libraries ++ words.filter (!·.startsWith "-") ++ (words.filter fun w => w.startsWith "--" && w.contains '=').map fun w =>
    "=".intercalate ((w.splitOn "=").drop 1)
  while true do
    let path :: rest := todo | break
    todo := rest
    if out.contains (ascii path) || !(← System.FilePath.pathExists path) || (← System.FilePath.isDir path) then continue
    let b ← IO.FS.readBinFile path
    out := out.insert (ascii path) b
    if slice b 0 8 == ascii "!<thin>\n" then
      -- With this file system each file holds its own path.
      let directory := ((ascii path).reverse.dropWhile (· != 47)).reverse
      todo := (members (fun p => some ⟨(p.map Nat.toUInt8).toArray⟩) directory b).map (fun p => String.ofList (p.toList.map fun c => Char.ofNat c.toNat)) ++ todo
    else if b.size < 10000 && (pool (fun _ => none) false [] b).isNone then todo := (scriptWords b).flatMap (fun w =>
      if w.contains '/' then [w] else directories.map fun d => if w.startsWith "-l" then s!"{d}/lib{w.drop 2}.a" else s!"{d}/{w}") ++ todo
  return out

/-- `ENTRY`, with `,gc` for `--gc-sections` `,index` for `--eh-frame-hdr` and `,pie` for `-pie`. -/
def request (s : String) : Request :=
  let words := s.splitOn ","
  {entry := ascii (words.headD ""), collect := words.contains "gc", index := words.contains "index", moves := words.contains "pie"}

def main : List String → IO UInt32
  | ["--map",path,out] => do map path out; return 0
  | "--process" :: k :: files => do process k.toNat! files; return 0
  | "--places" :: c :: path :: files => do places (request c) path (← read files); return 0
  | "--same" :: c :: paths :: files => do compare (bind (← read files)) (request c) (paths.splitOn ",")
  | "--command" :: paths :: words => do
    let files ← gather words
    let some (x,c) := inputs (files[·]?) words opened | IO.eprintln "the command has an option or file without a meaning here"; return 2
    IO.println s!"The command links {x.size} files"
    command false x c (paths.splitOn ",")
  | "--like" :: paths :: words => do
    let files ← gather words
    let some (x,c) := inputs (files[·]?) words opened | IO.eprintln "the command has an option or file without a meaning here"; return 2
    command true x c (paths.splitOn ",")
  | "--files" :: words => do
    let files ← gather words
    let some (x,_) := Command.inputs (files[·]?) words opened | IO.eprintln "the command has an option or file without a meaning here"; return 2
    for o in x do IO.println (" ".intercalate ((o.symbols.toList.filter fun s => s.bind != 0 && s.place != 0).map fun s => show_ s.name))
    return 0
  | c :: paths :: files => do
    let g := bind (← read files)
    let ok ← (paths.splitOn ",").mapM (verify g (request c))
    return if ok.all id then 0 else 1
  | _ => do IO.eprintln "usage: ShortMain ENTRY[,gc][,index][,pie] PROGRAM[,PROGRAM]... OBJECT... [+MEMBER]..."; return 2
