import WasmLinkMeaningBounds

/-! Find the number of each thing in a finished module by following it from
its exports. Nothing depends on this being right, because `check` decides
whether the numbers it finds are consistent. It leaves errors to `check` too. -/
namespace WasmLink.Meaning
open CoreLink

/-- The loader's global that has the name of something the linker would make. -/
def loaded? (out : Module) (value : Nat) : Thing → Option Thing
  | .made name => (out.imports.filter (isGlobal ·.item))[value]?.bind fun i => match i.item with
    | .global type => if i.module = "GOT.mem" ∧ i.name = name then some (.outside "GOT.mem" name (.global type)) else none
    | _ => none
  | _ => none

/-- The number of the thing that a claim is about, if the claim holds. -/
def Claim.solve (out : Module) (s : Preparation) (im : Image) (bits value : Nat) : Claim → Option (Thing × Nat)
  | .thing t offset => some (t, (((value : Int)-offset) % 2^bits).toNat)
  | .pointer t offset => do
    let g ← defined? out isGlobal out.globals value
    return (t, (← constant? g.init)-offset)
  | .loaded t offset => do
    if let some t := loaded? out value t then return (t, value)
    return (t, (← s.global? out value).offset-offset)
  | .stored here t offset => do
    let (_, a) ← s.storedAt? out im here
    match a.base with
    | .given n => return ((loaded? out n t).getD t, n)
    | _ => return (t, (((a.offset : Int)-offset) % 2^bits).toNat)
  | .threadPointer t offset =>
    let new := s.thread.bind (·.sets.lookup value)
    return (t, (← new.map (·.offset+im.threadBase) <|> (firstValue? out value).map (·.offset))-offset)
  | .threadOffset t offset => do
    let g ← defined? out isGlobal out.globals value
    return (t, (← constant? g.init)+im.threadBase-offset)
  | _ => none

/-- The things that a symbol's fields lead to, without looking at the output. -/
def Link.leads (l : Link) (live : List Nat) (t : Thing) : List Thing :=
  let through (f : Nat) (fixups : List Fixup) := fixups.filterMap fun fx =>
    (l.claim {} f (some 0) fx).toOption.bind Claim.thing?
  match t with
  | .func f i => ((l.files[f]?.bind fun o => defined? o.module isFunc o.code i).map
      fun x => through f x.toList).getD []
  | .data f s _ => ((l.segment? f s).map fun (_, _, x) => through f x).getD []
  | .slot t | .command t => [t]
  | .made name =>
    if name.startsWith "__start_" ∨ name.startsWith "__stop_" then
      let section_ := (name.drop (if name.startsWith "__start_" then 8 else 7)).toString
      ((l.section_ section_).filter (l.retains live)).map fun (f, s) => .data f s 0
    else []
  | _ => []

def Link.constructor? (l : Link) (r : Row) : Option Thing :=
  match l.callee r.1 r.2 with
  | .ok (.thing t _) => some t
  | _ => none

/-- What the definitions of some rows are. -/
def Link.things (l : Link) (rows : List Row) : List Thing :=
  rows.filterMap fun r => (l.symbol? r).bind fun s => match l.definition r.1 s with
    | .ok (.thing t _) => some t
    | _ => none

/-- The files whose constructors stay: those that the link was told to
include, and those with something that the exports and these constructors reach.
Also everything that these reach. With `locals`, a live file keeps its local
definitions that must not be stripped. -/
partial def Link.reach (l : Link) (locals : Bool) (roots : List Thing) : List Nat × Std.HashSet Thing :=
  let constructors := l.constructors.filterMap fun r => (l.constructor? r).map (r.1, ·)
  let run (f : Nat) := constructors.filterMap fun (g, t) => if g = f then some t else none
  let retained (f : Nat) := (List.range ((l.files[f]?.map (·.segments.size)).getD 0)).filterMap fun s =>
    if l.keeps f (.data s) ∧ l.flagged (f, s) then some (Thing.data f s 0) else none
  let kept := if locals then l.rows.filter fun r => l.defines r && (l.symbol? r).any fun s =>
    Symbol.noStrip s && Symbol.isLocal s else []
  let retained (f : Nat) := retained f ++ l.things (kept.filter (·.1 = f))
  let rec go (seen : Std.HashSet Thing) (live : List Nat) : List Thing → List Nat × Std.HashSet Thing
    | [] => (live, seen)
    | t :: rest =>
      if seen.contains t then go seen live rest else
        let (live, more) := match t.file? with
          | some f => if live.contains f then (live, []) else
              (f :: live, run f ++ retained f)
          | none => (live, [])
        go (seen.insert t) live (more ++ l.leads live t ++ rest)
  go {} l.direct (l.destructors.toList ++ l.direct.flatMap (fun f => run f ++ retained f) ++ roots)

/-- Where the segments of a section are if it starts at `a`, and its end. Strings are one after another, or with `share`, each is there once. -/
def Link.bounded (l : Link) (memory : ByteArray) (kept : Thing → Bool) (share : Bool) (a : Nat) (section_ : String) : Option (List (Thing × Nat) × Nat) := do
  let segments ← ((l.section_ section_).filter fun (f, s) => match l.segment? f s with
    | some (info, bytes, _) => if Segment.strings info then (stringsOf bytes).any fun q => kept (.data f s q.1) else kept (.data f s 0)
    | none => false).mapM fun (f, s) => (l.segment? f s).map ((f, s), ·)
  let (apart, stop) := segments.foldl (fun (found, a) ((f, s), info, bytes, _) =>
    let a := (a+2^info.align-1)/2^info.align*2^info.align
    (((f, s), info, bytes, a) :: found, a+bytes.size)) ([], a)
  if !share then
    guard (apart.all fun (_, info, bytes, a) => !Segment.strings info || sameBytes memory bytes a 0 bytes.size)
    return (apart.map fun ((f, s), _, _, a) => (.data f s 0, a), stop)
  let shared ← segments.mapM fun ((f, s), _, bytes, _) => do
    let at_ ← (stringsOf bytes).mapM fun q => ((List.range (stop-a)).find? fun i => sameBytes memory bytes (a+i) q.1 q.2).map fun i => (a+i, a+i+q.2)
    return ((Thing.data f s 0, (at_.head?.elim a (·.1))), at_.foldl (fun e q => max e q.2) a)
  return (shared.map (·.1), shared.foldl (fun e x => max e x.2) a)

/-- Give numbers to the things that `t` leads to, knowing its own. `kept` says what the module has, as far as `reach` can tell. -/
def Link.expand (l : Link) (out : Module) (s : Preparation) (memory : ByteArray) (im : Image) (kept : Thing → Bool) (t : Thing)
    (n : Nat) : List (Thing × Nat) :=
  let through (code : Bool) (f here : Nat) (input : Bytes) (fixups : List Fixup) (output : Bytes) :=
    match same code 0 input fixups output with
    | .error _ => []
    | .ok values => values.filterMap fun (fx, v) =>
      match field? fx.kind, l.claim im f (if code then none else some here) fx with
      | some (format, _), .ok c => c.solve out s im format.bits v
      | _, _ => none
  let calls := ((functionAt out n).bind fun (_, body) => ops? body).getD [] |>.filterMap fun
    | .call i => some i
    | _ => none
  let walk := fun a section_ => l.bounded memory kept false a section_
  let shares := fun a section_ => l.bounded memory kept true a section_
  match t with
  | .func f i => (do
      let o ← l.files[f]?
      let g ← defined? o.module isFunc o.module.functions i
      let fixups ← defined? o.module isFunc o.code i
      let (_, body) ← functionAt out n
      -- If the body is not here, this may be a call of it.
      let here := (same true 0 g.body.toList fixups.toList body).toBool
      let (_, body) ← functionAt out (if here then n else calls.headD n)
      return through true f 0 g.body.toList fixups.toList body).getD []
  | .data f i p => (do
      let (info, bytes, fixups) ← l.segment? f i
      if Segment.strings info then none
      return through false f n (bytes.toList.drop p) fixups
        (readBytes memory n (bytes.size-p))).getD []
  | .slot t => ((entryAt out im.table n).map fun i => (t, i)).toList
  | .command t =>
    -- A call of the constructors comes first, if there is one.
    let ends := t :: l.destructors.toList
    if calls.length > ends.length then (.made "__wasm_call_ctors" :: ends).zip calls else ends.zip calls
  | .made "__wasm_call_ctors" =>
    ((l.running im.live kept).zip calls).filterMap fun (r, n) => (l.constructor? r).map (·, n)
  | .made name =>
    if name.startsWith "__start_" then
      let section_ := (name.drop 8).toString
      let (found, stop) := (walk n section_ <|> shares n section_).getD ([], n)
      (.made ("__stop_" ++ section_), stop) :: found
    else if name.startsWith "__stop_" then
      let section_ := (name.drop 7).toString
      let size := ((l.section_ section_).map fun p => (l.segment? p.1 p.2).elim 0 (·.2.1.size)).sum
      -- Padding depends on the start, and strings may be shared, so try what is possible.
      let start (walk : Nat → String → Option (List (Thing × Nat) × Nat)) := (List.range (size+4096)).findSome? fun i =>
        (walk (n-i) section_).bind fun (found, stop) =>
          if i ≤ n ∧ stop = n then some ((.made ("__start_" ++ section_), n-i) :: found) else none
      (start walk <|> start shares).getD []
    else []
  | _ => []

/-- The bounds that a module gives its thread-local block, from the names that
it uses or else from what is in the block. -/
def Link.threads (l : Link) (out : Module) (im : Image) : Image := Id.run do
  let value (name : String) := ((im.at (.made name)).bind (firstValue? out)).map (·.offset)
  let own := im.place.toList.filterMap fun (t, n) => if !l.threadLocal t then none else
    return ((← l.span? t n).start, (← l.span? t n).start+(← l.span? t n).size, ← l.alignment? t)
  -- Start-up code sets `__tls_base`, whether or not anything else uses it.
  let set := (boot? out).bind fun b => ((b.first.sets.filter fun s => (b.others.sets.lookup s.1).isNone).getLast?).map (·.2.offset)
  let base := (value "__tls_base" <|> set).getD (own.foldl (fun a s => min a s.1) (own.head?.elim 0 (·.1)))
  let copied := ((boot? out).bind fun b => b.first.stores.find? (·.start.offset = base)).map (·.size)
  return {im with
    threadBase := base
    threadSize := (value "__tls_size" <|> copied).getD (own.foldl (fun a s => max a (s.2.1-base)) 0)
    threadAlign := (value "__tls_align").getD (own.foldl (fun a s => max a s.2.2) 0) }

partial def Link.follow (l : Link) (out : Module) (s : Preparation) (memory : ByteArray) (im : Image) (kept : Thing → Bool) :
    List (Thing × Nat) → Image
  | [] => im
  | (t, n) :: rest =>
    if im.place.contains t then l.follow out s memory im kept rest else
      -- Look through `im` first. Were it still in use, `insert` would copy it.
      let more := l.expand out s memory im kept t n
      l.follow out s memory {im with place := im.place.insert t n} kept (more ++ rest)

/-- Whether the body at `n` can be that of `t`, by its bytes outside of the fields. -/
def Link.resembles (l : Link) (out : Module) (t : Thing) (n : Nat) : Bool :=
  let fits (f i n : Nat) := (do
    let o ← l.files[f]?
    let g ← defined? o.module isFunc o.module.functions i
    let fixups ← defined? o.module isFunc o.code i
    let (type, body) ← functionAt out n
    return typeAt o.module g.type == some type &&
      (same true 0 g.body.toList fixups.toList body).toBool).getD false
  let calls := (((functionAt out n).bind fun (_, body) => ops? body).getD []).filterMap fun
    | .call i => some i
    | _ => none
  match t with
  | .func f i => fits f i n || calls.length = 1 && calls.any (fits f i)
  | .command (.func f i) => fits f i n || calls.any (fits f i)
  | .outside module name (.func _) => (importsOf out isFunc)[n]?.any fun i => i.module == module && i.name == name
  | _ => true

/-- A place for the stack, where a module does not show one: at the start of memory or behind all data. -/
def Link.guessStack (l : Link) (out : Module) (im : Image) : Option Nat :=
  if l.options.movable then none else
  let size := (l.options.stackSize+15)/16*16
  let spans := im.place.toList.filterMap fun (t, n) => l.span? t n
  let least := ((memory? out).map fun m => m.min*2^(m.page.getD 16)).getD 0
  let last := (spans.foldl (fun a s => max a (s.start+s.size)) 0+15)/16*16+size
  [size, last, least/16*16].find? fun top => size ≤ top && top ≤ least && spans.all fun s =>
    s.size = 0 || top ≤ s.start || s.start+s.size ≤ top-l.options.stackSize

def Link.find (l : Link) (out : Module) (locals : Bool := false) : Image := Id.run do
  let all := List.range l.files.size
  let roots (live : List Nat) (runs : Thing → Bool) (s : Preparation) (im : Image) :=
    let wraps := l.wrapsCommands live runs
    ((boot? out).bind (·.flag)).toList.map (.made flagName, ·.offset) ++
    out.exports.toList.filterMap fun e =>
      -- Several files can use one `export_name`.
      let all := (l.exportClaims wraps e).filterMap fun c => c.solve out s im 32 e.index
      (all.find? fun (t, n) => l.resembles out t n) <|> all.head?
  let (live, seen) := if l.options.gc then l.reach locals (l.things (l.rows.filter l.pins) ++ (roots all (fun _ => true) (preparation out ({} : Image)) ({} : Image)).map (·.1)) else (all, {})
  let kept (t : Thing) := !l.options.gc || seen.contains t
  let memory := startMemory out
  let pinned := l.things (l.rows.filter fun r => live.contains r.1 && l.pins r) ++ (l.running live fun _ => false).filterMap l.constructor?
  let mut im : Image := {live}
  -- Bases are found on the way, so follow everything again after a change.
  for _ in [0:6] do
    let s := preparation out im
    let found := l.follow out s memory {im with place := {}} kept (roots live kept s im)
    -- Nothing leads to a function that stays only because it is `used`, nor to constructors in a module without other code.
    -- So look for their code.
    let found := pinned.foldl (init := found) fun found t =>
      if found.place.contains t ∨ !(t matches .func ..) then found else
      let taken := Std.HashSet.ofList (found.place.toList.filterMap fun (u, n) => match u with | .func .. => some n | _ => none)
      let here := (List.range ((importsOf out isFunc).size+out.functions.size)).find? fun n =>
        !taken.contains n && l.resembles out t n && (l.expand out s memory found kept t n).all fun (u, m) =>
          match found.at u with
          | some at_ => m = at_
          | none => l.resembles out u m
      match here with
      | some n => l.follow out s memory found kept [(t, n)]
      | none => found
    let base (name : String) := (found.at (.made name)).bind fun n =>
      (defined? out isGlobal out.globals n).bind fun g => constant? g.init
    let next : Image := {l.threads out found with
      table := (found.at (.made tableName)).getD 0
      tableBase := (base "__table_base").getD 0
      -- Without code that uses the stack, an export may still show its place.
      stackTop := base "__stack_pointer" <|> found.at (.made "__stack_high") <|>
        (found.at (.made "__stack_low")).map (·+l.options.stackSize)}
    let bases (im : Image) := (im.table, im.tableBase, im.threadBase, im.threadSize, im.at (.made threadName))
    let done := bases next == bases im
    im := next
    if done then break
  return {im with stackTop := im.stackTop <|> l.guessStack out im}

end WasmLink.Meaning
