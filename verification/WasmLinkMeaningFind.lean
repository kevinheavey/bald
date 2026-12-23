import WasmLinkMeaningMemory

/-! Find the number of each thing in a finished module by following it from
its exports. Nothing depends on this being right, because `check` decides
whether the numbers it finds are consistent. It leaves errors to `check` too. -/
namespace WasmLink.Meaning
open CoreLink

def Claim.thing? : Claim → Option Thing
  | .thing t _ | .pointer t _ | .loaded t _ | .stored _ t _ | .threadPointer t _ | .threadOffset t _ => some t
  | _ => none

/-- The number of the thing that a claim is about, if the claim holds. -/
def Claim.solve (out : Module) (s : Startup) (threadBase bits value : Nat) : Claim → Option (Thing × Nat)
  | .thing t offset => some (t, (((value : Int)-offset) % 2^bits).toNat)
  | .pointer t offset => do
    let g ← defined? out isGlobal out.globals value
    return (t, (← constant? g.init)-offset)
  | .loaded t offset => do return (t, (← s.global? out value).offset-offset)
  | .stored here t offset => do
    let (_, a) ← s.stored? here
    match a.base with
    | .given n => return (t, n)
    | _ => return (t, (((a.offset : Int)-offset) % 2^bits).toNat)
  | .threadPointer t offset => return (t, (← firstValue? out value)-offset)
  | .threadOffset t offset => do
    let g ← defined? out isGlobal out.globals value
    return (t, (← constant? g.init)+threadBase-offset)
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

/-- The files whose constructors run: those that the link was told to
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

/-- Give numbers to the things that `t` leads to, knowing its own. -/
def Link.expand (l : Link) (out : Module) (s : Startup) (memory : ByteArray) (im : Image) (kept : Nat × Nat → Bool) (t : Thing)
    (n : Nat) : List (Thing × Nat) :=
  let through (code : Bool) (f here : Nat) (input : Bytes) (fixups : List Fixup) (output : Bytes) :=
    match same code 0 input fixups output with
    | .error _ => []
    | .ok values => values.filterMap fun (fx, v) =>
      match field? fx.kind, l.claim im f (if code then none else some here) fx with
      | some (format, _), .ok c => c.solve out s im.threadBase format.bits v
      | _, _ => none
  let calls := ((functionAt out n).bind fun (_, body) => ops? body).getD [] |>.filterMap fun
    | .call i => some i
    | _ => none
  let walk (a : Nat) (section_ : String) : List (Thing × Nat) × Nat :=
    ((l.section_ section_).filter kept).foldl (fun (found, a) (f, s) => match l.segment? f s with
      | some (info, bytes, _) =>
        let a := (a+2^info.align-1)/2^info.align*2^info.align
        ((.data f s 0, a) :: found, a+bytes.size)
      | none => (found, a)) ([], a)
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
    ((l.running im.live).filterMap l.constructor?).zip calls
  | .made name =>
    if name.startsWith "__start_" then
      let section_ := (name.drop 8).toString
      let (found, stop) := walk n section_
      (.made ("__stop_" ++ section_), stop) :: found
    else if name.startsWith "__stop_" then
      let section_ := (name.drop 7).toString
      let size := (walk 0 section_).2
      -- Padding depends on the start, so try the few that are possible.
      ((List.range 4096).findSome? fun i =>
        let start := n-size+i
        if (walk start section_).2 = n then some [(.made ("__start_" ++ section_), start)] else none).getD []
    else []
  | _ => []

/-- The bounds that a module gives its thread-local block, from the names that
it uses or else from what is in the block. -/
def Link.threads (l : Link) (out : Module) (im : Image) : Image := Id.run do
  let value (name : String) := (im.at (.made name)).bind (firstValue? out)
  let own := im.place.toList.filterMap fun (t, n) => if !l.threadLocal t then none else
    return ((← l.span? t n).start, (← l.span? t n).start+(← l.span? t n).size, ← l.alignment? t)
  -- Start-up code sets `__tls_base`, whether or not anything else uses it.
  let set := ((boot? out).bind (·.first.sets.getLast?)).map (·.2.n)
  let base := (value "__tls_base" <|> set).getD (own.foldl (fun a s => min a s.1) (own.head?.elim 0 (·.1)))
  return {im with
    threadBase := base
    threadSize := (value "__tls_size").getD (own.foldl (fun a s => max a (s.2.1-base)) 0)
    threadAlign := (value "__tls_align").getD (own.foldl (fun a s => max a s.2.2) 0) }

partial def Link.follow (l : Link) (out : Module) (s : Startup) (memory : ByteArray) (im : Image) (kept : Nat × Nat → Bool) :
    List (Thing × Nat) → Image
  | [] => im
  | (t, n) :: rest =>
    if im.place.contains t then l.follow out s memory im kept rest else
      -- Look through `im` first. Were it still in use, `insert` would copy it.
      let more := l.expand out s memory im kept t n
      l.follow out s memory {im with place := im.place.insert t n} kept (more ++ rest)

def Link.find (l : Link) (out : Module) (locals : Bool := false) : Image := Id.run do
  let all := List.range l.files.size
  let s := startup out
  let roots (live : List Nat) (base : Nat) :=
    let wraps := l.wrapsCommands live
    ((boot? out).bind (·.flag)).toList.map (.made flagName, ·) ++
    out.exports.toList.filterMap fun e => (l.exportClaims wraps e).findSome? fun c => c.solve out s base 32 e.index
  let (live, seen) := if l.options.gc then l.reach locals (l.things (l.rows.filter l.pins) ++ (roots all 0).map (·.1)) else (all, {})
  let kept (p : Nat × Nat) := !l.options.gc || seen.contains (.data p.1 p.2 0)
  let memory := startMemory out
  let mut im : Image := {live}
  -- Bases are found on the way, so follow everything again after a change.
  for _ in [0:4] do
    let found := l.follow out s memory {im with place := {}} kept (roots live im.threadBase)
    let base (name : String) := (found.at (.made name)).bind fun n =>
      (defined? out isGlobal out.globals n).bind fun g => constant? g.init
    let next := {l.threads out found with
      table := (found.at (.made tableName)).getD 0
      tableBase := (base "__table_base").getD 0
      -- Without code that uses the stack, an export may still show its place.
      stackTop := base "__stack_pointer" <|> found.at (.made "__stack_high") <|>
        (found.at (.made "__stack_low")).map (·+l.options.stackSize)}
    let done := next.table = im.table ∧ next.tableBase = im.tableBase ∧ next.threadBase = im.threadBase
    im := next
    if done then break
  return im

end WasmLink.Meaning
