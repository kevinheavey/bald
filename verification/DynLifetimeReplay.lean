import DynLifetimeRuntime

open Relr.Dynamic Relr.Dynamic.Lifetime

private def key (a : Char) : NameBytes := (a.toUpper :: ".so".toList).map Char.toNat

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "invalid number")
  return n

/-- Expand an outer script and one-shot nested scripts at callback boundaries.
Check return boundaries as well as the order of hook invocations. -/
private def simulate (c : Catalog) (names : List (Nat × Char)) (script nested : String) :
    IO String := do
  let mut triggers := []
  if nested != "-" then
    for pair in nested.splitOn "," do
      let [name,body] := pair.splitOn "=" | throw (IO.userError "bad trigger")
      triggers := (name,body.toList) :: triggers
  let mut state : State := {}
  let mut frames := [script.toList]
  let mut result := ""
  let mut ops := []
  let mut events := []
  for _ in [:4096] do
    let mut op := Op.resume
    match frames with
    | (ch::rest) :: outer =>
      op := if ch.isUpper then .acquire (key ch) else .release (key ch)
      frames := [] :: rest :: outer
    | [[]] =>
      unless state == {} && triggers.isEmpty do throw (IO.userError "unbalanced trace")
      unless Lifetime.run c {} ops.reverse == some (state,events.reverse) do
        throw (IO.userError "history differs from incremental steps")
      return result
    | _ => pure ()
    let some (t,e) := step c state op | throw (IO.userError "invalid transition")
    state := t
    ops := op :: ops
    events := e :: events
    match e with
    | .called a =>
      let some ch := names.lookup a | throw (IO.userError s!"unknown callback {a}")
      result := result.push ch
      if let some body := triggers.lookup (String.singleton ch) then
        triggers := triggers.erase (String.singleton ch,body)
        frames := body :: frames.drop 1
    | .returned =>
      frames := frames.drop 1
      result := result.push '|'
    | _ => pure ()
  throw (IO.userError "script limit exceeded")

open Retention

private def owner := key 'I'

private def pinnedCatalog : Catalog := fun k =>
  if k == owner then some [⟨⟨owner,[]⟩,⟨[],['I'.toNat],['D'.toNat]⟩⟩] else none

structure Driver where
  state : State := {}
  pending : Stack := []
  trace : String := ""

private def Driver.pop (d : Driver) (target : Target) : Driver :=
  let (calls,next) := unwind target d.pending
  {d with pending := next, trace := d.trace ++ String.ofList (calls.map Char.ofNat)}

private def Driver.request (d : Driver) (op : Lifetime.Op)
    (guards : List NameBytes := []) : IO Driver := do
  let some (s,_) := protectedStep guards pinnedCatalog d.state op | throw (IO.userError "bad handle")
  let mut r := {d with state := s}
  for _ in [:work s.pending] do
    if r.state.pending.isEmpty then break
    let some (t,e) := step pinnedCatalog r.state .resume | throw (IO.userError "bad resume")
    r := {r with state := t}
    if let .called a := e then
      if a == 'I'.toNat then
        let regs := ['a','b'].map fun (ch : Char) => Registration.mk (.unload owner) owner ch.toNat
        r := {r with pending := register r.pending regs}
      else
        r := r.pop (.unload owner)
      r := {r with trace := r.trace.push (Char.ofNat a)}
  unless r.state.pending.isEmpty do throw (IO.userError "queue failed to drain")
  return r

private def retainedTrace (mode : String) : IO String := do
  let sticky := if mode == "nodelete" || mode == "flag" then [owner] else []
  let mut d ← Driver.request {} (.acquire owner)
  if mode == "thread" then
    let regs := ['x','y'].map fun (ch : Char) => Registration.mk (.thread 1) owner ch.toNat
    d := {d with pending := register d.pending regs}
  let extra := pins sticky d.pending
  for k in extra do d ← d.request (.acquire k)
  d ← d.request (.release owner) extra
  d := {d with trace := d.trace.push '|'}
  unless (protectedStep extra pinnedCatalog d.state (.release owner)).isNone do
    throw (IO.userError "ordinary close consumed reserved handle")
  if mode == "thread" then
    d := d.pop (.thread 1)
    d := {d with trace := d.trace.push '/'}
  -- glibc revisits a TLS-retained map on the next collection.
  d ← d.request (.acquire owner)
  for k in extra do
    if !sticky.contains k then d ← d.request (.release k)
  d ← d.request (.release owner) sticky
  d := {d with trace := d.trace.push '|'}
  for k in sticky do d ← d.request (.release k)
  unless d.pending.isEmpty && d.state == {} do throw (IO.userError "leaked reference")
  return d.trace

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one manifest")
  let lines := (← IO.FS.lines path).toList
  let mut files : List Source := []
  let mut names := []
  for line in lines.takeWhile (· != "") do
    let file::base::pairs := line.splitOn " " | throw (IO.userError "bad file")
    files := {
      bytes := ← IO.FS.readBinFile file, bias := ← number base,
      pathName := some (file.toUTF8.data.toList.map UInt8.toNat) } :: files
    for pair in pairs do
      let [addr,label] := pair.splitOn ":" | throw (IO.userError "bad symbol")
      let [ch] := label.toList | throw (IO.userError "bad label")
      names := (← number addr,ch) :: names
  let images ← IO.ofExcept (files.mapM Mixed.image)
  let cfg : Runtime.Config := ⟨.now,false,fun _ _ => 0,0,fun _ => none,0⟩
  let mut plans := []
  for file in files do
    let p ← IO.ofExcept (verify file (files.filter fun src => src.bias != file.bias))
    let os ← IO.ofExcept (plan p)
    let some root := images.find? (fun i => i.src.bias == file.bias)
      | throw (IO.userError "missing runtime image")
    let g ← IO.ofExcept (Runtime.check cfg root (images.filter fun i => i.src.bias != file.bias))
    let mixed ← IO.ofExcept (Runtime.lifetimePlan g [] false)
    unless mixed == os do throw (IO.userError "mixed and eager lifetimes diverged")
    plans := (p.main.node.soname,mixed) :: plans
  let c : Catalog := fun k => plans.lookup k
  for line in lines.drop (files.length+1) do
    let [script,nested,expected] := line.splitOn " " | throw (IO.userError "bad script")
    let actual ← if script == "!" then retainedTrace nested else simulate c names script nested
    unless actual == expected do
      throw (IO.userError s!"{script} {nested} yielded {actual}, glibc yielded {expected}")
  let a := key 'A'
  unless (step c {} (.release a)).isNone && (step c {} .resume).isNone &&
      (step c {} (.acquire (key 'Z'))).isNone &&
      (Lifetime.run c {} [.acquire a,.release a,.release a]).isNone do
    throw (IO.userError "invalid history accepted")
  let node : Node := ⟨a,[key 'Z']⟩
  let malformed : Lifecycle.Item := ⟨node,⟨[],[],[]⟩⟩
  unless (arrange [node] 1 [] [malformed]).isNone do
    throw (IO.userError "missing dependency treated as cyclic")
