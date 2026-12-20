import DynGroup

/-! Compare all relocation sites, including those in dependencies. Expected
addresses and word values come from the independent native fixture. -/
open Relr Relr.Dynamic

private def name (xs : NameBytes) : String :=
  String.ofList (xs.map Char.ofNat)

private def formatWord (owner : NameBytes) (r : Request) (v : Nat) : String :=
  let (kind,addend) := match r.expr with
    | .relr a => ("relr",a)
    | .relative a => ("relative",a)
    | .absolute _ a => ("absolute",a)
    | .glob _ => ("glob",0)
    | .jump _ => ("jump",0)
  let sym := (r.expr.ref.map (fun s => name s.name)).getD "-"
  let ver := ((r.expr.ref.bind Symbol.versionName).map name).getD "-"
  s!"word {name owner} {r.site} {kind} {sym} {ver} {addend} {v}"

private def observe (symbols : List Symbol) (o : Dso) (rev : Bool) : List String :=
  let ops := o.rs.map Request.lower
  let mem := relocate symbols o.mem o.rs o.src.bias (if rev then ops.reverse else ops)
  o.rs.map fun r => formatWord o.node.soname r (Elf.peek 8 mem r.site)

private def compare (compat : Bool) (root : Source) (libs : List Source) (expected : List String) :
    Except String Unit := do
  if compat then
    match verify root libs with
    | .error "missing provider version" => pure ()
    | _ => throw "strict mode failed to diagnose the missing definitions"
  let p ← if compat then verifyGlibc root libs else verify root libs
  let order :: words := expected | throw "missing scope"
  if order != String.intercalate " " ("order" :: p.order.map name) then throw "scope mismatch"
  let symbols := scopeOf p.objects
  for rev in [false,true] do
    let actual := p.objects.flatMap fun o => observe symbols o rev
    if actual.mergeSort (· ≤ ·) != words.mergeSort (· ≤ ·) then
      throw s!"word mismatch {actual.filter fun w => !words.contains w}"

private def replay (path : String) : IO Unit := do
  let lines := (← IO.FS.lines path).toList
  let label :: body := lines | throw (IO.userError "empty manifest")
  let files := body.takeWhile (fun s => s.startsWith "file ")
  let sources ← files.mapM fun line => do
    let ["file",file,value] := line.splitOn " " | throw (IO.userError "invalid file")
    let some bias := value.toNat? | throw (IO.userError "invalid bias")
    return Source.mk (← IO.FS.readBinFile file) bias none
  let root :: libs := sources | throw (IO.userError "no root")
  match label, compare (label == "compat") root libs (body.drop files.length) with
  | "compat", .ok _ | "accept", .ok _ => pure ()
  | _, .error e =>
    unless label.startsWith "reject " && e.startsWith (label.drop 7) do
      throw (IO.userError s!"{path}: expected {label}, got {e}")
  | _, _ => throw (IO.userError s!"unexpected result for {path}")

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected manifests")
  for path in args do replay path
