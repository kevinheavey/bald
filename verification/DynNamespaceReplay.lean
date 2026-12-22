import DynNamespaceWorld
import Lean.Data.Json

open Lean Relr.Dynamic Relr.Dynamic.Namespace

private structure Manifest where
  images : List String
  policy : List String
  operations : List (List String)
  deriving FromJson

private def bytes (s : String) : NameBytes := s.toUTF8.data.toList.map UInt8.toNat

private def label (n : NameBytes) : String :=
  (String.fromUTF8? ⟨(n.map UInt8.ofNat).toArray⟩).getD (toString n)

private def flags (xs allowed : List String) : Except String Unit := do
  if xs.any (!allowed.contains ·) || xs.eraseDups.length != xs.length then throw "invalid flags"

private def settings (args : List String) : Except String Settings := do
  flags args ["bind-now","bind-not","dynamic-weak","strict"]
  return ⟨args.contains "dynamic-weak",args.contains "strict",args.contains "bind-not",args.contains "bind-now"⟩

private def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error "expected decimal namespace, generation or relocation address"

private def query (mode key gen name : String) (version : Option String) :
    Except String Namespace.Op := do
  let kind ← match mode with
    | "handle" => pure Lookup.Mode.handle
    | "RTLD_DEFAULT" => pure Lookup.Mode.defaultScope
    | "RTLD_NEXT" => pure Lookup.Mode.next
    | _ => throw "expected handle, RTLD_DEFAULT or RTLD_NEXT"
  return .lookup ⟨kind,bytes key,← number gen,bytes name,version.map bytes⟩

private def loadFlags (args : List String) : Except String Namespace.Flags := do
  flags args ["global","now","no-load","no-delete"]
  return ⟨args.contains "global",args.contains "now",args.contains "no-load",args.contains "no-delete"⟩

private def operation : List String → Except String Namespace.Op
  | "startup"::name::args => do
    flags args ["now"]
    return .startup (bytes name) (args.contains "now")
  | "load"::name::args => do return .load (bytes name) (← loadFlags args)
  | ["close",name,gen] => do return .release (bytes name) (← number gen)
  | ["call",name,gen,site] => do return .invoke (bytes name) (← number gen) (← number site)
  | ["dlsym",mode,key,gen,name] => query mode key gen name none
  | ["dlvsym",mode,key,gen,name,v] => query mode key gen name (some v)
  | _ => .error "bad namespace operation"

private def command : List String → Except String World.Command
  | "new"::name::args => do return .create (bytes name) (← loadFlags args)
  | "in"::id::args => do return .apply (← number id) (← operation args)
  | args => do return .apply 0 (← operation args)

private def outcome : Event → List (String × Json)
  | .started => [("event",toJson "started")]
  | .opened => [("event",toJson "opened")]
  | .failed e => [("event",toJson "failed"),("reason",toJson e)]
  | .closed => [("event",toJson "closed")]
  | .looked scope hit =>
    [("event",toJson (if hit.isSome then "found" else "missing")),("search",toJson (scope.map label)),
     ("target",toJson (hit.map (·.addr))),("owner",toJson (hit.map (label ·.owner))),
     ("version",toJson (hit.bind fun s => s.versionName.map label))]
  | .called pending target =>
    [("event",toJson "called"),("pending",toJson pending),("target",toJson target)]

private def view {c : Catalog} (st : Namespace.State c) (f : Frame c) : Json :=
  let slots := f.obj.rs.map fun r =>
    let jump := match r.expr with | .jump _ => true | _ => false
    Json.mkObj [("site",toJson r.site),("jump",toJson jump),
      ("pending",toJson (jump && f.image.slots.pending r.site)),
      ("word",toJson (Relr.Elf.peek 8 f.image.slots.mem r.site))]
  Json.mkObj [("name",toJson (label f.key)),("generation",toJson f.generation),
    ("base",toJson f.obj.src.bias),("origin",toJson (label f.origin.key)),("initial",toJson (f.initial.map label)),
    ("groups",toJson (f.locals.map (label ·.key))),("scope",toJson ((f.scope st.globals).map label)),
    ("pins",toJson (f.image.pins.map label)),("lookups",toJson (f.lookups.map label)),("slots",toJson slots)]

private def snapshot {c : Catalog} (st : Namespace.State c) : List (String × Json) :=
  let unique := st.unique.map fun s => Json.mkObj [("name",toJson (label s.name)),
    ("owner",toJson (label s.owner)),("address",toJson s.addr)]
  [("serial",toJson st.serial),("unique",toJson unique),("globals",toJson (st.globals.map label)),
    ("handles",toJson (st.handles.map label)),("permanent",toJson (st.permanent.map label)),
    ("frames",toJson (st.frames.map (view st)))]

private def observe {inv : World.Inventory} (multi : Bool)
    (r : World.Reply inv × World.Table inv) : Json :=
  let data := match r.1 with
    | .denied reason => outcome (.failed reason) ++ [("namespace",Json.null)]
    | .localResult n e s => outcome e ++ [("namespace",toJson n)] ++ snapshot s.state
  if !multi then Json.mkObj data else
    let spaces := (World.occupied r.2).filterMap fun id =>
      (r.2 id).map fun s => Json.mkObj (("namespace",toJson id)::snapshot s.state)
    Json.mkObj (("spaces",toJson spaces)::data)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a namespace manifest")
  let path : System.FilePath := file
  let base := path.parent.getD "."
  let input : Manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  let cfg ← IO.ofExcept (settings input.policy)
  let ops ← IO.ofExcept (input.operations.mapM command)
  let sources ← input.images.mapM fun (file : String) => do
    let p := base / file
    let b ← IO.FS.readBinFile p
    pure (Source.mk b 0 (some (bytes file)))
  let w ← IO.ofExcept (World.initial ⟨sources,cfg⟩)
  let history ← IO.ofExcept (World.run w ops)
  let multi := ops.any fun | .apply 0 _ => false | _ => true
  IO.println (Json.compress (toJson (history.map (observe multi))))
