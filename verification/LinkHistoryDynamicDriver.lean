import LinkHistoryDynamicInvocation

/-! Bind the Rust driver state and file snapshots to the parsed request.
Fast calls see the direct files at the cache probe but never expand them.
A full call also supplies the ordinary objects, DSO names and backend
file order seen at preparation. -/
namespace LinkHistoryDynamic
open LinkDelta.Dynamic LinkReference.Dynamic
open LinkObjects.Observed (Kind)

def configuration (r : Request) : String :=
  let mode := if r.interp.isSome then "Pie" else "Shared"
  let hash := match r.output.hashStyle with
    | .gnu => "Gnu" | .sysv => "Sysv" | .both => "Both"
  let symbolic := match r.binding with
    | .ordinary => "Off" | .all => "All" | .functions => "Functions"
  s!"dynamic {mode} {r.now.toNat} {r.output.relro.toNat} {r.output.packRelative.toNat} " ++
    s!"{r.output.newDtags.toNat} {hash} {symbolic}"

def filenames (v : Invocation) : List String :=
  (((v.args.dropWhile (· != "-o")).drop 2).filter (fun x =>
    x != "--as-needed" && x != "--no-as-needed"))

def snapshot (s : Project) : Input → Option (Array UInt8)
  | .object b => some b.data
  | .library i _ => (s.native i).map ByteArray.data

def Captured (s : Project) (v : Invocation) (r : Request) (raw : List ByteArray) :=
  (filenames v).length = r.inputs.length ∧ raw.length = r.inputs.length ∧
    ∀ i ∈ List.range r.inputs.length,
      (r.inputs[i]?).bind (snapshot s) = (raw[i]?).map ByteArray.data ∧
      ((filenames v)[i]?.bind v.read).map ByteArray.data = (raw[i]?).map ByteArray.data

instance (s v r raw) : Decidable (Captured s v r raw) := by
  unfold Captured
  infer_instance

theorem Captured.input {s v r raw} (h : Captured s v r raw)
    {i : Nat} {x} (atIndex : r.inputs[i]? = some x) :
    ∃ b, raw[i]? = some b ∧ snapshot s x = some b.data ∧
      ((filenames v)[i]?.bind v.read).map ByteArray.data = some b.data := by
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  have valid : i < raw.length := h.2.1.symm ▸ lt
  obtain ⟨entry,contents⟩ := h.2.2 i (List.mem_range.mpr lt)
  rw [atIndex,List.getElem?_eq_getElem valid] at entry
  rw [List.getElem?_eq_getElem valid] at contents
  exact ⟨_,List.getElem?_eq_getElem valid,entry,contents⟩

private def files (v : Invocation) (r : Request) : List String :=
  ((filenames v).zip r.inputs).map fun (path,x) =>
    let flag := match x with | .object _ => false | .library _ a => a
    s!"input {path} {flag.toNat}"

private def expansion (v : Invocation) (r : Request) (system : List String) : List String :=
  let inputs := (filenames v).zip r.inputs
  let units := inputs.map fun (path,x) => match x with
    | .object _ => s!"object {path}"
    | .library i a => s!"dso {name i} {a.toNat}"
  let objects := inputs.filterMap fun (path,x) => match x with
    | .object _ => some s!"selected {path}"
    | _ => none
  let dsos := r.inputs.filterMap fun x => match x with
    | .library i _ => some s!"prepared {name i}"
    | _ => none
  units ++ system.map (fun path => s!"dso {path} 0") ++ ["prepare ok"] ++ objects ++ dsos ++
    system.map (fun path => s!"prepared {path}")

/-- A TLS command can supply the glibc loader after the user inputs.
It has the same name on disk and in its SONAME and is never as-needed. -/
def driver (v : Invocation) (r : Request) (k : Kind) (system : List String := []) : List String :=
  ["argv " ++ String.intercalate " " v.args,configuration r] ++ files v r ++
    system.map (fun path => s!"input {path} 0") ++
    (if k.warm then events k else
      k.probe ++ expansion v r system ++ (events k).drop (k.probe.length+1))

end LinkHistoryDynamic
