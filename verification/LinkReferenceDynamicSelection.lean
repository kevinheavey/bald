import LinkReferenceDynamicTlsBatch

/-! GNU mode sees preceding regular demands and unresolved strong
imports of retained DSOs. LLD mode sees the entire regular batch. In both modes, a later occurrence
of a discarded SONAME can still be retained. -/
namespace LinkReference.Dynamic.Selection
open Relr.Elf Relr.Elf.Objects

abbrev Key := Name × Option Name

def keys (name : Name) (version : Option Name) (nondefault : Bool) : List Key :=
  if nondefault && version.isNone then [] else
  if nondefault || version.isNone then [(name,version)] else [(name,none),(name,version)]

def provided (i : Import) (nondefault : Bool := false) := keys i.name i.version nondefault

structure Regular where
  definitions : List Key := []
  requests : List Key := []

def Regular.add (r : Regular) (b : ByteArray) (fallback : Option Name) (script : VersionScript) :
    Except String Regular := do
  let f ← readInfoAs 8 1 b
  let mut state := r
  for s in f.symbols do
    if s.binding == 0 then continue
    if s.sect != 0 then
      let (name,v,marked) ← definitionName s.name
      if marked then continue
      let (_,assigned) := script.assign name v fallback
      let names := keys name (assigned.map (·.name)) (assigned.any (·.hidden))
      state := {state with definitions := names ++ state.definitions}
    else if Batch.strong s && s.name != ascii "_GLOBAL_OFFSET_TABLE_" then
      let (name,v) ← spelling s.name
      state := {state with requests := (name,v.map (·.name)) :: state.requests}
  return state

inductive Order where
  | gnu
  | lld
  deriving DecidableEq

structure Library where
  input : InputFile
  soname : Name
  provides : List Key
  prior : Regular
  asNeeded : Bool
  tlsProvider : Bool := false
  order : Order := .gnu
  demands : List Key := []
  needed : List Name := []

/-- A DSO's undefined symbols may precede the first hash bucket.
Read the entire validated table, including their version requirements. -/
def strongKeys (o : Relr.Dynamic.Mixed.Image) : List Key :=
  let rows := Relr.Dynamic.symbolsOf o.src o.dir o.ver o.raw
  (rows.filter fun s => !s.defined && !s.weak && !s.bindLocal).map
    fun s => (s.name,s.versionName)

def FromLibrary (kept : List Library) (d : Library) (k : Key) :=
  d.order = .gnu ∧ (∀ p ∈ kept, d.soname ∉ p.needed) ∧ ∃ p ∈ kept, k ∈ p.demands

instance (kept d k) : Decidable (FromLibrary kept d k) := by
  unfold FromLibrary
  infer_instance

def Cause (kept : List Library) (d : Library) :=
  d.asNeeded = false ∨ ∃ k ∈ d.provides, (k ∈ d.prior.requests ∨ FromLibrary kept d k) ∧
    k ∉ d.prior.definitions ∧ ∀ p ∈ kept, k ∉ p.provides

instance (kept d) : Decidable (Cause kept d) := by
  unfold Cause
  infer_instance

def keep (kept : List Library) (d : Library) :=
  if d.soname ∉ kept.map Library.soname ∧ Cause kept d then kept ++ [d] else kept

def selected (ds : List Library) := ds.foldl keep []

def tlsKeys (m : Relr.Dynamic.Tls.Module) : List Key :=
  m.defs.map fun s => (s.name,none)

/-- TLS values are module-relative offsets bounded by PT_TLS. -/
def candidate (prior : Regular) (input : InputFile) (asNeeded : Bool) :
    Except String Library := do
  let b := input.bytes
  match Provider.read input.source with
  | .ok lib =>
    let o := lib.file
    let exports := (Provider.offersOf o).flatMap fun d => provided d.toImport d.hidden
    return {input, soname := o.dir.soname, provides := exports, prior, asNeeded,
            demands := strongKeys o, needed := o.dir.needed}
  | .error e =>
    let .ok [lib] := TlsUse.providers [b] | throw e
    let keys := tlsKeys lib.mod ++ lib.ordinary.flatMap (provided ·)
    return {input, soname := lib.mod.name, provides := keys, prior, asNeeded, tlsProvider := true,
            demands := lib.image.toList.flatMap strongKeys,
            needed := lib.image.toList.flatMap (·.dir.needed)}

def candidates (order : Order) (inputs : List (Bool × InputFile)) (fallback : Option Name)
    (abi : List Import) (script : VersionScript := {}) :
    Except String (List Library) := do
  let mut prior : Regular := { definitions := abi.flatMap fun i => provided i }
  let mut ds := []
  for (asNeeded,b) in inputs do
    if number b.bytes 16 2 == 1 then
      prior ← prior.add b.bytes fallback script
    else
      ds := (← candidate prior b asNeeded) :: ds
  return match order with
    | .gnu => ds.reverse
    | .lld => ds.reverse.map fun d => {d with prior, order := .lld}

structure Inputs where
  objects : List ByteArray
  direct : List InputFile
  runtime : List InputFile
  selection : Option (List Library)

/-- Retained files alone may satisfy a direct import. A discarded file
can still supply a snapshot for another library's DT_NEEDED edge. -/
def prepare (order : Order) (inputs : List (Bool × InputFile)) (runtime : List InputFile)
    (fallback : Option Name) (abi : List Import) (script : VersionScript := {})
    (live : Option (List Key) := none) : Except String Inputs := do
  let (regular,libs) := inputs.partition fun (_,b) => number b.bytes 16 2 == 1
  let objects := regular.map (·.2.bytes)
  if !libs.any Prod.fst then return ⟨objects,libs.map Prod.snd,runtime,none⟩
  let ds ← candidates order inputs fallback abi script
  -- GNU evaluates as-needed before collection. LLD retains a library
  -- only for a live request when section collection is enabled.
  let ds := match order,live with
    | .lld,some ns => ds.map fun d =>
      {d with prior.requests := d.prior.requests.filter ns.contains}
    | _,_ => ds
  let active := selected ds
  let names := active.map Library.soname
  let mut extra := []
  for d in ds do
    -- A discarded TLS provider cannot satisfy an ordinary indirect edge.
    if !d.tlsProvider && !names.contains d.soname && !runtime.contains d.input &&
        !extra.any (fun p : Library => p.soname == d.soname) then
      extra := d :: extra
  return ⟨objects,active.map Library.input,runtime ++ extra.reverse.map Library.input,some ds⟩

def Inputs.scope (fs : Inputs) (flavor : Order) : Pie.Scope :=
  match flavor with
  | .gnu => {}
  | .lld =>
    let uses := fs.selection.toList.flatten.flatMap fun d => d.provides ++ d.demands
    {lld := true, command := uses.map fun (n,v) => ⟨n,v,false⟩}

def Matches (x : Inputs) (names : List Name) :=
  ∀ ds ∈ x.selection.toList, names = (selected ds).map Library.soname

instance (x names) : Decidable (Matches x names) := by
  unfold Matches
  infer_instance

def check (x : Inputs) (names : List Name) :=
  need (decide (Matches x names)) "retained dependencies differ"

end LinkReference.Dynamic.Selection
