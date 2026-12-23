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

structure Inputs where
  objects : List ByteArray
  direct : List InputFile
  runtime : List InputFile
  selection : Option (List Library)

def Inputs.scope (fs : Inputs) (flavor : Order) : Pie.Scope :=
  match flavor with
  | .gnu => {}
  | .lld =>
    let uses := fs.selection.toList.flatten.flatMap fun d => d.provides ++ d.demands
    {lld := true, command := uses.map fun (n,v) => ⟨n,v,false⟩}

end LinkReference.Dynamic.Selection
