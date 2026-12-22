import LinkReferenceDynamicRuntimeClasses

/-! Follow a PC-relative indirect pointer through its actual loader
request. A type_info COPY can be referenced by either a relative
relocation or an absolute reference to the executable's dynamic row. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record)
open TlsCompare (initial)
open Exceptions (Language TypeEntry)

def personality (l : Language) : Import :=
  ⟨l.personality,2,l.library,l.version.map (·.name)⟩

def Absolute (o : Image) (rs : List Record) (p : Nat) (a : Import) :=
  let i := o.raw.findIdx (·.name == a.name)
  Imported o i a ∧ i ∉ o.ver.locals ∧ Record.mk p 1 i 0 false ∈ rs

instance (o rs p a) : Decidable (Absolute o rs p a) := by unfold Absolute; infer_instance

def Copied (o : Image) (rs : List Record) (p : Nat) (name : Name) :=
  let i := o.raw.findIdx (·.name == name)
  ∃ d ∈ o.raw[i]?, Copy o rs name d.value ∧
    (Record.mk p 8 0 d.value false ∈ rs ∨ Record.mk p 1 i 0 false ∈ rs)

instance (o rs p name) : Decidable (Copied o rs p name) := by unfold Copied; infer_instance

variable {x : Subject} {b : ByteArray} {s : Scan x b}

def Static (s : Scan x b) (ref : Bool) (p : Nat) :=
  ∃ f ∈ x.labels, f.name = RustStd.personality ∧
  ∃ q ∈ (position x s.obj (symbols s.obj) ref f).toOption,
    q.label = f ∧ Caller s ref q ∧ Record.mk p 8 0 q.address false ∈ s.rows

instance (s : Scan x b) (ref p) : Decidable (Static s ref p) := by unfold Static; infer_instance

def Dispatch (s : Scan x b) (ref : Bool) (l : Language) (p : Nat) :=
  if l = .staticRust then Static s ref p else Absolute s.obj s.rows p (personality l)

instance (s : Scan x b) (ref l p) : Decidable (Dispatch s ref l p) := by
  unfold Dispatch
  infer_instance

def Resolved (ds : Classes s) (p : Nat) (name : Name) :=
  if Cxx.imported name then
    Absolute s.obj s.rows p (typeImport name) ∨ Copied s.obj s.rows p name
  else ∃ d ∈ ds.nodes, d.name = name ∧ (pointers s.obj s.rows).relative p d.address

instance (ds : Classes s) (p name) : Decidable (Resolved ds p name) := by
  unfold Resolved
  infer_instance

def Source.target (a : Source) (f : Frame) (t : TypeEntry) := f.lsda+field a.body t

def Typed (ds : Classes s) (ref : Bool) (f : Frame) (a : Source) (t : TypeEntry) :=
  let p := a.target f t
  let m := initial s.obj
  let slot := point m p
  0 < t.index ∧ 4*t.index ≤ a.body.payload.length ∧
  (ref = true → slot = t.slot) ∧ slot ≠ p ∧ Relative m p p slot ∧ Resolved ds slot t.name

instance (ds : Classes s) (ref f a t) : Decidable (Typed ds ref f a t) := by
  unfold Typed
  infer_instance

def Attached (c : Catalog s) (ds : Classes s) (ref : Bool) (f : Frame) (a : Source) :=
  match f.kind with
  | .handler slot =>
    (ref = true → a.cie = f.cie ∧ a.slot = slot ∧ a.body.row = f.row ∧ a.body.lsda = f.lsda) ∧
    Frames.Cfa.decode a.body.instructions = some f.ops ∧
    Dispatch s ref a.language slot ∧ a.Installed s.obj s.rows c.index c.stop f.lsda ∧
    ∀ t ∈ a.body.types, Typed ds ref f a t
  | _ => False

instance (c : Catalog s) (ds : Classes s) (ref f a) : Decidable (Attached c ds ref f a) := by
  unfold Attached
  split <;> infer_instance

def weakType (s : Scan x b) (f : Frame) (a : Source) (t : TypeEntry) :=
  if Cxx.imported t.name then none
  else weakName s.obj s.rows (point (initial s.obj) (a.target f t))

end LinkReference.Dynamic.RuntimeCompare.Unwind
