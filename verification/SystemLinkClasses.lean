import SystemLinkUnwindCheck
import LinkReferenceDynamicRttiPath

/-! The C++ class descriptors of the inputs, by the places where the inputs have them, and the
check that a file has the same graph of classes. A descriptor is known by its symbol, the
exported vtable that it starts with and the symbols that its pointers name, so any compiler's
layout of sections will do. Classes with a base from a library stay out, as their graph is not
in the inputs. -/
namespace SystemLink.Unwinding
open Relr.Elf
open LinkReference (Name)
open LinkReference.Dynamic.Rtti (Base Node shape pointer validate)

variable {x : Image} (m : Atoms x)

def named (x : Image) (k : Key) : Name := letters (x.plan.label k)

/-- The bytes of the name that a descriptor points to. -/
def spelled (x : Image) (k : Key) : List Nat := (named x k).drop 4 ++ [0]

/-- One class descriptor. Each base has the symbol of its own descriptor. -/
structure Class where
  key : Key
  at_ : InputPlace
  vtable : Key
  label : Key
  text : InputPlace
  bases : List (Base × Key)
  flags : Nat
  placed : m.find key = some at_ ∧ m.find label = some text
  /-- The rest of the name can end with a zero byte. -/
  spelling : (named x key).take 4 = letters "_ZTI" ∧ 0 ∉ named x key
  first : x.refers at_ = some (vtable,16) ∧ named x vtable = LinkReference.Dynamic.Rtti.table (shape (bases.map (·.1)))
  second : x.refers (at_.1,at_.2+8) = some (label,0) ∧
    Relr.Store.read (bytes x.plan.atoms[text.1]!.data.data) text.2 (spelled x key).length = spelled x key
  header : 2 ≤ shape (bases.map (·.1)) → flags < 4 ∧
    number x.plan.atoms[at_.1]!.data.data (at_.2+16) 8 = bases.length*2^32+flags
  rows : ∀ i ∈ List.range bases.length, ∃ b ∈ bases[i]?, b.1.name = named x b.2 ∧
    x.refers (at_.1,at_.2+pointer (shape (bases.map (·.1))) i) = some (b.2,0) ∧
    if shape (bases.map (·.1)) = 1 then b.1.offset = 0 ∧ b.1.isVirtual = false ∧ b.1.isPublic = true
    else number x.plan.atoms[at_.1]!.data.data (at_.2+pointer (shape (bases.map (·.1))) i+8) 8 = b.1.word ∧ b.1.valid

variable {m} in
def Class.parents (c : Class m) : List Base := c.bases.map (·.1)

variable {m} in
def Class.form (c : Class m) : Nat := shape c.parents

/-- Read the descriptor of a symbol. -/
def readClass (key : Key) : Result (Class m) := do
  let some at_ := m.find key | throw "missing class descriptor"
  let b := x.plan.atoms[at_.1]!.data.data
  let some (vtable,_) := x.refers at_ | throw "unsupported class descriptor"
  let some (label,_) := x.refers (at_.1,at_.2+8) | throw "missing class name"
  let some text := m.find label | throw "missing class name"
  let some form := (List.range 3).find? fun n => LinkReference.Dynamic.Rtti.table n == named x vtable | throw "unsupported class vtable"
  let count := if form < 2 then form else number b (at_.2+20) 4
  -- No compiler makes more, and a damaged count could be huge.
  require (count < 2^16) "invalid class hierarchy header"
  let bases ← (List.range count).mapM fun i => do
    let p := at_.2+pointer form i
    let some (base,_) := x.refers (at_.1,p) | throw "missing class base"
    let word := if form = 1 then 2 else number b (p+8) 8
    let virt := word % 2 == 1
    return (⟨named x base,if virt then 2^56-word/256 else word/256,virt,word.testBit 1⟩,base)
  let flags := if form < 2 then 0 else number b (at_.2+16) 4
  let placed ← CoreLink.need _ "missing class descriptor"
  let spelling ← CoreLink.need _ "invalid class name"
  let first ← CoreLink.need _ "unsupported class descriptor"
  let second ← CoreLink.need _ "invalid class name"
  let header ← CoreLink.need _ "invalid class hierarchy header"
  let rows ← CoreLink.need _ "invalid class base"
  return ⟨key,at_,vtable,label,text,bases,flags,placed.down,spelling.down,first.down,second.down,header.down,rows.down⟩

variable {m}

/-- The form in which the older reader hands over classes. Its numbers for sections only have to differ. -/
def Class.node (c : Class m) : Node := ⟨named x c.key,c.parents,c.flags,2*c.key,2*c.key+1⟩

/-- Classes whose bases are all among them. The hierarchy flags and the fixed offsets of bases are
those that the ABI prescribes. -/
structure Graph (m : Atoms x) where
  classes : List (Class m)
  unique : (classes.map (named x ·.key)).Nodup
  closed : ∀ c ∈ classes, ∀ b ∈ c.bases, ∃ d ∈ classes, d.key = b.2
  valid : validate (classes.map Class.node) = .ok (classes.map Class.node)

/-- Leave out classes until each has its bases. -/
private def close : Nat → List (Class m) → List (Class m)
  | 0, cs => cs
  | n+1, cs =>
    let keys : Std.HashSet Key := cs.foldl (·.insert ·.key) {}
    let out := cs.filter fun c => c.bases.all (keys.contains ·.2)
    if out.length == cs.length then cs else close n out

/-- The classes among these symbols that both files under comparison have, say. -/
def graph (keep : InputPlace → Bool) : Result (Graph m) := do
  let mut all := []
  for k in [:x.plan.link.source.globals.size] do
    if !(x.plan.label k).startsWith "_ZTI" then continue
    if let .ok c := readClass m k then
      if keep c.at_ && keep c.text then all := c::all
  let cs := close all.length all.reverse
  let unique ← CoreLink.need _ "ambiguous class"
  let closed ← CoreLink.need _ "missing class base"
  match valid : validate (cs.map Class.node) with
  | .error e => throw s!"unsupported class hierarchy: {e}"
  | .ok ns =>
    let same ← CoreLink.need (ns = cs.map Class.node) "ambiguous class"
    return ⟨cs,unique.down,closed.down,valid.trans (congrArg _ same.down)⟩

/-! ## In a file -/

variable {b : ByteArray} (s : Sight m b)

/-- These bytes of the file are a number that stays. -/
def Stays (a n : Nat) : Prop := ∃ p ∈ s.view.offset b a 8, s.Quiet a 8 ∧ number b p 8 = n

instance (a n) : Decidable (Stays s a n) := by unfold Stays; infer_instance

/-- The descriptor at `a` with its name at `t`. -/
structure ClassAt (c : Class m) (a t : Nat) : Prop where
  place : s.place c.at_ = some a ∧ s.place c.text = some t
  vtable : s.Points a c.vtable 16
  label : s.Points (a+8) c.label 0
  text : ∃ p ∈ s.view.offset b t (spelled x c.key).length, s.Quiet t (spelled x c.key).length ∧
    Relr.Store.read (bytes b) p (spelled x c.key).length = spelled x c.key
  header : 2 ≤ c.form → Stays s (a+16) (c.bases.length*2^32+c.flags)
  rows : ∀ i ∈ List.range c.bases.length, ∃ e ∈ c.bases[i]?, s.Points (a+pointer c.form i) e.2 0 ∧
    (c.form ≠ 1 → Stays s (a+pointer c.form i+8) e.1.word)

/-- The addresses of a class in the file, or zero if the file does not have it. -/
def Class.entry (c : Class m) : LinkReference.Dynamic.Rtti.Entry := ⟨named x c.key,c.parents,c.flags,(s.place c.at_).getD 0,(s.place c.text).getD 0⟩

def Graph.entries (g : Graph m) : List LinkReference.Dynamic.Rtti.Entry := g.classes.map (·.entry s)

/-- The file has all classes of the graph. -/
def Graph.In (g : Graph m) : Prop := ∀ c ∈ g.classes, ∃ a t, ClassAt s c a t

def Graph.find (g : Graph m) : Result (PLift (g.In s)) :=
  every g.classes fun c => do
    let some a := s.place c.at_ | throw "missing class descriptor"
    let some t := s.place c.text | throw "missing class name"
    let named := s!"class {x.plan.label c.key}: "
    let place ← CoreLink.need _ (named++"missing descriptor")
    let vtable ← CoreLink.need _ (named++"different vtable")
    let label ← CoreLink.need _ (named++"different name")
    let text ← CoreLink.need _ (named++"different name")
    let header ← CoreLink.need _ (named++"different hierarchy flags")
    let rows ← CoreLink.need _ (named++"different base")
    return ⟨a,t,place.down,vtable.down,label.down,text.down,header.down,rows.down⟩

end SystemLink.Unwinding
