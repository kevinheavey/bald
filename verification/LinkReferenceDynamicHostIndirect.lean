import LinkReferenceDynamicHost

/-! Open plugins may have public IFUNCs, local IRELATIVE slots and
host imports in the same file. A host check lowers their records in one
scope. Without a snapshot only the declared host imports are deferred. -/
namespace LinkReference.Dynamic.Host.Indirect
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Entry Record)

def context (exe : Option ByteArray) (hs : List Image) : Extended.Context :=
  ⟨hs,exe.isNone⟩

def functionType (r : DynSym) :=
  if r.info%16 == 10 then {r with info := r.info-8} else r

def winner (scope : List Image) (s : Entry) :=
  (Runtime.choose false (Runtime.entries scope) s.sym).toOption.join

def Supplied (j : Asked) (k : Nat) (i : Import) (hs scope : List Image) (s : Entry) :=
  ∃ x ∈ (winner scope s).toList, publicRow x.sym ∧ Kind j k i (functionType x.raw) ∧
    x.sym.addr + max 1 x.size < 2^47 ∧
    ∃ h ∈ hs, x.sym.owner = h.dir.soname ∧
      Runtime.permission h x.raw.value (max 1 x.size)
        (if (functionType x.raw).info%16 == 2 then 0 else 2)

instance (j k i hs scope s) : Decidable (Supplied j k i hs scope s) := by
  unfold Supplied
  infer_instance

def Obligation (j : Asked) (link : Extended.Object) (root : Image) (ctx : Extended.Context) (scope : List Image)
    (k : Nat) (i : Import) :=
  ∃ s ∈ (Runtime.atIndex root k).toList, s.sym.name = i.name ∧ s.sym.defined = false ∧
    (required j i → i.version = none ∧ s.sym.versionName = none ∧ s.sym.weak = false ∧
      s.sym.visibility = 0 ∧ s.sym.bindLocal = false ∧
      (∃ r ∈ Resolver.Records root, r.index = k) ∧
      ∀ r ∈ Resolver.Records root, r.index = k →
        (r.kind = 1 ∨ r.kind = 6 ∨ r.kind = 7) ∧
        (ctx.defer = false → Extended.application link none root r ctx)) ∧
    (ctx.defer = false →
      required j i ∨ (search false ((Runtime.entries scope).map Entry.sym) s.sym).any
        (fun w => !fresh ctx.hosts w.owner) →
      Supplied j k i ctx.hosts scope s)

instance (j link root ctx scope k i) : Decidable (Obligation j link root ctx scope k i) := by
  unfold Obligation
  infer_instance

/-- A shared object in the scope of the program that opens it, with these results of all resolvers. -/
structure Scoped (j : Asked) (link : Extended.Object) (root : Image) (exe : Option ByteArray) (answer : Ifunc.Returns) where
  hosts : List Image
  group : Extended.Group link none root answer (context exe hosts)
  loaded : Startup exe group.files hosts
  newRoot : fresh hosts root.dir.soname
  openable : exe.isSome → ∀ d ∈ root::group.libs, d.dir.noOpen = false
  obligations : ∀ ki ∈ j.rows,
    Obligation j link root (context exe hosts) (hosts ++ root::group.libs) ki.1 ki.2

def openIn (j : Asked) (link : Extended.Object) (root : Image) (exe : Option ByteArray) (answer : Ifunc.Returns) :
    Except String (Scoped j link root exe answer) := do
  let ⟨files,hf⟩ ← Extended.witness (link.libraries.mapM Mixed.image)
  let ⟨hs,loaded⟩ ← host exe files
  let ⟨new⟩ ← Extended.require (fresh hs root.dir.soname) "plugin already in host scope"
  let ctx := context exe hs
  let g ← Extended.groupFrom link none root answer files hf ctx
  let ⟨openable⟩ ← Extended.require (exe.isSome → ∀ d ∈ root::g.libs, d.dir.noOpen = false)
    "shared object cannot be dlopen()ed"
  let ⟨rows⟩ ← Extended.require (∀ ki ∈ j.rows,
    Obligation j link root ctx (hs ++ root::g.libs) ki.1 ki.2)
    "missing or incompatible host definition"
  have same : g.files = files := Except.ok.inj (g.read.symm.trans hf)
  return ⟨hs,g,by rw [same]; exact loaded,new,openable,rows⟩

end LinkReference.Dynamic.Host.Indirect
