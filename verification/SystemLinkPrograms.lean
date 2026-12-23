import SystemLinkBoth
import SystemLinkOriginBoth
import SystemLinkTlsScope
import LinkReferenceDynamicRuntimeInitializerProofs
import LinkReferenceDynamicRuntimeLibraryProofs
import LinkReferenceDynamicRuntimeLibraryTlsProofs
import LinkReferenceDynamicRuntimeProperties
import LinkReferenceDynamicRuntimeRoutineProofs
import LinkReferenceDynamicRuntimeValueProofs
import LinkReferenceDynamicRuntimeVariables

/-! Two files of one command, where each is loaded with libraries of its own. Another linker may have made the
other's libraries too, so their addresses, tables and symbol numbers differ. Both programs load libraries of the
same names in the same order. Each import of the program or of a library finds the same definition, imported
variables have the same contents, and the libraries run the same functions at startup and exit. The code of the
functions is not compared here: the comparison of each library with its own plan covers it. -/
namespace SystemLink.Compare
open Relr.Dynamic
open Relr.Dynamic.Runtime (Record entries choose atIndex records Cell)
open LinkReference.Dynamic (Import)
open LinkReference.Dynamic.Copies (key)
open LinkReference.Dynamic.TlsUse.Dependencies (Program Scope Object)
open LinkReference.Dynamic.RuntimeCompare.Application (Group)
open LinkReference.Dynamic.RuntimeCompare

/-- A file with its libraries, as the loader sees them. The system's own libraries are not among these. -/
structure Loaded (x : Image) (b : ByteArray) (libs : List ByteArray) where
  program : Program
  root : Object
  scope : Scope program root
  followed : Thread.follow x b libs = .ok ⟨program,root,scope⟩
  group : Group program root
  graph : group.toGraph = scope.toGraph
  rows : List Record
  decoded : records root = .ok rows

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p what

/-- The same libraries without the program's own words. -/
private def groupOf {p : Program} {o : Object} (s : Scope p o) : Result {g : Group p o // g.toGraph = s.toGraph} := do
  match h : s.libs.mapM (LinkReference.Dynamic.TlsUse.Dependencies.batch p o s.libs) with
  | .error e => throw e
  | .ok batches =>
    let safe ← need _ "overlapping library writes"
    let reserved ← need _ "reserved library slot"
    return ⟨⟨s.toGraph,batches,h,safe.down,reserved.down⟩,rfl⟩

def load (x : Image) (b : ByteArray) (libs : List ByteArray) : Result (Loaded x b libs) := do
  match h : Thread.follow x b libs with
  | .error e => throw e
  | .ok ⟨p,o,s⟩ =>
    let g ← groupOf s
    match d : records o with
    | .error e => throw e
    | .ok rows => return ⟨p,o,s,h,g.1,g.2,rows,d⟩

/-- The definition that a search of these modules finds for a row of the program. -/
def winner (os : List Object) (o : Object) (row : Nat) : Option Runtime.Entry := do
  let s ← atIndex o row
  (choose false (entries os) s.sym).toOption.join

variable {x : Image} {one two : ByteArray} {ls rs : List ByteArray} {f : Option Folding}

def Loaded.libs {b : ByteArray} {ks : List ByteArray} (l : Loaded x b ks) : List Object := l.scope.libs

/-- The imports of the program from these libraries, with their rows. -/
def Loaded.imports {b : ByteArray} {ks : List ByteArray} (l : Loaded x b ks) : List (Nat × Import) :=
  l.program.imports.filter fun i => l.program.direct.contains i.2.provider

/-- The rows of variables that the program holds a copy of. -/
def Loaded.copies {b : ByteArray} {ks : List ByteArray} (l : Loaded x b ks) : List Record := l.rows.filter (·.kind == 5)

/-- Both rows find the definition that the plan names. A variable has the same size and contents in both. -/
def SameImport (l : Loaded x one ls) (r : Loaded x two rs) (i j : Nat × Import) : Prop :=
  i.2 = j.2 ∧ ∃ u ∈ winner (l.root::l.libs) l.root i.1, ∃ v ∈ winner (r.root::r.libs) r.root j.1,
    key u = i.2 ∧ key v = i.2 ∧ (i.2.kind = 1 → Application.Value l.libs r.libs u v)

instance (l : Loaded x one ls) (r : Loaded x two rs) (i j) : Decidable (SameImport l r i j) := by unfold SameImport; infer_instance

/-- Both programs copy the same variable. Each linker chooses one of its names, so `t` is the name that the
first one uses, in the libraries of the second. -/
def SameCopied (l : Loaded x one ls) (r : Loaded x two rs) (c d : Record) : Prop :=
  ∃ u ∈ winner l.libs l.root c.index, ∃ v ∈ winner r.libs r.root d.index, ∃ t ∈ entries r.libs,
    key t = key u ∧ t.sym.addr = v.sym.addr ∧ Application.Value l.libs r.libs u t

instance (l : Loaded x one ls) (r : Loaded x two rs) (c d) : Decidable (SameCopied l r c d) := by unfold SameCopied; infer_instance

/-- The names of thread-local variables that the program imports from these libraries. -/
def Loaded.threads {b : ByteArray} {ks : List ByteArray} (l : Loaded x b ks) : List (List Nat) :=
  (l.imports.filter (·.2.kind == 6)).map (·.2.name)

/-- The same variable, at the same offset of its module's block and with the same first bytes. -/
def SameThread (l : Loaded x one ls) (r : Loaded x two rs) (n : List Nat) : Prop :=
  ∃ k ∈ (LinkReference.Dynamic.RuntimeCompare.select l.program.modules n).toOption, k.name = n ∧ k.Won l.program.modules ∧ k.Won r.program.modules

instance (l : Loaded x one ls) (r : Loaded x two rs) (n) : Decidable (SameThread l r n) := by unfold SameThread; infer_instance

structure Programs (x : Image) (one two : ByteArray) (folding : Option Folding) (ls rs : List ByteArray) where
  first : Agreement x one none
  second : Agreement x two folding
  left : Loaded x one ls
  right : Loaded x two rs
  order : left.scope.order = right.scope.order
  edges : left.libs.map (LinkReference.Dynamic.TlsUse.Dependencies.node left.program) =
    right.libs.map (LinkReference.Dynamic.TlsUse.Dependencies.node right.program)
  asks : ∀ i ∈ left.imports, ∃ j ∈ right.imports, SameImport left right i j
  answers : ∀ j ∈ right.imports, ∃ i ∈ left.imports, SameImport left right i j
  copies : ∀ c ∈ left.copies, ∃ d ∈ right.copies, SameCopied left right c d
  others : ∀ d ∈ right.copies, ∃ c ∈ left.copies, SameCopied left right c d
  threads : ∀ n ∈ left.threads, SameThread left right n
  imports : Application.Library.Covers left.group right.group ∧ Application.Library.Covers right.group left.group
  callbacks : Application.Initializers.Same left.group right.group
  properties : LinkReference.Dynamic.Ibt.Same left.group.libs right.group.libs
  hidden : Application.PrivateTls.Same left.group.libs right.group.libs
  /-- The loader looks up nothing that no input of the command asks for. -/
  only : OnlyAsked x first.view one ∧ OnlyAsked x second.view two

def programs (x : Image) (one two : ByteArray) (freedom : Freedom) (ls rs : List ByteArray) : Result (Programs x one two freedom.folds ls rs) := do
  let first ← run x one
  let second ← run x two freedom
  let left ← load x one ls
  let right ← load x two rs
  let order ← need _ "the programs load libraries in a different order"
  let edges ← need _ "the libraries need different libraries"
  let asks ← need _ "an import of the first program finds another definition or other data in the second"
  let answers ← need _ "an import of the second program finds another definition or other data in the first"
  let copies ← need _ "the first program copies another variable"
  let others ← need _ "the second program copies another variable"
  let threads ← need _ "a thread-local import has another place or value"
  let imports ← need _ "an import of a library finds another definition"
  let callbacks ← need _ "the libraries run different imported functions at startup or exit"
  let properties ← need _ "the libraries have different GNU properties or procedure linkage tables"
  let hidden ← need _ "a library uses other thread-local variables of its own"
  let one_ ← onlyAsked x first.view one
  let two_ ← onlyAsked x second.view two
  return ⟨first,second,left,right,order.down,edges.down,asks.down,answers.down,copies.down,others.down,threads.down,
    imports.down,callbacks.down,properties.down,hidden.down,one_.down,two_.down⟩

/-- The libraries run the same functions of their own at startup and exit. Each of these needs a symbol with a size, or a
frame of its own. A comparison of each library with its plan (`SameStart`) covers the others. -/
def Programs.SameRoutines (p : Programs x one two f ls rs) : Prop := Application.Routines.Same p.left.group p.right.group

instance (p : Programs x one two f ls rs) : Decidable p.SameRoutines := by unfold Programs.SameRoutines; infer_instance

def Programs.routines (p : Programs x one two f ls rs) : Result (PLift p.SameRoutines) :=
  need _ "the libraries run different functions of their own at startup or exit"

/-! ## Results -/

theorem winner_found {os : List Object} {o : Object} {row : Nat} {w : Runtime.Entry} (h : winner os o row = some w) :
    ∃ s, atIndex o row = some s ∧ w ∈ entries os ∧ SelectedWith false ((entries os).map Runtime.Entry.sym) s.sym w.sym := by
  unfold winner at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  cases hit : choose false (entries os) s.sym with
  | error => simp [hit,Except.toOption] at h
  | ok r =>
    simp [hit,Except.toOption] at h
    subst h
    exact ⟨s,hs,(Runtime.chosen hit).1,(Runtime.chosen hit).2⟩

namespace Programs
variable (p : Programs x one two f ls rs)

/-- Both programs load libraries of the same names in the same order. -/
theorem same_order : (p.left.root::p.left.libs).map (·.dir.soname) = (p.right.root::p.right.libs).map (·.dir.soname) :=
  p.left.scope.exactOrder.trans (p.order.trans p.right.scope.exactOrder.symm)

/-- For each import from these libraries the loader finds the definition that the plan names, in both programs. -/
theorem same_import {i : Nat × Import} (mem : i ∈ p.left.imports) :
    ∃ j ∈ p.right.imports, i.2 = j.2 ∧ ∃ (s t u v : Runtime.Entry), atIndex p.left.root i.1 = some s ∧ atIndex p.right.root j.1 = some t ∧
      SelectedWith false ((entries (p.left.root::p.left.libs)).map Runtime.Entry.sym) s.sym u.sym ∧
      SelectedWith false ((entries (p.right.root::p.right.libs)).map Runtime.Entry.sym) t.sym v.sym ∧
      key u = i.2 ∧ key v = i.2 ∧ (i.2.kind = 1 → Application.Value p.left.libs p.right.libs u v) := by
  obtain ⟨j,hj,eq,u,hu,v,hv,ku,kv,data⟩ := p.asks i mem
  obtain ⟨s,hs,_,su⟩ := winner_found hu
  obtain ⟨t,ht,_,tv⟩ := winner_found hv
  exact ⟨j,hj,eq,s,t,u,v,hs,ht,su,tv,ku,kv,data⟩

/-- A variable that one program copies is also copied by the other, from its own library of the same name. -/
theorem same_copy {c : Record} (mem : c ∈ p.left.copies) :
    ∃ d ∈ p.right.copies, ∃ (s t u v w : Runtime.Entry), atIndex p.left.root c.index = some s ∧ atIndex p.right.root d.index = some t ∧
      SelectedWith false ((entries p.left.libs).map Runtime.Entry.sym) s.sym u.sym ∧
      SelectedWith false ((entries p.right.libs).map Runtime.Entry.sym) t.sym v.sym ∧
      key w = key u ∧ w.sym.addr = v.sym.addr ∧ Application.Value p.left.libs p.right.libs u w := by
  obtain ⟨d,hd,u,hu,v,hv,w,_,name,at_,data⟩ := p.copies c mem
  obtain ⟨s,hs,_,su⟩ := winner_found hu
  obtain ⟨t,ht,_,tv⟩ := winner_found hv
  exact ⟨d,hd,s,t,u,v,w,hs,ht,su,tv,name,at_,data⟩

/-- Every byte of such a variable has the same value in both, after all writes of the loader and any first calls. -/
theorem same_bytes {u v : Runtime.Entry} (value : Application.Value p.left.libs p.right.libs u v) :
    ∃ l ∈ p.left.libs, ∃ r ∈ p.right.libs, l.dir.soname = u.sym.owner ∧ r.dir.soname = v.sym.owner ∧ u.size = v.size ∧
      ∀ cs ds, Application.Placed l cs → Application.Placed r ds → ∀ before after i, i < u.size →
        Runtime.loaded (LinkReference.Dynamic.TlsCompare.initial l) cs before (u.raw.value+i) =
          Runtime.loaded (LinkReference.Dynamic.TlsCompare.initial r) ds after (v.raw.value+i) := by
  obtain ⟨size,l,hl,nl,r,hr,nr,same⟩ := value
  exact ⟨l,hl,r,hr,nl,nr,size,fun cs ds here there before after i hi => Application.sameBytes same here there before after hi⟩

/-- A thread-local import has the same place in its module's block, the same size and the same first bytes. -/
theorem same_thread {n : List Nat} (mem : n ∈ p.left.threads) :
    ∃ k : LinkReference.Dynamic.RuntimeCompare.Variable, k.name = n ∧ k.Won p.left.program.modules ∧ k.Won p.right.program.modules := by
  obtain ⟨k,_,h⟩ := p.threads n mem
  exact ⟨k,h⟩

/-- Each import of a library finds the same definition in both, and its word holds the address after startup. -/
theorem library_imports : Application.Library.Matches p.left.group p.right.group ∧ Application.Library.Matches p.right.group p.left.group :=
  ⟨Application.Library.matched _ _ p.imports.1,Application.Library.matched _ _ p.imports.2⟩

/-- The libraries run the same imported functions, in the same order. -/
theorem library_callbacks : (Application.Initializers.sites p.left.group).length = (Application.Initializers.sites p.right.group).length ∧
    ∀ (i : Nat) s, (Application.Initializers.sites p.left.group)[i]? = some s → ∃ t k, (Application.Initializers.sites p.right.group)[i]? = some t ∧
      Application.Initializers.Resolved p.left.group s k ∧ Application.Initializers.Resolved p.right.group t k :=
  Application.Initializers.paired p.callbacks

/-- A library of the first program has one of the same name in the second, with the same functions of its own to run. -/
theorem library_routines (same : p.SameRoutines) {o : Object} {i : Nat} (row : p.left.group.libs[i]? = some o) :
    ∃ t, p.right.group.libs[i]? = some t ∧ Application.Routines.Equivalent o t := Application.Routines.provided same row

/-- If the files of such a library differ, a private function at one position of an array still has its
counterpart there. Both words hold the right address, wherever each library is loaded. -/
theorem library_words (same : p.SameRoutines) {o t : Object} {i : Nat} (left : p.left.group.libs[i]? = some o) (right : p.right.group.libs[i]? = some t)
    (changed : o.src.bytes ≠ t.src.bytes) {rows : List Record} (read : records o = .ok rows) {init : Bool} {j : Nat} {c : Record}
    (row : (Application.Routines.slots ⟨o,rows⟩ init)[j]? = some c) (kind : c.kind = 8) :
    ∃ ts d, records t = .ok ts ∧ (Application.Routines.slots ⟨t,ts⟩ init)[j]? = some d ∧
      Application.Routines.Corresponds ⟨o,rows⟩ ⟨t,ts⟩ c.addend d.addend ∧
      Application.Routines.WordAt p.left.group.batches.flatten o c ∧ Application.Routines.WordAt p.right.group.batches.flatten t d :=
  Application.Routines.loaded same left right changed read row kind

/-- The libraries advertise the same GNU properties. -/
theorem library_properties {o : Object} {i : Nat} (row : p.left.group.libs[i]? = some o) :
    ∃ t rows, p.right.group.libs[i]? = some t ∧ o.dir.soname = t.dir.soname ∧ Application.Published o rows ∧ Application.Published t rows :=
  Application.properties p.properties row

/-- A library's relocations for its own thread-local variables have the same offset and value in both. -/
theorem library_threads : Application.PrivateTls.Preserved p.left.group.libs p.right.group.libs ∧
    Application.PrivateTls.Preserved p.right.group.libs p.left.group.libs :=
  ⟨Application.PrivateTls.preserved p.hidden.1,Application.PrivateTls.preserved p.hidden.2⟩

/-- For each name that the loader looks up in either file there is a relocation of an input that asks for it. -/
theorem asked (t : x.plan.Traced x.plan) :
    (∀ e ∈ p.first.view.entries, e.row ≠ 0 → ∃ a, x.plan.Cause a ∧ Requests x p.first.view one e.row a) ∧
      ∀ e ∈ p.second.view.entries, e.row ≠ 0 → ∃ a, x.plan.Cause a ∧ Requests x p.second.view two e.row a :=
  ⟨fun _ h no => p.only.1.cause t h no,fun _ h no => p.only.2.cause t h no⟩

end Programs
end SystemLink.Compare
