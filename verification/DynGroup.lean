import DynObject

/-!
File order is deliberately independent of search order. Dynamic version
requirements constrain the named provider even when an earlier object
satisfies a relocation. Optional needs still identify a dependency.
-/
namespace Relr.Dynamic

open Elf

def orderedObjects (files : List Dso) (order : List NameBytes) : List Dso :=
  order.flatMap fun name => files.filter fun o => o.node.soname == name

/-- Hash chains determine the visit order within a library. -/
def Dso.search (o : Dso) : List Symbol :=
  (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filterMap fun i => o.symbols[i]?

def scopeOf (objs : List Dso) : List Symbol := objs.flatMap Dso.search

abbrev Rewrites := List (NameBytes × List NameBytes)

def canonical (rewrites : Rewrites) (o : Dso) (name : NameBytes) : NameBytes :=
  match rewrites.lookup o.node.soname with
  | none => name
  | some names => ((o.node.needed.zip names).lookup name).getD name

@[simp] theorem canonical_nil (o : Dso) (n : NameBytes) : canonical [] o n = n := rfl

def selectedNode (rewrites : Rewrites) (o : Dso) : Node :=
  ⟨o.node.soname, o.node.needed.map (canonical rewrites o)⟩

def namesAgree (rw : Rewrites) (o : Dso) : Bool :=
  (rw.lookup o.node.soname).all (fun ns => ns == (selectedNode rw o).needed)

def needsMet (strict : Bool) (rw : Rewrites) (objs : List Dso) (o : Dso) : Bool :=
  o.vers.requirements.all (fun (p,v) => o.node.needed.contains p &&
    objs.any (fun x => x.node.soname == canonical rw o p &&
      (x.vers.definitions.contains v || (!strict && (x.dir.ts.lookup 0x6ffffffc).isNone)))) &&
  o.vers.weakRequirements.all (fun (p,_) => o.node.needed.contains p)

theorem needs_exact (strict : Bool) (rw : Rewrites) (objs : List Dso) (o : Dso) :
    needsMet strict rw objs o ↔
    (∀ p v, (p,v) ∈ o.vers.requirements → p ∈ o.node.needed ∧
      ∃ x ∈ objs, x.node.soname = canonical rw o p ∧
        (v ∈ x.vers.definitions ∨ (strict = false ∧ x.dir.ts.lookup 0x6ffffffc = none))) ∧
    (∀ p v, (p,v) ∈ o.vers.weakRequirements → p ∈ o.node.needed) := by
  simp [needsMet, List.all_eq_true, List.any_eq_true]

def readyObject (strict : Bool) (rw : Rewrites) (objs : List Dso) (o : Dso)
    (dw : Bool := false) : Bool :=
  needsMet strict rw objs o &&
  applies (scopeOf objs) o.mem o.rs dw

/-- Index the certificate by the weak lookup mode, so proofs for one
search order cannot be reused as evidence for the other. -/
structure Program (root : Source) (libs : List Source) (dw : Bool := false) where
  main : Dso
  files : List Dso
  rootRead : main.src = root
  filesRead : files.map Dso.src = libs
  strict : Bool
  rewrites : Rewrites
  compatible : files.all (fun f => f.src.machine == main.src.machine && f.src.library f.dir)
  consistent : (main::files).all (namesAgree rewrites)
  order : List NameBytes
  discovery : discover (selectedNode rewrites main) (files.map (selectedNode rewrites)) = .ok order
  exactOrder : (orderedObjects (main::files) order).map (fun o => o.node.soname) = order
  valid : (orderedObjects (main::files) order).all
    (fun o => readyObject strict rewrites (orderedObjects (main::files) order) o dw)

def readAllWith (reader : (src : Source) → Except String {o : Dso // o.src = src}) : (xs : List Source) → Except String {os : List Dso // os.map Dso.src = xs}
  | [] => return ⟨[], rfl⟩
  | b::bs => do
    let ⟨o,h⟩ ← reader b
    let ⟨os,hs⟩ ← readAllWith reader bs
    return ⟨o::os, by simp [h,hs]⟩

private def readAll := readAllWith readObject

def checkProgram (root : Source) (libs : List Source) (rw : Rewrites) (strict : Bool)
    (dw : Bool := false) : Except String (Program root libs dw) := do
  let ⟨main,hm⟩ ← readObject root
  let ⟨files,hf⟩ ← readAll libs
  if compatible : files.all (fun f => f.src.machine == main.src.machine && f.src.library f.dir) then
    if consistent : (main::files).all (namesAgree rw) then
      match h : discover (selectedNode rw main) (files.map (selectedNode rw)) with
      | .error e => throw e
      | .ok ord =>
        let os := orderedObjects (main::files) ord
        if exactOrder : os.map (fun o => o.node.soname) = ord then
          if valid : os.all (fun o => readyObject strict rw os o dw) then
            return ⟨main,files,hm,hf,strict,rw,compatible,consistent,ord,h,exactOrder,valid⟩
          else if !(os.all (needsMet strict rw os)) then throw "missing provider version"
          else if os.any (fun o => o.rs.any fun r =>
            r.expr.ref.any fun s => (resolveWith dw (scopeOf os) s).isNone) then
            throw "unresolved symbol"
          else throw "ambiguous binding or invalid relocation"
        else throw "inconsistent object ordering"
    else throw "inconsistent dependency aliases"
  else throw "incompatible library architecture or type"

def verifySelected (root : Source) (libs : List Source) (rw : Rewrites) (dw : Bool := false) :=
  checkProgram root libs rw true dw

def verify (root : Source) (libs : List Source) (dw : Bool := false) := verifySelected root libs [] dw

def verifyGlibc (root : Source) (libs : List Source) (dw : Bool := false) :=
  checkProgram root libs [] false dw

variable {root : Source} {libs : List Source} {dw : Bool}

theorem checked_policy {rw : Rewrites} {strict : Bool} {p : Program root libs dw}
    (h : checkProgram root libs rw strict dw = .ok p) :
    p.strict = strict ∧ p.rewrites = rw := by
  unfold checkProgram at h
  cases m : readObject root <;> simp [m,bind,Except.bind] at h
  cases f : readAll libs <;> simp [f] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · cases h
    exact ⟨rfl,rfl⟩
  · split at h <;> try contradiction
    split at h <;> contradiction

def Program.objects (p : Program root libs dw) := orderedObjects (p.main::p.files) p.order

theorem same_machine (p : Program root libs dw) {o : Dso} (ho : o ∈ p.objects) :
    o.src.machine = root.machine ∧ (o = p.main ∨ o.src.elfType = 3) := by
  obtain ⟨_,_,inside⟩ := List.mem_flatMap.mp ho
  rw [← congrArg Source.machine p.rootRead]
  rcases List.mem_cons.mp (List.mem_filter.mp inside).1 with eq | mem
  · exact ⟨by rw [eq],.inl eq⟩
  · have valid := List.all_eq_true.mp p.compatible o mem
    simp [Source.library] at valid
    exact ⟨valid.1,.inr valid.2.1⟩

theorem Program.shared (p : Program root libs dw) {o : Dso} (ho : o ∈ p.files) :
    o.src.elfType = 3 ∧ o.dir.pie = false := by
  have valid := List.all_eq_true.mp p.compatible o ho
  simp [Source.library] at valid
  exact valid.2

/-- The decoded input and every emitted hash table describe the same
searchable slots. This includes distinct aliases of a single name. -/
structure Indexed (o : Dso) : Prop where
  directory : HeaderSound o.src o.src.pathName o.dir
  symbols : SymbolsSound o.src.bytes o.dir o.raw.length o.raw
  version : VersionTable.Physical o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length o.vers
  extent : HashIndex.Extent o.src.bytes o.dir.ss o.dir.ts o.raw.length
  active : ∃ tables t, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,tables) ∧
    tables.getLast? = some t ∧ ∀ n,
      (HashIndex.order o.src.bytes o.dir.ss o.dir.ts).filter
        (fun i => decide ((o.raw.map DynSym.name)[i]? = some n) && decide (i ∈ publicIndices o.symbols)) =
      t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n
  lookup : ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
    ts ≠ [] ∧ ∀ t ∈ ts, ∀ n i,
      i ∈ t.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n ↔
        i ∈ publicIndices o.symbols ∧ (o.raw.map DynSym.name)[i]? = some n

theorem indexed (o : Dso) : Indexed o := by
  have hv := versions_physical (header_sound o.directoryRead).loads o.versionsRead
  have h := (hashes_exact o.hashes).2
  rw [List.length_map] at h
  have order := order_exact o.hashes
  rw [List.length_map] at order
  obtain ⟨ts,decoded,cert⟩ := h
  exact ⟨header_sound o.directoryRead,readSymbols_sound o.symbolsRead,hv,
    HashIndex.count_exact decoded,order,ts,decoded,cert⟩

/-- A requirement concerns a version *provided by a particular file*.
Lookup uses the full breadth-first scope and can select another file. -/
structure Linked (strict : Bool) (rw : Rewrites) (os : List Dso) (o : Dso)
    (dw : Bool := false) : Prop where
  input : Indexed o
  mandatory : ∀ p v, (p,v) ∈ o.vers.requirements → p ∈ o.node.needed ∧
    ∃ x ∈ os, x.node.soname = canonical rw o p ∧
        (v ∈ x.vers.definitions ∨ (strict = false ∧ x.dir.ts.lookup 0x6ffffffc = none))
  optional : ∀ p v, (p,v) ∈ o.vers.weakRequirements → p ∈ o.node.needed
  result : ∀ schedule : List Op, schedule.Perm (o.rs.map Request.lower) →
    (∀ r ∈ o.rs, (schedule.map Op.site).count r.site = 1 ∧
      Value (scopeOf os) o.src.bias r.expr
        (peek 8 (relocate (scopeOf os) o.mem o.rs o.src.bias schedule dw) r.site) dw) ∧
    (∀ p, (∀ r ∈ o.rs, p < r.site ∨ r.site + 8 ≤ p) →
      relocate (scopeOf os) o.mem o.rs o.src.bias schedule dw p = o.mem p)

theorem program_sound (p : Program root libs dw) :
    Discovery (selectedNode p.rewrites p.main) (p.files.map (selectedNode p.rewrites)) p.order ∧
    p.objects.map (fun o => o.node.soname) = p.order ∧
    ∀ o ∈ p.objects, Linked p.strict p.rewrites p.objects o dw := by
  refine ⟨discover_sound p.discovery,p.exactOrder,?_⟩
  intro o ho
  have valid : readyObject p.strict p.rewrites p.objects o dw := List.all_eq_true.mp p.valid o ho
  simp only [readyObject, Bool.and_eq_true, needs_exact] at valid
  exact ⟨indexed o,valid.1.1,valid.1.2,fun _ pm => apply_sound valid.2 _ pm⟩

/-- Replay uses the mode of the certificate, including on dependency
objects. There is no second policy argument at the point of use. -/
def Program.loaded (p : Program root libs dw) (o : Dso) : Store.File :=
  relocate (scopeOf p.objects) o.mem o.rs o.src.bias (o.rs.map Request.lower) dw

theorem Program.loaded_sound (p : Program root libs dw) {o : Dso} (ho : o ∈ p.objects) :
    (∀ r ∈ o.rs, Value (scopeOf p.objects) o.src.bias r.expr (peek 8 (p.loaded o) r.site) dw) ∧
    (∀ q, (∀ r ∈ o.rs, q < r.site ∨ r.site + 8 ≤ q) → p.loaded o q = o.mem q) := by
  have result := ((program_sound p).2.2 o ho).result _ (List.Perm.refl _)
  exact ⟨fun r hr => (result.1 r hr).2, result.2⟩

end Relr.Dynamic
