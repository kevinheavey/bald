import SystemLinkAudit
import LinkReferenceDynamicSymbolicProofs

/-! The names and versions that a planned file asks for and offers, as a loader reads them,
and which of its own definitions another module can replace. `Facts` says this about every
link in terms of our reader. `Names` says it in terms of the reader that the search theorems use. -/
namespace SystemLink
open Std
open LinkReference.Dynamic (LocalBinding)

variable {x : Image} {b : ByteArray} {v : View} {k : Key} {row l i : Nat}

/-! ## Every link -/

theorem Facts.symbol (h : Facts x b v) (at_ : x.tables.rowOf[k]? = some row) :
    v.symbol b row = some (x.wantedSymbol k) :=
  h.symbols (k,row) (by simpa using at_)

/-- A name from a library asks for that library's own version of it, and the file needs the library. -/
theorem Facts.import_version (h : Facts x b v) (at_ : x.tables.rowOf[k]? = some row)
    (from_ : x.plan.place k = .shared l i) (inside : l < x.plan.link.source.libraries.size) :
    let lib := x.plan.link.source.libraries[l]!
    (∃ s, v.symbol b row = some s ∧ s.name = letters (splitVersion (x.plan.label k)).1 ∧
      s.version = lib.symbols[i]!.version.map fun n => (letters lib.soname,letters n)) ∧
    ∃ t ∈ v.tags, t.1 = 1 ∧ v.string b t.2 = some (letters lib.soname) := by
  refine ⟨⟨_,h.symbol at_,rfl,by simp [Image.wantedSymbol,Image.wantedVersion,from_]⟩,?_⟩
  have mem : some (letters x.plan.link.source.libraries[l]!.soname) ∈
      x.plan.link.source.libraries.toList.map fun l => some (letters l.soname) :=
    List.mem_map.mpr ⟨_,by simp [getElem!_pos,inside],rfl⟩
  rw [← h.needed] at mem
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
  obtain ⟨ht,tag⟩ := List.mem_filter.mp ht
  exact ⟨t,ht,by simpa using tag,eq⟩

/-- What the file defines. -/
def Image.owns (x : Image) (k : Key) : Bool := x.plan.place k matches .inside .. | .absolute _ | .layout _

/-- The version of a definition is the one in the symbol's own name, or else the choice of the
version script. It says whether a reference has to name the version. -/
theorem Facts.export_version (h : Facts x b v) (at_ : x.tables.rowOf[k]? = some row) (own : x.owns k = true) :
    ∃ s, v.symbol b row = some s ∧ s.name = letters (splitVersion (x.plan.label k)).1 ∧ s.defined = true ∧
      s.tag = (ownVersion x.plan k).bind fun (n,hidden) =>
        if n.isEmpty && x.tables.versions.isEmpty then none else some (letters n,hidden) := by
  refine ⟨_,h.symbol at_,rfl,?_⟩
  unfold Image.owns at own
  unfold Image.wantedSymbol
  split at own <;> simp_all

/-- The binding, type, visibility and size of the row in the file. -/
theorem Facts.export_binding (h : Facts x b v) (at_ : x.tables.rowOf[k]? = some row) :
    let r := x.tables.rows[row]!
    v.attributes b row = some (16*r.binding+r.kind,r.visibility,r.size) :=
  h.attributes (k,row) (by simpa using at_)

theorem Image.asked_iff (x : Image) (row : Nat) :
    x.asked.contains row = true ↔ ∃ k, x.tables.rowOf[k]? = some row ∧ x.plan.dynamic k = true := by
  have fold : ∀ (rs : List (Key × Nat)) (s : HashSet Nat),
      (rs.foldl (fun s (k,row) => if x.plan.dynamic k then s.insert row else s) s).contains row = true ↔
        s.contains row = true ∨ ∃ r ∈ rs, r.2 = row ∧ x.plan.dynamic r.1 = true := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro s
      rw [List.foldl_cons,ih]
      by_cases d : x.plan.dynamic r.1 = true
      · simp only [d,ite_true,HashSet.contains_insert]
        grind
      · simp only [d]
        grind
  unfold asked
  rw [fold]
  constructor
  · rintro (h | ⟨⟨k,r⟩,mem,rfl,d⟩)
    · simp at h
    · exact ⟨k,by simpa using mem,d⟩
  · rintro ⟨k,at_,d⟩
    exact .inr ⟨(k,row),by simpa using at_,rfl,d⟩

/-- The loader never looks up a definition that the file keeps to itself, such as one with
protected visibility or under `-Bsymbolic`. Other modules can still find it. -/
theorem Facts.public_local (h : Facts x b v) (private_ : ∀ k, x.tables.rowOf[k]? = some row → x.plan.dynamic k = false) :
    ∀ e ∈ v.entries, e.row = row → row = 0 ∨ v.machine.request e.code = some .copy := by
  intro e he eq
  rcases h.lookups e he with z | c | a
  · exact .inl (eq ▸ z)
  · exact .inr c
  · obtain ⟨k,at_,d⟩ := (x.asked_iff _).mp a
    rw [private_ k (eq ▸ at_)] at d
    contradiction

/-! ## The reader of the search theorems -/

/-- The version records and version numbers that the file should have. The symbol with the name of a version is no use of it: the version
stays weak without another one. -/
def Image.versions (x : Image) : LinkReference.Dynamic.Versions where
  imports := []
  exports := x.tables.rows.toList.map fun r => match r.version,r.tag with
    | some (l,n),_ => some ⟨letters n,false,some (letters x.plan.link.source.libraries[l]!.soname)⟩
    | none,some (n,hidden) => if n.isEmpty || r.source == .version then none else some ⟨letters n,hidden,none⟩
    | none,none => none
  nodes := x.plan.options.versions.nodes
  globals := if x.tables.versions.isEmpty then [] else
    (List.range x.tables.rows.size).filter fun i => x.tables.rows[i]!.tag == some ("",true)
  bare := x.plan.link.source.libraries.toList.flatMap fun l =>
    let relr := "GLIBC_ABI_DT_RELR"
    let extra := if packs x.plan && l.versions.contains relr then [relr] else []
    (extra ++ x.tables.rows.toList.filterMap fun r => r.version.bind fun (m,n) =>
      if x.plan.link.source.libraries[m]!.soname == l.soname then some n else none).map fun n => (letters l.soname,letters n)

/-- What a loader's reading of the file says about each planned name. -/
structure Names (x : Image) (o : Relr.Dynamic.Dso) : Prop where
  imports : ∀ r ∈ x.tables.rowOf.toList, (x.wantedSymbol r.1).defined = false →
    ∃ s ∈ o.symbols[r.2]?, s.defined = false ∧ s.name = (x.wantedSymbol r.1).name ∧
      s.versionName = (x.wantedVersion r.1).map (·.2) ∧ s.weak = (x.tables.rows[r.2]!.binding == 2) ∧
      s.visibility = 0 ∧ s.bindLocal = false ∧
      o.vers.entries[r.2]? = some ((x.wantedVersion r.1).map fun (lib,n) => ⟨n,false,some lib⟩)
  exports : ∀ r ∈ x.tables.rowOf.toList, x.owns r.1 = true →
    ∃ s ∈ o.symbols[r.2]?, Relr.Dynamic.publicRow s = true ∧ s.name = (x.wantedSymbol r.1).name ∧
      s.visibility = x.tables.rows[r.2]!.visibility ∧ s.weak = (x.tables.rows[r.2]!.binding == 2) ∧
      o.vers.entries[r.2]? = some (((x.wantedSymbol r.1).tag.filter (!·.1.isEmpty)).map fun (n,hidden) => ⟨n,hidden,none⟩) ∧
      ((x.wantedSymbol r.1).tag.toList.all fun t => t.1.isEmpty || o.vers.definitions.contains t.1) = true
  /-- The loader never looks up a definition that the file keeps to itself. -/
  lookups : ∀ r ∈ x.tables.rowOf.toList, x.owns r.1 = true → x.asked.contains r.2 = false →
    ∀ s ∈ o.symbols[r.2]?, ∀ q ∈ o.rs, q.expr.ref ≠ some s
  versions : x.versions.Agrees o
  symbolic : o.dir.symbolic = (((x.dynamic.lookup 16).isSome) || ((x.dynamic.lookup 30).getD 0).testBit 1)

namespace Names
variable {o : Relr.Dynamic.Dso} (n : Names x o)
include n

/-- A name from a library asks for its version there and names the library that has it. -/
theorem import_version (at_ : x.tables.rowOf[k]? = some row) (out : (x.wantedSymbol k).defined = false) :
    o.vers.entries[row]? = some ((x.wantedVersion k).map fun (lib,n) => ⟨n,false,some lib⟩) ∧
    ∃ s, o.symbols[row]? = some s ∧ s.defined = false ∧ s.name = (x.wantedSymbol k).name ∧
      s.versionName = (x.wantedVersion k).map (·.2) := by
  obtain ⟨s,hs,d,name,ver,_,_,_,entry⟩ := n.imports (k,row) (by simpa using at_) out
  exact ⟨entry,s,hs,d,name,ver⟩

/-- Only a weak reference can stay without a definition. -/
theorem import_binding (at_ : x.tables.rowOf[k]? = some row) (out : (x.wantedSymbol k).defined = false) :
    ∃ s, o.symbols[row]? = some s ∧ s.defined = false ∧ s.visibility = 0 ∧ s.bindLocal = false ∧
      s.weak = (x.tables.rows[row]!.binding == 2) := by
  obtain ⟨s,hs,d,_,_,weak,vis,global,_⟩ := n.imports (k,row) (by simpa using at_) out
  exact ⟨s,hs,d,vis,global,weak⟩

/-- The version of a definition, whether a reference has to name it, and its record. -/
theorem export_version (at_ : x.tables.rowOf[k]? = some row) (own : x.owns k = true) :
    o.vers.entries[row]? = some (((x.wantedSymbol k).tag.filter (!·.1.isEmpty)).map fun (n,hidden) => ⟨n,hidden,none⟩) ∧
    ∀ t, (x.wantedSymbol k).tag = some t → t.1 ≠ [] → t.1 ∈ o.vers.definitions := by
  obtain ⟨s,hs,_,_,_,_,entry,defs⟩ := n.exports (k,row) (by simpa using at_) own
  exact ⟨entry,fun t ht some_ => by simpa [ht,some_] using defs⟩

/-- Other modules can find each definition that the file publishes, with this visibility. -/
theorem export_binding (at_ : x.tables.rowOf[k]? = some row) (own : x.owns k = true) :
    ∃ s, o.symbols[row]? = some s ∧ Relr.Dynamic.publicRow s = true ∧
      s.visibility = x.tables.rows[row]!.visibility ∧ s.weak = (x.tables.rows[row]!.binding == 2) := by
  obtain ⟨s,hs,pub,_,vis,weak,_⟩ := n.exports (k,row) (by simpa using at_) own
  exact ⟨s,hs,pub,vis,weak⟩

/-- A protected definition is found, but the file's own references to it stay inside,
whatever other modules define. -/
theorem protected_binding (at_ : x.tables.rowOf[k]? = some row) (own : x.owns k = true)
    (visibility : x.tables.rows[row]!.visibility = 3) :
    ∃ s, o.symbols[row]? = some s ∧ Relr.Dynamic.publicRow s = true ∧
      ∀ scope, Relr.Dynamic.resolve scope s = some s.addr := by
  obtain ⟨s,hs,pub,vis,_⟩ := n.export_binding at_ own
  rw [visibility] at vis
  have defined := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pub).1).1
  exact ⟨s,hs,pub,fun scope => Relr.Dynamic.binds_locally scope defined (.inr (by omega)) (by omega)⟩

/-- The same for a definition that the link itself bound, for example under `-Bsymbolic`:
other modules find it, and no relocation of this file looks it up. -/
theorem public_local (at_ : x.tables.rowOf[k]? = some row) (own : x.owns k = true)
    (private_ : ∀ k, x.tables.rowOf[k]? = some row → x.plan.dynamic k = false) :
    ∃ s, o.symbols[row]? = some s ∧ Relr.Dynamic.publicRow s = true ∧
      s.visibility = x.tables.rows[row]!.visibility ∧ ∀ q ∈ o.rs, q.expr.ref ≠ some s := by
  obtain ⟨s,hs,pub,vis,_⟩ := n.export_binding at_ own
  have quiet : x.asked.contains row = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨k,at_,d⟩ := (x.asked_iff _).mp h
    rw [private_ k at_] at d
    contradiction
  exact ⟨s,hs,pub,vis,n.lookups (k,row) (by simpa using at_) own quiet s hs⟩

/-- A definition `name@` is hidden from references that name a version, without having one. -/
theorem hidden_global {i : Nat} (inside : i < x.tables.rows.size) (marked : x.tables.rows[i]!.tag = some ("",true))
    (table : x.tables.versions.isEmpty = false) (names : x.versions.names.isEmpty = false) :
    i ∈ o.vers.hiddenGlobals ∧
    ∃ t, Relr.Dynamic.VersionTable.pool o.src.bytes o.dir.ss o.dir.ts o.dir.strs o.raw.length = .ok t ∧
      Relr.Dynamic.VersionTable.raw o.src.bytes t i = 0x8001 := by
  have mem : i ∈ o.vers.hiddenGlobals := by
    rw [n.versions.2,LinkReference.Dynamic.Versions.hiddenGlobals,ite_eq_right (by simp [names])]
    simpa [Image.versions,table,inside] using marked
  obtain ⟨t,read,sound,_⟩ := Relr.Dynamic.versions_origin o.versionsRead
  exact ⟨mem,t,read,((sound.hiddenGlobal i).mp mem).2⟩

end Names

/-- A planned file, and what a loader reads from it. -/
structure Named (x : Image) (b : ByteArray) where
  sound : Sound x b
  obj : Relr.Dynamic.Dso
  source : obj.src.bytes = b
  names : Names x obj

/-- Check what the reader found in the file. -/
def names (x : Image) (o : Relr.Dynamic.Dso) : Result (PLift (Names x o)) := do
  let asked := x.asked
  let imports ← need _ "imported names"
  let exports ← need _ "exported names"
  let lookups ← need (∀ r ∈ x.tables.rowOf.toList, x.owns r.1 = true → asked.contains r.2 = false →
    ∀ s ∈ o.symbols[r.2]?.toList, ∀ q ∈ o.rs, q.expr.ref ≠ some s) "local names"
  let versions ← need _ "version records"
  let symbolic ← need _ "symbolic binding"
  return ⟨⟨imports.down,exports.down,
    fun r hr own no s hs => lookups.down r hr own no s (by simpa using hs),versions.down,symbolic.down⟩⟩
where
  need (p : Prop) [Decidable p] (what : String) : Result (PLift p) := CoreLink.need p s!"unexpected {what}"

/-- Read the file again and check its names. The reader accepts only x86-64. -/
def named (x : Image) (b : ByteArray) : Result (Named x b) := do
  let sound ← x.audit b
  let ⟨o,src⟩ ← Relr.Dynamic.readLazyObject ⟨b,0,some (LinkReference.Dynamic.ascii "<file>")⟩
  return ⟨sound.down,o,by rw [src],(← names x o).down⟩

end SystemLink
