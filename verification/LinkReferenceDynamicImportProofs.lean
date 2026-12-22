import LinkReferenceDynamicTlsLanguageProofs
import LinkReferenceDynamicRustStdProofs
import LinkReferenceDynamicLea

/-! What a startup image or language library asks the system for, and
how its code reaches the answer. The loader supplies the addresses. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Dynamic (Version)
open Relr.Dynamic.Runtime (Record Call Config word)
open TlsUse (requests)
open TlsUse.Runtime (Trace)

variable {x : Image} {b : ByteArray} {shared : Bool} {c : Certificate x b shared} {cfg : Config}
  {i : Nat} {imp : Import}

/-- An import that no application library defines is one of the listed
ABI services, or it is optional. The file requests its exact version. -/
theorem service (c : Certificate x b shared) (row : x.consumer.job.imports[i]? = some imp)
    (ordinary : imp.kind ≠ 6) (system : imp.provider ∉ x.consumer.direct)
    (strong : x.consumer.job.weakImports.contains imp = false) :
    imp ∈ x.consumer.abi ∧ c.tls.obj.raw[i+1]? = some ⟨imp.name,16+imp.kind,0,0,0⟩ ∧
    c.tls.obj.ver.entries[i+1]? =
      some (imp.version.map fun v => Version.mk v false (some imp.provider)) := by
  obtain ⟨_,_,raw,ver,_⟩ := c.tls.published
  have symbol := expectedImport (m := x.consumer.layout.spots) row
  rw [strong] at symbol
  refine ⟨?_,raw ▸ symbol,ver ▸ expectedVersion row⟩
  rcases c.services imp (List.mem_of_getElem? row) with h | h | h | ⟨_,_,h⟩
  · exact absurd h ordinary
  · exact absurd h system
  · exact h
  · rw [strong] at h
    contradiction

/-- The operand of an indirect call or load reaches the slot whose
relocation names the import, after any history of lazy calls. -/
theorem pointer (t : Trace c.tls cfg) (h : List Call) {a : Access}
    (use : a ∈ x.consumer.job.fixups.indirect) (bias : Nat) :
    let m := x.consumer.layout.spots
    let p := addr m ".text"+a.offset
    let site := x.consumer.job.fixups.target m a
    a.operand.Intact b p ∧ rip (bias+(p+a.operand.width)) (number b p 4) = bias+site ∧
    Record.mk site 6 a.sym 0 false ∈ requests x.consumer ∧
    ∀ v, t.other ⟨site,6,a.sym,0,false⟩ = .data (word v) → peek 8 (t.mem h) site = v % 2^64 := by
  obtain ⟨code,reach,_,row⟩ := TlsUse.gotTarget c.tls use bias
  exact ⟨code,reach,row,fun _ action => ordinaryWord t h row rfl action⟩

/-- For every converted LEA, read the resulting MOV instruction from
the file and follow the load to a resolved pointer. -/
theorem importedAddress (t : Trace c.tls cfg) (h : List Call) {src : ByteArray}
    {s : Objects.Section} {row base sym : Nat} {a : Access}
    (input : Lea.read src s row base sym = .ok a)
    (use : a ∈ x.consumer.job.fixups.indirect) (bias : Nat) :
    let off := number src row 8
    let q := s.start+off
    let p := addr x.consumer.layout.spots ".text"+base+off
    let slot := x.consumer.job.fixups.target x.consumer.layout.spots a
    bytes src (q-2) = 0x8d ∧
    Relr.Store.read (bytes b) (p-3) 3 = [bytes src (q-3),0x8b,bytes src (q-1)] ∧
    rip (bias+(p+4)) (number b p 4) = bias+slot ∧
    Record.mk slot 6 sym 0 false ∈ requests x.consumer ∧
    ∀ v, t.other ⟨slot,6,sym,0,false⟩ = .data (word v) → peek 8 (t.mem h) slot = v % 2^64 := by
  unfold Lea.read at input
  dsimp only at input
  split at input
  · rename_i check
    have eq := Except.ok.inj input
    subst a
    obtain ⟨code,reach,named,value⟩ := pointer t h use bias
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    dsimp only
    rw [Nat.add_assoc _ base _]
    exact ⟨check.1.2,code.1,reach,named,value⟩
  · contradiction

/-- If the thrower's indirect operand names the type selected by a
handler, both indirections receive the very same RTTI pointer. -/
theorem typeAgreement {c : Certificate x b} (t : Trace c.tls cfg) (h : List Call)
    {e : Exceptions.Expected} (has : e ∈ x.exceptions) {r : Exceptions.Placed}
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types)
    (ext : Cxx.imported a.name) {g : Access} (use : g ∈ x.consumer.job.fixups.indirect)
    (same : ∀ i, Record.mk a.slot 1 i 0 false ∈ requests x.consumer → g.sym = i)
    {v : Nat} (resolved : ∀ p, t.other ⟨p,1,g.sym,0,false⟩ = .data (word v) ∧
      t.other ⟨p,6,g.sym,0,false⟩ = .data (word v)) :
    peek 8 (t.mem h) (x.consumer.job.fixups.target x.consumer.layout.spots g) =
      peek 8 (t.mem h) a.slot := by
  obtain ⟨_,target⟩ := handler t h has member typed 0
  simp only [ext,↓reduceIte] at target
  obtain ⟨_,i,_,_,row,slot⟩ := target
  have eq := same i row
  subst i
  obtain ⟨_,_,_,got⟩ := pointer t h use 0
  exact (got v (resolved _).2).trans (slot v (resolved _).1).symm

/-- A strong data import of generated Rust code selects a spelled,
unversioned object that the supplied libstd really exports. -/
theorem rustData (c : Certificate x b) {src : ByteArray} {lib : RustStd.Library}
    (std : RustStd.read src = .ok lib) (listed : x.consumer.abi = abi (some lib))
    (row : x.consumer.job.imports[i]? = some imp) (provider : imp.provider = lib.soname)
    (separate : ∀ a ∈ abi none, a.provider ≠ lib.soname)
    (system : imp.provider ∉ x.consumer.direct) (kind : imp.kind = 1)
    (strong : x.consumer.job.weakImports.contains imp = false) :
    RustStd.ObjectRow src imp ∧ c.tls.obj.raw[i+1]? = some ⟨imp.name,0x11,0,0,0⟩ ∧
      c.tls.obj.ver.entries[i+1]? = some none := by
  obtain ⟨offered,raw,ver⟩ := service c row (by omega) system strong
  have exported : imp ∈ lib.exports := by
    rw [listed] at offered
    simp only [abi,runtimeImports,Option.toList_some,Option.toList_none,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.mem_cons,List.mem_append] at offered separate
    have no := fun h => separate imp h provider
    grind
  have obj := RustStd.object std exported kind
  have unversioned : imp.version = none := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := obj
    exact v
  rw [kind] at raw
  rw [unversioned] at ver
  exact ⟨obj,raw,ver⟩

end LinkReference.Dynamic.TlsStartup
