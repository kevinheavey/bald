import LinkReferenceDynamicSearchProofs
import LinkReferenceDynamicRustPersonalityProofs
import LinkReferenceDynamicTlsLanguageProofs

/-! Read the LSDA through the actual loaded FDE in the same
memory used by an executable's dynamic TLS lookups. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf (peek)
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Runtime (Call Config Record word)
open TlsUse.Runtime (Trace)
open RuntimeCompare.Unwind (Source)
open RuntimeCompare.Unwind.Search (matchesType)
open RuntimeCompare.Unwind.RustPersonality (Phase)

variable {x : Image} {b : ByteArray} {c : Certificate x b} {cfg : Config}
  {e : Exceptions.Expected} {r : Exceptions.Placed}
  {table : Exceptions.Table} {off pad k : Nat} {src name : Name}

def actionSource (e : Exceptions.Expected) (r : Exceptions.Placed) : Source :=
  ⟨e.language,e.cie,e.slot,r⟩

def controlBytes (a : Source) (m : Relr.Store.File) (bias : Nat) :=
  let field := a.body.row.fde+17
  let addr := rip (bias+field) (peek 4 m field)
  a.loaded (addr-bias) m

theorem controls (t : Trace c.tls cfg) (h : List Call) (bias : Nat)
    (has : e ∈ x.exceptions) (member : r ∈ e.records) :
    controlBytes (actionSource e r) (t.mem h) bias = (actionSource e r).data := by
  obtain ⟨addr,table,_⟩ := exceptionTable t h has member bias
  dsimp only [controlBytes,actionSource,Source.loaded,Source.data]
  rw [addr,Nat.add_sub_cancel_left,table]

/-- Recover the entry of the selected filter. It must be the
first matching typed handler on this PC's action chain. -/
theorem picked (t : Trace c.tls cfg) (h : List Call) (bias : Nat)
    (has : e ∈ x.exceptions) (member : r ∈ e.records)
    (valid : (actionSource e r).Valid table)
    (pick : RuntimeCompare.Unwind.Search.dispatch (actionSource e r) (controlBytes (actionSource e r) (t.mem h) bias)
      x.classes src off = some (.handler pad k (some name))) :
    0 < pad ∧ pad < r.row.span.size ∧ matchesType x.classes src name = some true ∧
      ∃ a ∈ r.types, a.index = k ∧ a.name = name := by
  rw [controls t h bias has member] at pick
  obtain ⟨cxx,_,_,hit,ok⟩ := RuntimeCompare.Unwind.Search.dispatched valid pick
  obtain ⟨_,pos,bound,_,_,_,_,_,_,_,kind⟩ :=
    RuntimeCompare.Unwind.Search.handler valid cxx hit ok
  rcases kind with ⟨a,entry,idx,same,matched⟩ | ⟨never,_⟩
  · cases same
    exact ⟨pos,bound,matched,a,entry,idx,rfl⟩
  · cases never

/-- Follow the installed selector all the way to the defined
version requirement and the word supplied by the ordinary binder. -/
theorem pickedImport (t : Trace c.tls cfg) (h : List Call) (bias : Nat)
    (has : e ∈ x.exceptions) (member : r ∈ e.records)
    (valid : (actionSource e r).Valid table) (imported : Cxx.imported name = true)
    (pick : RuntimeCompare.Unwind.Search.dispatch (actionSource e r) (controlBytes (actionSource e r) (t.mem h) bias)
      x.classes src off = some (.handler pad k (some name))) :
    ∃ a ∈ r.types, a.index = k ∧ a.name = name ∧ ∃ i,
      c.tls.obj.raw[i]? = some ⟨name,0x11,0,0,0⟩ ∧
      c.tls.obj.ver.entries[i]? = some (some ⟨Cxx.typeVersion name,false,some Cxx.stdlib⟩) ∧
      Record.mk a.slot 1 i 0 false ∈ TlsUse.requests x.consumer ∧
      ∀ v, t.other ⟨a.slot,1,i,0,false⟩ = .data (word v) →
        let p := r.typeField a
        let slot := rip (bias+p) (peek 4 (t.mem h) p)
        peek 8 (t.mem h) (slot-bias) = v % 2^64 := by
  obtain ⟨_,_,_,a,entry,idx,same⟩ := picked t h bias has member valid pick
  obtain ⟨field,target⟩ := handler t h has member entry bias
  simp only [same,imported,↓reduceIte] at target
  obtain ⟨_,i,row,ver,req,wordAt⟩ := target
  refine ⟨a,entry,idx,same,i,row,ver,req,?_⟩
  intro v written
  dsimp only
  rw [field,Nat.add_sub_cancel_left]
  exact wordAt v written

/-- When dispatch picks a user class, recover the public, unambiguous
conversion and walk its actual descriptor slots. Only the thrown
object's memory supplies the virtual base adjustments. -/
theorem pickedClass (t : Trace c.tls cfg) (h : List Call) {bias : Nat} (abi : Rebased t bias)
    (has : e ∈ x.exceptions) (member : r ∈ e.records)
    (valid : (actionSource e r).Valid table) (user : Cxx.imported name = false)
    (pick : RuntimeCompare.Unwind.Search.dispatch (actionSource e r)
      (controlBytes (actionSource e r) (t.mem h) bias)
      x.classes src off = some (.handler pad k (some name))) :
    ∃ a ∈ r.types, a.index = k ∧ a.name = name ∧
      ∃ path, Rtti.Match x.classes ⟨src,[]⟩ name path ∧
      ∀ mem obj out, Rtti.Observed mem path.hops obj out →
        let p := r.typeField a
        let site := rip (bias+p) (peek 4 (t.mem h) p)
        ∃ d ∈ x.classes, d.name = src ∧
          Rtti.walk (t.mem h) mem bias (peek 8 (t.mem h) (site-bias)) path.hops
            ((bias+d.address) % 2^64) obj = some out := by
  obtain ⟨_,_,test,a,entry,idx,same⟩ := picked t h bias has member valid pick
  have localSrc : Cxx.imported src = false := by
    cases imp : Cxx.imported src with
    | false => rfl
    | true => simp [matchesType,imp,user] at test
  obtain ⟨path,route,matchOk⟩ := RuntimeCompare.Unwind.Search.userMatch localSrc test
  refine ⟨a,entry,idx,same,path,matchOk,?_⟩
  intro mem obj out seen
  subst name
  exact catchObject t h abi has member entry user route seen

/-- A Rust context installation after any call history returns
to a nonzero pad in the same rebased function. -/
theorem panicPad (t : Trace c.tls cfg) (h : List Call) (bias : Nat)
    (has : e ∈ x.exceptions) (member : r ∈ e.records)
    (valid : (actionSource e r).Valid table) {phase : Phase}
    (ok : RuntimeCompare.Unwind.RustPersonality.run (actionSource e r)
      (controlBytes (actionSource e r) (t.mem h) bias) off phase = some (.install pad)) :
    let start := bias+r.row.span.start
    start < start+pad ∧ start+pad < start+r.row.span.size ∧
      ∃ site, RuntimeCompare.Unwind.select table off = some site ∧ site.pad = pad := by
  rw [controls t h bias has member] at ok
  obtain ⟨pos,bound,site⟩ := RuntimeCompare.Unwind.RustPersonality.landing valid ok
  change pad < r.row.span.size at bound
  exact ⟨Nat.lt_add_of_pos_right pos,Nat.add_lt_add_left bound _,site⟩

end LinkReference.Dynamic.TlsStartup
