import LinkReferenceDynamicTlsStartupProofs
import LinkReferenceDynamicTlsRuntimeProofs

/-! A TLS lookup and a language unwind read the same loaded memory.
The caller supplies the ordinary ABI symbol values and PLT history. -/
namespace LinkReference.Dynamic.TlsStartup
open Relr.Elf (peek number)
open Relr.Dynamic.PltX86 LinkObjects.Unwind
open Relr.Dynamic.Runtime (Record Call Config word)
open TlsUse (Safe requests unchanged)
open TlsUse.Runtime (Trace)

variable {x : Image} {b : ByteArray} {shared : Bool} {c : Certificate x b shared} {cfg : Config}
  {e : Exceptions.Expected} {r : Exceptions.Placed}

theorem part (c : Certificate x b shared) {p n : Nat}
    (live : Safe x.consumer c.tls.obj b.size p n) (i len : Nat)
    (start : i < n) (fit : i+len ≤ n) :
    Safe x.consumer c.tls.obj b.size (p+i) len := by
  have src : c.tls.obj.src.bytes = b := by rw [TlsUse.source c.tls]; rfl
  have loads := (Relr.Dynamic.header_sound c.tls.obj.directory).loads
  rw [src] at loads
  refine ⟨Relr.Mapping.mapRange_subrange loads live.1 i len start fit,?_⟩
  intro s hs
  have h := live.2 s hs
  omega

theorem ordinaryWord (t : Trace c.tls cfg) (h : List Call) {q : Record}
    (row : q ∈ requests x.consumer) (ordinary : [16,17,18,36].contains q.kind = false)
    {v : Nat} (action : t.other q = .data (word v)) :
    peek 8 (t.mem h) q.offset = v % 2^64 := by
  obtain ⟨cell,m,eq⟩ := LinkObjects.read_all t.compiled q row
  have used : TlsUse.Runtime.lower t.scope c.tls.obj cfg t.own t.other q =
      .ok ⟨q.offset,.data (word v)⟩ := by
    simp only [TlsUse.Runtime.lower,ordinary,Bool.not_false,↓reduceIte,action]
    rfl
  rw [used] at eq
  cases eq
  have effect := Relr.Dynamic.Runtime.effect t.safe (TlsUse.initial c.tls) h _ m
  apply TlsUse.Runtime.fetched _ (Nat.mod_lt _ (by decide))
  rw [show word (v % 2^64) = word v by simp [word]]
  simpa only [Trace.mem,Relr.Dynamic.Runtime.content,Relr.Dynamic.Runtime.Cell.size,
    Relr.Dynamic.Runtime.width] using effect

/-- Follow the loaded FDE and CIE from an indexed PC to the slot of
the personality. A TLS descriptor cannot change the CIE backlink or
either signed displacement. -/
theorem reached (t : Trace c.tls cfg) (h : List Call) (has : e ∈ x.exceptions)
    (member : r ∈ e.records) (bias pc : Nat)
    (inside : Contains ⟨bias+r.row.span.start,r.row.span.size⟩ pc) :
    let mem := t.mem h
    (∃ tab, output b true true = .ok tab ∧ search tab.index (pc-bias) = some r.row) ∧
    bias+r.row.fde+4 - peek 4 mem (r.row.fde+4) = bias+e.cie ∧
    rip (bias+(e.cie+19)) (peek 4 mem (e.cie+19)) = bias+e.slot := by
  intro mem
  obtain ⟨ranges,⟨fit,disp,_,rows⟩,cie,safe⟩ := c.language.1 e has
  obtain ⟨placed,_,_,_,_,_,back,_⟩ := rows r member
  obtain ⟨tab,parsed,ok,_⟩ := FrameIndex.lookup c.tls.frames ranges
  refine ⟨⟨tab,parsed,(ok.index_exact _ _).mpr ⟨?_,?_⟩⟩,?_,?_⟩
  · simpa [Exceptions.physical,parsed,Except.toOption] using placed
  · simp only [Contains] at inside ⊢
    omega
  · have live : peek 4 mem (r.row.fde+4) = number b (r.row.fde+4) 4 :=
      congrArg Relr.value (unchanged c.tls t.schedule h (part c (safe r member).1 4 4
        (by omega) (by omega)))
    omega
  · have live : peek 4 mem (e.cie+19) = number b (e.cie+19) 4 :=
      congrArg Relr.value (unchanged c.tls t.schedule h (part c cie 19 4 (by decide) (by decide)))
    rw [live,disp]
    exact displacement fit bias

/-- The slot of an imported personality asks the loader for the
versioned or unversioned function of the language runtime. -/
theorem dispatch (t : Trace c.tls cfg) (h : List Call) (has : e ∈ x.exceptions)
    (ext : e.language ≠ .staticRust) :
    e.language.library ∈ c.tls.obj.dir.needed ∧
    ∃ i, c.tls.obj.raw[i]? = some ⟨e.language.personality,0x12,0,0,0⟩ ∧
      c.tls.obj.ver.entries[i]? = some e.language.version ∧
      Record.mk e.slot 1 i 0 false ∈ requests x.consumer ∧
      ∀ v, t.other ⟨e.slot,1,i,0,false⟩ = .data (word v) → peek 8 (t.mem h) e.slot = v % 2^64 := by
  obtain ⟨_,⟨_,_,personality,_⟩,_⟩ := c.language.1 e has
  rw [Personality,ite_eq_right ext] at personality
  obtain ⟨lib,i,_,raw,version,rel⟩ := personality
  have req := (List.mem_filter.mp (List.mem_of_getElem? rel)).1
  exact ⟨lib,i,raw,version,req,fun v action => ordinaryWord (q := ⟨e.slot,1,i,0,false⟩) t h req rfl action⟩

/-- For a statically linked Rust runtime there is no dynamic lookup of
the personality. The slot holds the rebased address of the executable's
own definition, which lies in an executable segment. -/
theorem staticDispatch (t : Trace c.tls cfg) (h : List Call) (has : e ∈ x.exceptions)
    (own : e.language = .staticRust) (bias : Nat) :
    ∃ s ∈ c.tls.obj.raw, s.name = RustStd.personality ∧ s.info = 0x12 ∧ s.visibility = 0 ∧
      0 < s.shndx ∧ s.shndx < 0xff00 ∧
      (∃ p ∈ c.tls.obj.dir.ss.indexed, Relr.Mapping.hit s.value p.2 ∧
        (number c.tls.obj.src.bytes (number c.tls.obj.src.bytes 32 8+p.1*56+4) 4).testBit 0) ∧
      (t.other ⟨e.slot,8,0,s.value,false⟩ = .data (word (bias+s.value)) →
        peek 8 (t.mem h) e.slot = (bias+s.value) % 2^64) := by
  obtain ⟨_,⟨_,_,personality,_⟩,_⟩ := c.language.1 e has
  rw [Personality,ite_eq_left own] at personality
  obtain ⟨s,mem,name,info,vis,lo,hi,req,exec⟩ := personality
  exact ⟨s,mem,name,info,vis,lo,hi,exec,
    fun action => ordinaryWord (q := ⟨e.slot,8,0,s.value,false⟩) t h req rfl action⟩

theorem exceptionTable (t : Trace c.tls cfg) (h : List Call) (has : e ∈ x.exceptions)
    (member : r ∈ e.records) (bias : Nat) :
    let mem := t.mem h
    rip (bias+(r.row.fde+17)) (peek 4 mem (r.row.fde+17)) = bias+r.lsda ∧
    Relr.Store.read mem r.lsda r.payload.length = r.payload ∧
    Relr.Store.read mem (r.row.fde+21) r.instructions.length = r.instructions := by
  intro mem
  obtain ⟨_,⟨_,_,_,rows⟩,_,stable⟩ := c.language.1 e has
  obtain ⟨_,fit,field,data,code,_⟩ := rows r member
  obtain ⟨fde,lsda,_⟩ := stable r member
  refine ⟨?_,(unchanged c.tls t.schedule h lsda).trans data,?_⟩
  · have live : peek 4 mem (r.row.fde+17) = number b (r.row.fde+17) 4 :=
      congrArg Relr.value (unchanged c.tls t.schedule h (part c fde 17 4 (by omega) (by omega)))
    rw [live,field]
    exact displacement fit bias
  · by_cases zero : r.instructions.length = 0
    · simp [List.length_eq_zero_iff.mp zero,Relr.Store.read]
    exact (unchanged c.tls t.schedule h (part c fde 21 _ (by omega) (by omega))).trans code

/-- Imported types use a versioned absolute relocation. User classes
use a relative pointer to the retained descriptor. In either case the
LSDA operand still leads to the corresponding loader word. -/
theorem handler {c : Certificate x b} (t : Trace c.tls cfg) (h : List Call) (has : e ∈ x.exceptions)
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types) (bias : Nat) :
    rip (bias+r.typeField a) (peek 4 (t.mem h) (r.typeField a)) = bias+a.slot ∧
    if Cxx.imported a.name then
      Cxx.stdlib ∈ c.tls.obj.dir.needed ∧
      ∃ i, c.tls.obj.raw[i]? = some ⟨a.name,0x11,0,0,0⟩ ∧
        c.tls.obj.ver.entries[i]? = some (some ⟨Cxx.typeVersion a.name,false,some Cxx.stdlib⟩) ∧
        Record.mk a.slot 1 i 0 false ∈ requests x.consumer ∧
        ∀ v, t.other ⟨a.slot,1,i,0,false⟩ = .data (word v) →
          peek 8 (t.mem h) a.slot = v % 2^64
    else
      ∃ d ∈ x.classes, d.name = a.name ∧
        Record.mk a.slot 8 0 d.address false ∈ requests x.consumer ∧
        (t.other ⟨a.slot,8,0,d.address,false⟩ = .data (word (bias+d.address)) →
          peek 8 (t.mem h) a.slot = (bias+d.address) % 2^64) := by
  obtain ⟨_,⟨_,_,_,rows⟩,_,stable⟩ := c.language.1 e has
  obtain ⟨_,_,_,_,_,types,_⟩ := rows r member
  obtain ⟨_,_,fit,field,_,target⟩ := types a typed
  have unchangedField : peek 4 (t.mem h) (r.typeField a) = number b (r.typeField a) 4 :=
    congrArg Relr.value (unchanged c.tls t.schedule h ((stable r member).2.2 a typed))
  rw [unchangedField,field]
  refine ⟨displacement fit bias,?_⟩
  split at target <;> rename_i branch <;> simp only [branch,↓reduceIte]
  · obtain ⟨lib,i,_,_,raw,ver,row⟩ := target
    refine ⟨lib,i,raw,ver,row,fun v action => ordinaryWord (q := ⟨a.slot,1,i,0,false⟩) t h row rfl action⟩
  · obtain ⟨d,mem,eq,row⟩ := target
    refine ⟨d,mem,eq,row,fun action => ordinaryWord (q := ⟨a.slot,8,0,d.address,false⟩) t h row rfl action⟩

/-- The argument to a destructor registration and the private self
pointer agree after rebasing, even with descriptor calls elsewhere. -/
theorem registration (t : Trace c.tls cfg) (h : List Call) (bias : Nat)
    {n : Nat} (own : x.handle = some n) {a : Direct} (site : a ∈ x.consumer.job.direct)
    (sel : Batch.Handle.selects n a = true) :
    let m := x.consumer.layout.spots
    let p := addr m ".text"+a.offset
    let dest := Batch.Handle.address m n
    rip (bias+(p+4)) (peek 4 (t.mem h) p) = bias+dest ∧
    Record.mk dest 8 0 dest false ∈ requests x.consumer ∧
    (t.other ⟨dest,8,0,dest,false⟩ = .data (word (bias+dest)) →
      peek 8 (t.mem h) dest = (bias+dest) % 2^64) := by
  intro m p dest
  obtain ⟨_,_,row,refs⟩ := c.language.2.2 n (by simp [own])
  obtain ⟨fit,field,safe⟩ := refs a site sel
  have intact : peek 4 (t.mem h) p = number b p 4 :=
    congrArg Relr.value (unchanged c.tls t.schedule h safe)
  rw [intact,field]
  refine ⟨displacement fit bias,row,fun action => ordinaryWord (q := ⟨dest,8,0,dest,false⟩) t h row rfl action⟩

end LinkReference.Dynamic.TlsStartup
