import DriverDomainRelaRows
import SystemLinkScanProofs

/-! PC32 writes in ordinary allocated PROGBITS. The RELA table bounds
cover the read of r_offset. The scan separately checks the write. -/
namespace LinkReference.Equivalence.DriverRelaDest
open DriverGnuDomain DriverDomainRela Relr.Elf SystemLink
open Relr.Elf.Objects (FileInfo)
open LinkObjects (rowOffsets)

variable {file raw : ObjectFile} {f : FileInfo} {a : Atom} {n k : Nat} {r : Reloc}

private theorem extent {s : Relr.Elf.Objects.Section} (tabs : Short.Tables file.bytes f)
    (at_ : f.sections[n]? = some s) (read : InputSection .x86 file.bytes f s a.data)
    (live : a.data.alloc = true) (bits : a.data.kind = 1) :
    a.data.data = file.bytes.extract s.start (s.start+s.size) ∧ a.data.data.size = s.size := by
  have kind := read.kind.symm.trans bits
  have data := read.data live (by omega)
  have fits : s.start + s.size ≤ file.bytes.size := by
    rcases tabs.extents s (Array.mem_of_getElem? at_) with h | ⟨_,_,h⟩
    · have := h.2
      omega
    · exact h.resolve_left (by omega)
  refine ⟨data,?_⟩
  rw [data,ByteArray.size_extract]
  omega

/-- Use the same section and row numbers in the selected object and
the input directory. Even when adjacent file bytes exist, the extracted
contribution ends exactly at sh_size. -/
theorem selected (reg : regular file.bytes = true) (sel : Selected file raw f)
    (slot : file.sections[n]? = some a.data) (live : a.data.alloc = true)
    (bits : a.data.kind = 1) (entry : a.data.relocs[k]? = some r) :
    ∃ s p, f.sections[n]? = some s ∧ s.index = n ∧
      (rowOffsets f s)[k]? = some p ∧ Field file.bytes p ∧
      r.offset = number file.bytes p 8 ∧ r.code = 2 ∧
      a.data.data = file.bytes.extract s.start (s.start+s.size) ∧
      a.data.data.size = s.size ∧ a.data.size = s.size ∧
      (r.offset + 4 ≤ a.data.size ↔
        s.start + number file.bytes p 8 + 4 ≤ s.start + s.size) := by
  obtain ⟨_,_,s,at_,idx,read⟩ := DriverPCNumber.sectionAt sel slot
  have tabs := sel.retained.decoded.tables
  have rows := input reg tabs read (.inl live)
  obtain ⟨p,hp,field,rfl,code,_,_⟩ := rows.atIndex entry
  obtain ⟨data,size⟩ := extent tabs at_ read live bits
  refine ⟨s,p,at_,idx,hp,field,rfl,code,data,size,read.size,?_⟩
  rw [read.size]
  change number file.bytes p 8 + 4 ≤ s.size ↔ _
  omega

/-- The subtraction form needs a lower bound even for an offset of zero. -/
theorem fits (off size : Nat) :
    off + 4 ≤ size ↔ 4 ≤ size ∧ off ≤ size - 4 := by omega

variable {p : Plan}

/-- An out-of-bounds PC32 fails before any name or TLS check. -/
theorem outside (i : Nat) (cpu : p.options.machine = .x86) (code : r.code = 2)
    (cross : a.data.size < r.offset + 4) :
    p.relocation i a r = .error
      s!"{p.link.source.files[a.file]!.path}: relocation type {(2 : Nat)} in {a.data.name} is outside the section" := by
  have rule : Machine.x86.rule 2 = some (.whole .relative 4 .signed) := rfl
  have marker : Machine.x86.marker 2 = false := rfl
  simp only [Plan.relocation,Plan.machine,cpu,code,marker,rule,Bool.false_eq_true,ite_false,
    Rule.whole,require,decide_eq_false (Nat.not_le.mpr cross)]
  <;> rfl

/-- A successful scan of this row implies containment without any
invariant on the plan or hypothesis about symbol resolution. -/
theorem necessary {i : Nat} {needs : List Plan.Need} (cpu : p.options.machine = .x86)
    (code : r.code = 2) (ok : p.relocation i a r = .ok needs) :
    r.offset + 4 ≤ a.data.size := by
  by_cases bad : r.offset + 4 ≤ a.data.size
  · exact bad
  rw [outside i cpu code (Nat.lt_of_not_ge bad)] at ok
  contradiction

/-- For a direct use of an ordinary symbol defined in a retained,
allocated section of the executable, the size test is also sufficient.
Exclude section symbols, which have a separate merge-offset check. -/
theorem direct_iff (i : Nat) {j m off : Nat}
    (cpu : p.options.machine = .x86) (exe : p.options.kind = .exec) (code : r.code = 2)
    (place : p.place (p.link.key a.file r.symbol) = .inside j m off)
    (kept : p.link.source.dropped[j]!.contains m = false)
    (alloc : p.link.source.files[j]!.sections[m]!.alloc = true)
    (plain : (p.link.source.files[a.file]!.symbols[r.symbol]?).any (·.kind == 3) = false)
    (ordinary : p.threadLocal (p.link.key a.file r.symbol) = false) :
    p.relocation i a r = .ok [.resolver (p.link.key a.file r.symbol)] ↔
      r.offset + 4 ≤ a.data.size := by
  refine ⟨necessary cpu code,fun room => ?_⟩
  let key := p.link.key a.file r.symbol
  have target (obj : ObjectFile) (what : Unit → String) :
      p.checkTarget obj what key = .ok () := by
    by_cases global_ : p.link.isGlobal key = true <;>
      simp [Plan.checkTarget,show p.place key = .inside j m off from place,
        global_,kept,alloc,require] <;> rfl
  have far : p.behind p.link.source.files[a.file]! a r (.whole .relative 4 .signed)
      (p.link.key a.file r.symbol) = none := by
    simp [Plan.behind,plain,guard]
    <;> rfl
  have fixed : p.dynamic (p.link.key a.file r.symbol) = false := by
    simp [Plan.dynamic,place,Plan.shared,exe]
  have rule : Machine.x86.rule 2 = some (.whole .relative 4 .signed) := rfl
  have marker : Machine.x86.marker 2 = false := rfl
  unfold key at target
  simp only [Rule.whole] at far
  simp only [Plan.relocation,Plan.machine,cpu,code,marker,rule,Bool.false_eq_true,ite_false,
    target,far,place,ordinary,fixed,Plan.direct,exe,Rule.whole,require,decide_eq_true room]
  <;> rfl

/-- Recover containment for *every* raw row targeting a selected live
section, starting from a whole successful scan. No separate assertion
that the reader kept this particular row is required. -/
theorem scanned {opts : Options} {link : Linkage} {atoms : Array Atom}
    (ok : Plan.scan opts link atoms = .ok p) (cpu : opts.machine = .x86)
    (mem : a ∈ atoms) (source : link.source.files[a.file]? = some file)
    (reg : regular file.bytes = true) (sel : Selected file raw f)
    (slot : file.sections[n]? = some a.data) (live : a.data.alloc = true)
    (bits : a.data.kind = 1) :
    p.link.source.files[a.file]? = some file ∧
    ∃ s, f.sections[n]? = some s ∧ s.index = n ∧ a.data.data.size = s.size ∧
      ∀ pos ∈ rowOffsets f s, number file.bytes pos 8 + 4 ≤ s.size := by
  obtain ⟨done,options,links,atomsEq⟩ := Plan.scan_ok ok
  have machine : p.machine = .x86 := by rw [Plan.machine,options,cpu]
  refine ⟨by rw [links]; exact source,?_⟩
  obtain ⟨_,_,s,at_,idx,read⟩ := DriverPCNumber.sectionAt sel slot
  have tabs := sel.retained.decoded.tables
  have rows := input reg tabs read (.inl live)
  refine ⟨s,at_,idx,(extent tabs at_ read live bits).2,?_⟩
  intro pos hp
  have listed : decode file.bytes pos ∈ a.data.relocs := by
    rw [← Array.mem_toList_iff,rows.rows]
    exact List.mem_map_of_mem hp
  have code : (decode file.bytes pos).code = 2 := (rows.fields pos hp).code
  obtain ⟨rule,known,serves⟩ := done.serves a (atomsEq.symm ▸ mem) _ listed
    (by rw [machine,code]; rfl)
  rw [machine,code] at known
  have ruleEq : rule = .whole .relative 4 .signed := Option.some.inj known.symm
  have room := serves.inside
  rw [ruleEq,read.size] at room
  exact room

#print axioms direct_iff
#print axioms scanned
#print axioms selected
#print axioms outside
#print axioms necessary
end LinkReference.Equivalence.DriverRelaDest
