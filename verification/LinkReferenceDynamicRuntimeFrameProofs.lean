import LinkReferenceDynamicRuntimeCatalogProofs
import LinkReferenceCfaProofs

/-! The common record, its backward reference, the FDE range and
the entire CFA program in loaded memory. Keep the zero augmentation
and the LSDA pointer separate from the instruction bytes. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (read)
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.PltX86 (rip)
open TlsCompare (initial)
open Frames.Cfa (decode interpret)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {f : Frame}

theorem record (d : Catalog s) (t : Schedule s) (calls : List Call) (live : f ∈ d.frames)
    {p n : Nat} (lo : f.cie ≤ p) (hi : p+n ≤ f.row.fde+f.size) :
    read (t.mem calls) p n = read (initial s.obj) p n := by
  obtain ⟨first,last,_⟩ := (d.entire.2.2.2.2 f live).1
  exact preserved t calls d.entire.1.2.2 (by omega) (by omega)

theorem common (d : Catalog s) (t : Schedule s) (calls : List Call) (live : f ∈ d.frames) :
    let bs := f.kind.bytes f.cie
    read (t.mem calls) f.cie bs.length = bs ∧
    peek 4 (t.mem calls) f.row.fde + 4 = f.size ∧
    f.cie + peek 4 (t.mem calls) (f.row.fde+4) = f.row.fde+4 := by
  obtain ⟨_,_,before,len,cie,size,back,_⟩ := (d.entire.2.2.2.2 f live).2
  have first : 17 ≤ f.kind.first := by cases f.kind <;> simp [Kind.first]
  have eq {p} (lo : f.cie ≤ p) (hi : p+4 ≤ f.row.fde+f.size) :
      peek 4 (t.mem calls) p = peek 4 (initial s.obj) p :=
    congrArg Relr.value (record d t calls live lo hi)
  refine ⟨(record d t calls live (Nat.le_refl _) (by omega)).trans cie,?_⟩
  rw [eq (p := f.row.fde) (by omega) (by omega),eq (p := f.row.fde+4) (by omega) (by omega)]
  exact ⟨size,back⟩

theorem loadedProgram (d : Catalog s) (t : Schedule s) (calls : List Call)
    (bias : Nat) (live : f ∈ d.frames) :
    rip (bias+(f.row.fde+8)) (peek 4 (t.mem calls) (f.row.fde+8)) = bias+f.row.span.start ∧
    peek 4 (t.mem calls) (f.row.fde+12) = f.row.span.size ∧
    decode (f.instructions (t.mem calls)) = some f.ops ∧
    (interpret f.ops f.row.span.size).isSome = true := by
  obtain ⟨⟨lo,hi,_⟩,_,_,before,len,_,_,_,pc,sz,_,program,ok⟩ := d.entire.2.2.2.2 f live
  have first : 17 ≤ f.kind.first := by cases f.kind <;> simp [Kind.first]
  have ins := record d t calls live (p := f.row.fde+f.kind.first)
    (n := f.size-f.kind.first) (by omega) (by omega)
  refine ⟨address t calls bias d.entire.1.2.2 (by omega) (by omega) pc,?_,?_,ok⟩
  · exact (congrArg Relr.value (record d t calls live (p := f.row.fde+12) (n := 4)
      (by omega) (by omega))).trans sz
  · exact (congrArg decode ins).trans program

theorem handlers (d : Catalog s) (t : Schedule s) (calls : List Call) (bias : Nat)
    (live : f ∈ d.frames) {slot : Nat} (kind : f.kind = .handler slot) :
    peek 1 (t.mem calls) (f.row.fde+16) = 4 ∧
    rip (bias+(f.row.fde+17)) (peek 4 (t.mem calls) (f.row.fde+17)) = bias+f.lsda ∧
    rip (bias+(f.cie+19)) (peek 4 (t.mem calls) (f.cie+19)) = bias+slot := by
  obtain ⟨⟨lo,hi,_⟩,_,_,before,len,_,_,_,_,_,edges,_⟩ := d.entire.2.2.2.2 f live
  simp only [Frame.edges,kind] at edges
  simp [kind,Kind.bytes,LinkObjects.Cfi.exceptionCie,Relr.byteSize,Kind.first] at before len
  obtain ⟨tag,lsda,_,ptr,_⟩ := edges
  refine ⟨?_,address t calls bias d.entire.1.2.2 (by omega) (by omega) lsda,
    address t calls bias d.entire.1.2.2 (by omega) (by omega) ptr⟩
  exact (congrArg Relr.value (record d t calls live (p := f.row.fde+16) (n := 1)
    (by omega) (by omega))).trans tag

end LinkReference.Dynamic.RuntimeCompare.Unwind
