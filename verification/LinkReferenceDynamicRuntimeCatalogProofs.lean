import LinkReferenceDynamicRuntimeCatalog
import LinkReferenceDynamicRuntimeEntryProofs

/-! Relocate the actual header words at any load bias. A lookup into
the loaded table agrees with the physical FDE map for every byte in
the PC range, independent of writes elsewhere in the image. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.PltX86 (rip displacement)
open TlsCompare (initial)
open LinkObjects.Unwind (search search_exact)

variable {x : Subject} {b : ByteArray} {s : Scan x b}

theorem address (t : Schedule s) (calls : List Call) (bias : Nat)
    {start n p base dst : Nat} (ok : Stable s.obj s.rows start n)
    (lo : start ≤ p) (hi : p+4 ≤ start+n) (rel : Relative (initial s.obj) p base dst) :
    rip (bias+base) (peek 4 (t.mem calls) p) = bias+dst := by
  have eq : peek 4 (t.mem calls) p = peek 4 (initial s.obj) p :=
    congrArg Relr.value (preserved t calls ok lo hi)
  rw [eq,rel.2]
  exact displacement rel.1 bias

theorem loadedHeader (d : Catalog s) (t : Schedule s) (calls : List Call) (bias : Nat) :
    let h := d.index.address
    peek 4 (t.mem calls) h = 0x3b031b01 ∧
    rip (bias+(h+4)) (peek 4 (t.mem calls) (h+4)) = bias+d.index.frame ∧
    peek 4 (t.mem calls) (h+8) = d.index.rows.length := by
  intro h
  obtain ⟨⟨_,_,stable⟩,magic,base,count,_⟩ := d.header
  refine ⟨?_,address t calls bias stable (by omega) (by omega) base,?_⟩
  · exact (congrArg Relr.value (preserved t calls stable (q := d.index.address)
      (k := 4) (Nat.le_refl _) (by omega))).trans magic
  · exact (congrArg Relr.value (preserved t calls stable (q := d.index.address+8)
      (k := 4) (by omega) (by omega))).trans count

theorem loadedRow (d : Catalog s) (t : Schedule s) (calls : List Call) (bias : Nat)
    {i : Nat} {r : LinkObjects.Unwind.Row} (row : d.index.rows[i]? = some r) :
    let h := d.index.address
    rip (bias+h) (peek 4 (t.mem calls) (h+12+8*i)) = bias+r.span.start ∧
    rip (bias+h) (peek 4 (t.mem calls) (h+16+8*i)) = bias+r.fde := by
  have stable := d.header.1.2.2
  obtain ⟨key,ptr⟩ := d.header.2.2.2.2.2 (i,r) (List.mk_mem_indexed_iff_getElem?.mpr row)
  have lt := (List.getElem?_eq_some_iff.mp row).choose
  dsimp only at key ptr
  exact ⟨address t calls bias stable (by omega) (by omega) key,
    address t calls bias stable (by omega) (by omega) ptr⟩

theorem lookup (d : Catalog s) {f : Frame} (live : f ∈ d.frames) (bias pc : Nat)
    (lo : bias ≤ pc) :
    search d.index.rows (pc-bias) = some f.row ↔
      bias+f.row.span.start ≤ pc ∧ pc < bias+f.row.span.start+f.row.span.size := by
  have row := (d.entire.2.2.2.2 f live).1.2.2
  rw [search_exact d.header.2.2.2.2.1, and_iff_right row]
  unfold LinkObjects.Unwind.Contains
  omega

end LinkReference.Dynamic.RuntimeCompare.Unwind
