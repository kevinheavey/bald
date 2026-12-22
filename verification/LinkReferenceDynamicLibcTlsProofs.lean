import LinkReferenceDynamicLibcProofs
import LinkReferenceTlsProofs

/-! Find the byte that a thread-relative address in the executable
names in a particular thread.
The glibc loader supplies the actual thread pointer and block list. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf LinkLayout
open Relr.Dynamic.Tls (Block Change admitted template initialMemory)

variable {x : Image} {b : ByteArray}

def HasTLS (x : Image) (h : Program) :=
  x.layout.phdrs.find? (·.segment.kind == 7) = some h

/-- The program header used to compute the offsets can be read
back through e_phoff, e_phentsize and e_phnum in the actual PIE. -/
theorem tlsHeader (c : Certificate x b) {h : Program} (found : HasTLS x h) :
    ∃ k, k < number b 56 2 ∧
      let p := number b 32 8 + number b 54 2*k
      number b p 4 = 7 ∧ number b (p+4) 4 = h.flags ∧
      number b (p+8) 8 = h.segment.offset ∧ number b (p+16) 8 = h.segment.vaddr ∧
      number b (p+32) 8 = h.segment.filesz ∧ number b (p+40) 8 = h.segment.memsz ∧
      number b (p+48) 8 = h.align := by
  unfold HasTLS at found
  have selected := List.find?_some found
  have kind : h.segment.kind = 7 := beq_iff_eq.mp selected
  obtain ⟨k,lt,atK⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some found)
  have hdr : ∀ a ∈ elfHeader x.layout.osabi x.layout.entry x.layout.phdrs.length x.layout.shoff
      (x.layout.spots.length+1) 3, number b a.pos a.width = a.val := by
    intro a ha
    apply c.present.2 a
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))
  have fields : ∀ a ∈ programCells (64+56*k) h, number b a.pos a.width = a.val := by
    intro a ha
    apply c.present.2 a
    have row := List.mk_mem_indexed_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨lt,atK⟩)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,row,ha⟩)))
  simp only [elfHeader,programCells,List.forall_mem_cons] at hdr fields
  obtain ⟨_,_,_,_,_,_,phoff,_,_,_,stride,count,_⟩ := hdr
  obtain ⟨typ,flags,file,va,_,size,mem,align,_⟩ := fields
  rw [phoff,stride,count]
  exact ⟨k,lt,typ.trans kind,flags,file,va,size,mem,align⟩

private theorem extent {h : Program} (found : HasTLS x h) (positive : 0 < h.align) :
    h.segment.vaddr + h.segment.memsz ≤ threadPointer x.layout := by
  have bound := (LinkReference.Tls.aligned (h.segment.vaddr+h.segment.memsz) h.align positive).1
  unfold HasTLS at found
  simp only [threadPointer,found,Option.map_some,Option.getD_some]
  rw [alignTo,Nat.mul_comm]
  exact bound

/-- In any sequence of admitted TLS writes, only those belonging to
the same thread and module can affect this particular address. -/
def Isolated (xs : List Block) (w : Block) (p : Nat) :=
  ∀ (m : Relr.Store.File) (writes : List Change), (∀ c ∈ writes, admitted xs c) →
    Relr.Store.queue m (writes.map Change.write) p =
      Relr.Store.queue m ((writes.filter fun c => c.owner.key == w.key).map Change.write) p

theorem isolated_at {xs : List Block} {w : Block} (valid : Relr.Dynamic.Tls.layout xs)
    (live : w ∈ xs) {off : Nat} (lt : off < w.init.length) : Isolated xs w (w.base+off) := by
  intro m writes ok
  have eq := congrArg (fun bs : List Nat => bs[off]?)
    (Relr.Dynamic.Tls.isolation valid live m writes ok)
  rw [List.getElem?_eq_getElem (by simpa),List.getElem?_eq_getElem (by simpa),
    Relr.Store.read_at,Relr.Store.read_at] at eq
  exact Option.some.inj eq

/-- Convert a thread-relative address equation to the physical initialized
byte and the write-isolation guarantee for this particular thread. -/
theorem executableByte {address : Nat} {addend delta : Int}
    {h : Program} (header : HasTLS x h) (aligned : 0 < h.align)
    {off : Nat} (inside : off < h.segment.memsz)
    (location : (address : Int) + addend = ↑h.segment.vaddr + ↑off)
    {xs : List Block} {w : Block} (valid : Relr.Dynamic.Tls.layout xs) (live : w ∈ xs)
    (main : w.delta = threadPointer x.layout - h.segment.vaddr)
    (init : w.init = template b h.segment) (mem : Relr.Store.File)
    (offset : (delta+w.tp) % modulus =
      ((w.tp : Int) + address + addend - threadPointer x.layout) % modulus) :
    let p := ((delta+w.tp) % modulus).toNat
    p = w.base + off ∧ Isolated xs w p ∧ initialMemory mem xs p =
      if off < h.segment.filesz then bytes b (h.segment.offset+off) else 0 := by
  intro p
  have bound := extent header aligned
  have desc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 w live
  obtain ⟨_,_,_,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp desc).1
  have dest : p = w.base + off := by
    dsimp only [p,Block.base,modulus]
    unfold modulus at offset
    omega
  have value := Relr.Dynamic.Tls.template_exact b h.segment off inside
  rw [← init] at value
  refine ⟨dest,?_,?_⟩
  · rw [dest]
    exact isolated_at valid live (List.getElem?_eq_some_iff.mp value).choose
  rw [← Relr.Dynamic.Tls.initialized valid live mem] at value
  obtain ⟨_,val⟩ := List.getElem?_eq_some_iff.mp value
  rw [Relr.Store.read_at,← dest] at val
  exact val

end LinkReference.Dynamic.Libc
