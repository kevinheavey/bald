import DriverImageSectionsStores
import DriverNoChangeBytes
import DriverSignedDisp

/-! Transport the section writer's local PC32 edit and ordinary copies
through the same joined file. The field can have either sign. -/
namespace DriverImageSections
open SystemLink SystemLink.Meaning SectionMeans CoreLink Relr.Elf
open LinkReference.Equivalence.DriverSignedDisp (readStore)

variable {J : Type} {x : Batch J} {b u : ByteArray} {j : J} {c : Case}
  {i a point : Nat}

private theorem digit {src : ByteArray} {p q : Nat} (lt : q < src.size)
    (same : b.data[p]? = src.data[q]?) : bytes b p = bytes src q := by
  rw [Array.getElem?_eq_getElem (show q < src.data.size from lt)] at same
  obtain ⟨dst,eq⟩ := Array.getElem?_eq_some_iff.mp same
  unfold bytes
  rw [dite_eq_left (show p < b.size from dst),dite_eq_left lt]
  exact congrArg UInt8.toNat eq

/-- In particular, writable data needs no read-only hypothesis. -/
theorem plain (run : Published x b) (opened : File.open b (some (point,point)) = .ok c.file)
    (placed : Placed c (c.data i) a (x.start j))
    (job : Returned x j (c.data i).data) (full : (c.data i).data.size = (c.data i).size)
    (clean : (c.data i).relocs = #[]) : c.holds i a = true := by
  obtain ⟨eq,_,quiet,_⟩ := DriverNoChangeBytes.reader opened
  refine SectionMeans.holds (start := none) (keeps := fun _ => false) (joins := fun _ => false)
    (what := fun _ => (0,0)) placed ?_ (fun _ => rfl) ?_ (by simp) ?_ ?_
  · simp [clean]
  · simp [clean]
  · intro k lt
    rw [← full] at lt
    right
    rw [Case.bytes,eq]
    exact digit lt (read run job k lt)
  · simp [Case.view,Case.bytes,quiet]

def encoded (v : Int) := Machine.x86.store 4 (Patch.word 4 v)

private theorem width (v : Int) : (encoded v).size = 4 := by
  simp [encoded,Machine.store,Machine.format,Relr.Elf.Format.encode,ByteArray.size,Relr.Elf.digits_length]

private theorem numberAt {off : Nat} {src : ByteArray} {v : Int}
    (run : Published x b) (job : Returned x j u)
    (patch : Patch.put src off (encoded v) = .ok u) :
    number b (x.start j+off) 4 = Patch.word 4 v := by
  obtain ⟨len,room,copy,_⟩ := Patch.put_exact patch
  rw [width] at room copy
  have same (k : Nat) (lt : k < 4) : bytes b (x.start j+off+k) = bytes (encoded v) (0+k) := by
    rw [Nat.add_assoc,Nat.zero_add]
    apply digit (by rwa [width])
    rw [read run job _ (by omega)]
    have eq := congrArg (fun d : ByteArray => d.data[k]?) copy
    simp only [ByteArray.data_extract,Array.getElem?_extract] at eq
    rwa [ite_eq_left (show k < min (off+4) u.data.size - off by change k < min _ u.size - _; omega)] at eq
  have stored : number (encoded v) 0 4 = Patch.word 4 v :=
    readStore _ (by change (v % 4294967296).toNat < 4294967296; omega)
  refine Eq.trans ?_ stored
  unfold number Relr.Store.read
  rw [List.map_congr_left (fun k h => same k (List.mem_range.mp h))]

/-- The only patch premise concerns the local slice, before any
publication. The target is interpreted at the case's actual places. -/
theorem caller {r : Reloc} {target : Nat} {v : Int}
    (run : Published x b) (opened : File.open b (some (point,point)) = .ok c.file)
    (placed : Placed c (c.data i) a (x.start j))
    (job : Returned x j u) (full : (c.data i).data.size = (c.data i).size)
    (one : (c.data i).relocs = #[r]) (code : r.code = 2)
    (patch : Patch.put (c.data i).data r.offset (encoded v) = .ok u)
    (small : target < 2^64) (delta : v = (target : Int)+r.addend-(a+r.offset : Nat))
    (fits : -2^31 ≤ v ∧ v < 2^31)
    (reaches : FieldMeans.Reaches c c.program.atoms[i]!.file (c.data i) r target) :
    c.holds i a = true := by
  obtain ⟨eq,_,quiet,_⟩ := DriverNoChangeBytes.reader opened
  obtain ⟨len,room,_,outside⟩ := Patch.put_exact patch
  rw [width,full] at room
  rw [width] at outside
  have held : FieldMeans.Holds c (a+r.offset) 4 v := by
    constructor
    · have sub : c.near (a+r.offset) 4 = some (x.start j+r.offset) :=
        Relr.Mapping.mapRange_subrange c.file.read.layout placed.near _ _ (by omega) room
      rw [Case.number,sub,Option.map_some,Case.bytes,eq,numberAt run job patch]
    · simp [File.still,quiet]
  have field := FieldMeans.relative (fit := .signed) (by decide) small
    (congrArg (· % (2^64 : Int)) delta) fits.1 fits.2 held reaches
  refine SectionMeans.holds (start := none) (keeps := fun _ => false)
    (joins := fun _ => false) (what := fun _ => (r.offset,4)) placed ?_ (fun _ => rfl)
    ?_ (fun _ _ => rfl) ?_ ?_
  · intro n lt mark
    rw [one] at lt mark
    have : n = 0 := by simp at lt; omega
    subst n
    simp [anchors,code] at mark
  · intro n lt _
    rw [one] at lt
    have : n = 0 := by simp at lt; omega
    subst n
    rw [one]
    change Good _ _ _ _ _ _ r _ _ _
    unfold Good
    rw [code,ite_eq_right (by decide)]
    exact ⟨rfl,.whole .relative 4 .signed,rfl,field⟩
  · intro k lt
    by_cases h : r.offset ≤ k ∧ k < r.offset+4
    · left
      rw [one]
      exact ⟨(r.offset,4),List.mem_singleton_self _,h⟩
    right
    rw [Case.bytes,eq]
    exact digit (by omega) ((read run job k (by omega)).trans (outside k (by omega)))
  · simp [Case.view,Case.bytes,quiet]

#print axioms plain
#print axioms caller
end DriverImageSections
