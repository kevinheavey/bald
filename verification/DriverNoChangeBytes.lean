import CoreLinkPatch
import SectionMeans
import ShortImageProofs

/-! Ordinary read-only PROGBITS in a fixed executable. The copy is
specified at the file displacement of a decoded PT_LOAD, before opening
the file. The input bytes and placement are those of the same Case. -/
namespace DriverNoChangeBytes
open SystemLink SystemLink.Meaning Relr

variable {b : ByteArray} {h : Short.Header} {a i start : Nat} {c : Case}

structure Kept (c : Case) (i a : Nat) : Prop where
  present : (i,a) ∈ c.present
  whole : Case.whole (c.data i) = true
  kind : (c.data i).kind = 1
  alloc : (c.data i).alloc = true
  writes : (c.data i).writes = false
  code : (c.data i).code = false
  tls : (c.data i).tls = false
  aligned : a % (c.data i).align = 0
  nonempty : 0 < (c.data i).size
  clean : (c.data i).relocs = #[]

structure Stored (b : ByteArray) (h : Short.Header) (a : Nat) (d : Contribution) : Prop where
  load : h ∈ Short.loads b
  read : h.flags &&& 4 = 4
  locked : h.flags &&& 2 = 0
  lo : h.address ≤ a
  hi : a + d.size ≤ h.address + h.stored

structure Copy (b : ByteArray) (h : Short.Header) (a : Nat) (d : Contribution) : Prop
    extends Stored b h a d where
  exactBytes : b.extract (h.offset + (a - h.address)) (h.offset + (a - h.address) + d.size) = d.data

/-- A writable header cannot even partially overlap this range. This
uses separation of the decoded headers, including their permissions. -/
private theorem closed {d : Contribution} (layout : Short.Mappable false b)
    (reads : Short.Reads b c.view) (copy : Copy b h a d) : c.writable a d.size = false := by
  suffices no : (c.view.access.any fun (s,f,_) =>
      s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+d.size && a < s.vaddr+s.memsz) = false by
    simp only [Case.writable,no,Bool.and_false]
  rw [reads.access,List.any_map,Bool.eq_false_iff,ne_eq,List.any_eq_true]
  rintro ⟨g,hit⟩
  simp only [Function.comp_apply,Short.Header.segment,Bool.and_eq_true,bne_iff_ne,
    decide_eq_true_eq] at hit
  obtain ⟨mem,⟨⟨kind,w⟩,left⟩,right⟩ := hit
  have gm := Short.mem_loads.mpr ⟨mem,eq_of_beq kind⟩
  have bound := (layout.fits h copy.load).2.1
  have lo := copy.lo
  have hi := copy.hi
  have hm := copy.load
  have apart := layout.apart
  generalize Short.loads b = hs at apart hm gm
  induction apart with
  | nil => cases hm
  | cons first _ ih =>
    rcases List.mem_cons.mp hm with rfl | ht <;> rcases List.mem_cons.mp gm with rfl | gt
    · exact w copy.locked
    · have := first _ gt
      unfold Short.up Short.page at this
      omega
    · have := first _ ht
      unfold Short.up Short.page at this
      omega
    · apply ih <;> assumption

private theorem slice {p n q : Nat} (room : p+n ≤ b.size) (lt : q < n) :
    Elf.bytes b (p+q) = Elf.bytes (b.extract p (p+n)) q := by
  have small : q < (b.extract p (p+n)).size := by rw [ByteArray.size_extract]; omega
  simp only [Elf.bytes,dite_eq_left small,dite_eq_left (show p+q < b.size by omega)]
  simp [ByteArray.get,ByteArray.data_extract]

/-- The static reader sees no loader writes at all. In particular
there is no need to assume a successful span check at the placement. -/
theorem reader {f : File} (opened : File.open b (some (start,start)) = .ok f) :
    f.bytes = b ∧ Short.Reads b f.view ∧ f.view.writes f.bytes = [] ∧ f.spans = #[] := by
  unfold File.open at opened
  split at opened
  · rename_i v read
    cases opened
    obtain ⟨reads,started⟩ := Short.view_reads read
    have entries := (started.entries.resolve_right (fun bad => bad.1 rfl)).2
    refine ⟨rfl,reads,?_⟩
    simp [View.spans,View.writes,View.eager,entries,started.tags]
  · cases opened

theorem holds (opened : File.open b (some (start,start)) = .ok c.file)
    (layout : Short.Mappable false b) (k : Kept c i a) (copy : Copy b h a (c.data i)) :
    c.holds i a = true := by
  obtain ⟨bytes,reads,writes,_⟩ := reader opened
  obtain ⟨mem,kind⟩ := Short.mem_loads.mp copy.load
  let p := h.offset + (a - h.address)
  have lo := copy.lo
  have hi := copy.hi
  have pos := k.nonempty
  have bound := (layout.fits h copy.load).2.1
  have near : c.near a (c.data i).size = some p := by
    unfold Case.near Case.view Case.bytes View.offset
    apply (Mapping.certified_iff c.file.read.layout).mpr
    rw [reads.segments]
    exact ⟨h.segment,List.mem_map_of_mem mem,kind,lo,by simp only [Short.Header.segment]; omega,hi,rfl⟩
  have room := (Mapping.mapRange_sound near).2
  rw [Case.bytes,bytes] at room
  have placed : SectionMeans.Placed c (c.data i) a p := by
    refine ⟨k.aligned,by simp [Contribution.zero,k.kind],near,by simp [Case.noted,k.kind],
      by simp [k.tls],?_,.inr (.inl (closed layout reads copy))⟩
    simp only [k.writes,k.code,Bool.false_eq_true,ite_false,View.allows,Case.view,
      reads.access,List.any_map,List.any_eq_true]
    exact ⟨h,mem,by simp [Short.Header.segment,kind,copy.read,lo,
      show a + (c.data i).size ≤ h.address + h.size by omega]⟩
  refine SectionMeans.holds (start := none) (keeps := fun _ => false) (joins := fun _ => false)
    (what := fun _ => (0,0)) placed ?_ (fun _ => rfl) ?_ (by simp) ?_ ?_
  · simp [k.clean]
  · simp [k.clean]
  · intro q lt
    right
    rw [Case.bytes,bytes,slice room lt,copy.exactBytes]
  · simp [Case.view,Case.bytes,writes]

/-- A disjoint batch of actual patch pieces supplies the exact copy.
The destination must be the displacement in the finished file's load. -/
theorem holds_of_puts {before : ByteArray} {pieces : List (Nat × ByteArray)}
    (opened : File.open b (some (start,start)) = .ok c.file)
    (layout : Short.Mappable false b) (k : Kept c i a)
    (stored : Stored b h a (c.data i))
    (size : (c.data i).data.size = (c.data i).size)
    (written : CoreLink.Patch.puts before pieces = .ok b)
    (apart : pieces.Pairwise fun x y => x.1+x.2.size ≤ y.1 ∨ y.1+y.2.size ≤ x.1)
    (piece : (h.offset + (a - h.address), (c.data i).data) ∈ pieces) :
    c.holds i a = true := by
  apply holds opened layout k (h := h)
  refine ⟨stored,?_⟩
  have exactPiece := ((CoreLink.Patch.puts_exact written apart).2.1 _ piece).2
  simpa only [size] using exactPiece

#print axioms reader
#print axioms holds
#print axioms holds_of_puts
end DriverNoChangeBytes
