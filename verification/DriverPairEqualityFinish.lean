import RelrParsedDual
import LinkFinishStage
import SystemLinkMeaning

/-! Compare the audit and finish readers without a section map. Even
a segment whose bytes overlap the ELF header gets the same cut bound. -/
namespace LinkReference.Equivalence.DriverPairEquality
open SystemLink.Meaning Relr LinkFinish
open CoreLink (bind_ok)

def segment (h : LinkFinish.Program) : Mapping.Segment :=
  ⟨h.kind,h.offset,h.vaddr,h.filesz,h.memsz⟩

variable {b out : ByteArray} {f : File} {r : Option (Nat × Nat)} {p a n : Nat}

set_option maxHeartbeats 2000000 in
theorem readers (ok : File.open b r = .ok f) :
    f.view.machine = .x86 ∧ Elf.Format.of b = {} ∧
    f.view.segments = (LinkFinish.programs b).map segment := by
  unfold File.open at ok
  split at ok
  · rename_i v read
    cases ok
    refine ⟨(SystemLink.View.read_sound read).2,?_⟩
    change _ ∧ v.segments = _
    unfold SystemLink.View.read at read
    obtain ⟨u,parsed,done⟩ := bind_ok.mp read
    split at done
    · cases done
      change _ ∧ u.segments = _
      obtain ⟨_,valid,h⟩ := bind_ok.mp parsed
      have check := CoreLink.require_ok.mp valid
      simp only [Bool.and_eq_true] at check
      have ident := List.all_eq_true.mp check.1.1.2
      have four : Elf.bytes b 4 = 2 := beq_iff_eq.mp (ident 4 (by decide))
      have five : Elf.bytes b 5 = 1 := beq_iff_eq.mp (ident 5 (by decide))
      have fmt : Elf.Format.of b = {} := by simp [Elf.Format.of,four,five]
      refine ⟨fmt,?_⟩
      dsimp only at h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      generalize segs : List.map _ (List.map _ (List.map _ (List.range _))) = ss at h
      have eq : ss = (LinkFinish.programs b).map segment := by
        rw [← segs]
        simp only [LinkFinish.programs,LinkFinish.readProgram,fmt,List.map_map,Function.comp_def,segment]
        rfl
      rw [← eq]
      repeat' first
        | obtain ⟨_,_,h⟩ := bind_ok.mp h
        | (cases h; rfl)
        | contradiction
        | split at h
    · contradiction
  · contradiction

theorem machine (ok : File.open b r = .ok f) : f.view.machine = .x86 := (readers ok).1

private theorem belowMax {k : Nat} {xs : List Nat} (mem : k ∈ xs) (start : Nat) :
    k ≤ xs.foldl max start := by
  suffices start ≤ xs.foldl max start ∧ (k ∈ xs → k ≤ xs.foldl max start) from this.2 mem
  clear mem
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le,each⟩ := ih (max start x)
    rw [List.foldl_cons]
    refine ⟨by omega,?_⟩
    intro h
    rcases List.mem_cons.mp h with rfl | tail
    · omega
    · exact each tail

private theorem beforeCut {x : LinkFinish.Image} (read : LinkFinish.Image.read b = .ok x)
    {h : LinkFinish.Program} (mem : h ∈ LinkFinish.programs b) (pos : h.filesz ≠ 0) :
    h.offset+h.filesz ≤ x.cut := by
  unfold LinkFinish.Image.read at read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  cases read
  apply belowMax
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨h,List.mem_filter.mpr ⟨mem,by simp [pos]⟩,rfl⟩)

theorem mappedCut (ok : File.open b r = .ok f) (near : f.view.offset b a n = some p)
    {x : LinkFinish.Image} (read : LinkFinish.Image.read b = .ok x) : p+n ≤ x.cut := by
  obtain ⟨s,found,_,fit,rfl⟩ := Mapping.mapRange_spec.mp near
  have hit := List.find?_some found
  simp only [Mapping.hit,decide_eq_true_eq] at hit
  have mem := List.mem_of_find?_eq_some found
  rw [(readers ok).2.2] at mem
  obtain ⟨h,member,rfl⟩ := List.mem_map.mp mem
  simp only [segment] at hit fit
  have inside : a < h.vaddr+h.filesz := Nat.lt_of_lt_of_le hit.2.2 (Nat.min_le_left _ _)
  have base : h.vaddr ≤ a := hit.2.1
  clear hit
  have le := beforeCut read member (by
    intro empty
    rw [empty,Nat.add_zero] at inside
    exact Nat.not_lt_of_ge base inside)
  simp only [Mapping.translate,segment]
  omega

/-- On a mapped range, only these two exceptions to the frame remain.
A failed finish read allows only the unchanged image. -/
def Protected (b : ByteArray) (p n : Nat) : Prop :=
  ∀ x, LinkFinish.Image.read b = .ok x → ∀ i < n,
    ¬ directoryField (Elf.Format.of b) (p+i) ∧
    ∀ j k, x.identity = some (j,k) → p+i < j ∨ j+k ≤ p+i

theorem fixedBytes (ok : File.open b r = .ok f) (near : f.view.offset b a n = some p) :
    Protected b p n → ∀ out, LinkFinish.Extends b out → ∀ i < n, out.data[p+i]? = b.data[p+i]? := by
  intro safe out ext i hi
  rcases ext with rfl | ⟨x,read,same⟩
  · rfl
  have cut := mappedCut ok near read
  exact same _ (by omega) (safe x read i hi).1 (safe x read i hi).2

private theorem protectedOfBytes (near : f.view.offset b a n = some p)
    (all : ∀ out : ByteArray, LinkFinish.Extends b out → out.size = b.size →
      ∀ i < n, out.data[p+i]? = b.data[p+i]?) : Protected b p n := by
  intro x read i hi
  apply Classical.byContradiction
  intro bad
  have room : p+i < b.data.size := by
    have bound : p+n ≤ b.data.size := (Mapping.mapRange_sound near).2
    omega
  let old := b.data[p+i]
  let v : UInt8 := if old = 0 then 1 else 0
  let changed : ByteArray := ⟨b.data.setIfInBounds (p+i) v⟩
  have ext : LinkFinish.Extends b changed := by
    refine .inr ⟨x,read,?_⟩
    intro j _ dir id
    exact Array.getElem?_setIfInBounds_ne (show p+i ≠ j by
      rintro rfl
      exact bad ⟨dir,id⟩)
  have eq : some v = some old := (Array.getElem?_setIfInBounds_self_of_lt room).symm.trans
    ((all changed ext Array.size_setIfInBounds i hi).trans (Array.getElem?_eq_getElem room))
  have same := Option.some.inj eq
  unfold v at same
  split at same <;> simp_all

private theorem byte (b : ByteArray) (i : Nat) :
    Elf.bytes b i = (b.data[i]?.getD 0).toNat := by
  unfold Elf.bytes
  split
  · rename_i h
    rw [getElem?_pos b.data i h]
    rfl
  · rename_i h
    rw [getElem?_neg b.data i h]
    rfl

theorem fixedNumber (ok : File.open b r = .ok f) (near : f.view.offset b a n = some p)
    (ext : LinkFinish.Extends b out) (safe : Protected b p n) :
    Elf.number out p n = Elf.number b p n := by
  unfold Elf.number Store.read
  congr 1
  apply List.map_congr_left
  intro i mem
  rw [byte,byte,fixedBytes ok near safe out ext i (List.mem_range.mp mem)]

/-- A failed protection test actually permits a different number, even
if finishing is required to keep the file length unchanged. -/
theorem fixedNumber_iff (ok : File.open b r = .ok f) (near : f.view.offset b a n = some p) :
    Protected b p n ↔ ∀ out, LinkFinish.Extends b out → Elf.number out p n = Elf.number b p n := by
  refine ⟨fun safe _ ext => fixedNumber ok near ext safe,?_⟩
  intro all
  apply protectedOfBytes near
  intro out ext size i hi
  have same : Store.read (Elf.bytes out) p n = Store.read (Elf.bytes b) p n := by
    rw [← (Elf.Metadata.number_octets out p n).2,all out ext,
      (Elf.Metadata.number_octets b p n).2]
  have atByte : Elf.bytes out (p+i) = Elf.bytes b (p+i) := by
    have eq := congrArg (fun xs => xs[i]?) same
    simpa [Store.read,hi] using eq
  have bound := (Mapping.mapRange_sound near).2
  have left : p+i < out.data.size := show p+i < out.size by omega
  have right : p+i < b.data.size := show p+i < b.size by omega
  rw [byte,byte,Array.getElem?_eq_getElem left,Array.getElem?_eq_getElem right] at atByte
  rw [Array.getElem?_eq_getElem left,Array.getElem?_eq_getElem right]
  exact congrArg some (UInt8.toNat_inj.mp atByte)

#print axioms fixedNumber_iff
#print axioms fixedNumber
end LinkReference.Equivalence.DriverPairEquality
