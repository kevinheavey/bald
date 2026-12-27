import SectionMeans
import DriverWritersPieces

/-! A stored contribution with one R_X86_64_PC32. Replay the two puts of
Image.body in a buffer, which can be the whole image or just the section.
Only the resulting slice must survive subsequent writes and file opening. -/
namespace DriverCopyGaps
open SystemLink SystemLink.Meaning CoreLink SectionMeans

abbrev pc32 := Rule.whole .relative 4 .signed

/-- The same insertion as in Image.body. The field check below independently
compares the resulting displacement with the selected definition. -/
def payload (b : ByteArray) (at_ : Nat) (v : Int) : ByteArray :=
  Machine.x86.store 4 (pc32.insert (Machine.x86.read b at_ 4) v)

theorem width (b : ByteArray) (at_ : Nat) (v : Int) : (payload b at_ v).size = 4 := by
  unfold payload Machine.store Relr.Elf.Format.encode
  simp [ByteArray.size,Relr.Elf.digits_length,Machine.format]

structure Replay (c : Case) (d : Contribution) (p off : Nat) : Prop where
  full : d.data.size = d.size
  bounded : off + 4 ≤ d.size
  written : ∃ (b copied patched : ByteArray) (q : Nat) (v : Int),
    Patch.put b q d.data = .ok copied ∧ pc32.holds v = true ∧
    Patch.put copied (q+off) (payload copied (q+off) v) = .ok patched ∧
    c.bytes.extract p (p+d.size) = patched.extract q (q+d.size)

variable {c : Case} {d : Contribution} {p off i base : Nat}

open LinkRoutes DriverWriters

private theorem untouched (b : ByteArray) (ws : Stores) {n : Nat}
    (away : ∀ x ∈ ws, x.1 < p ∨ p+n ≤ x.1) :
    (write b ws).extract p (p+n) = b.extract p (p+n) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (write (store b x) xs).extract _ _ = _
    rw [ih _ (fun y m => away y (List.mem_cons_of_mem _ m))]
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro j
    simp only [ByteArray.data_extract,Array.getElem?_extract,store,Array.size_setIfInBounds]
    split
    · have := away x List.mem_cons_self
      exact Array.getElem?_setIfInBounds_ne (by omega)
    · rfl

/-- In the driver model, the patch deliberately overlaps the copy. Only
the remaining jobs must stay away. The two successful puts follow from
the extent bounds. For a whole-image trace take q = p and rewrite
the output by the trace to discharge made. -/
theorem ofStores {q : Nat} {b : ByteArray} {v : Int} {later : Stores}
    (full : d.data.size = d.size) (room : q+d.size ≤ b.size)
    (bounded : off+4 ≤ d.size) (fits : pc32.holds v = true)
    (made : c.bytes.extract p (p+d.size) = (write b (stores [(q,d.data),
      (q+off,payload (write b (emit q d.data.data.toList)) (q+off) v)] ++ later)).extract q (q+d.size))
    (away : ∀ x ∈ later, x.1 < q ∨ q+d.size ≤ x.1) : Replay c d p off := by
  let mid := d.data.copySlice 0 b q d.data.size
  have copy : Patch.put b q d.data = .ok mid := ite_eq_left (by omega)
  have size := (Patch.put_exact copy).1
  let word := payload mid (q+off) v
  let last := word.copySlice 0 mid (q+off) word.size
  have patch : Patch.put mid (q+off) word = .ok last := by
    unfold Patch.put
    rw [ite_eq_left (by rw [show word.size = 4 from width _ _ _]; omega)]
  refine ⟨full,bounded,b,mid,last,q,v,copy,fits,patch,?_⟩
  rw [made,DriverWriters.put copy]
  simp only [stores,List.flatMap_cons,List.flatMap_nil,List.append_nil,write_append,
    DriverWriters.put copy]
  rw [DriverWriters.put patch,untouched _ _ away]

/-- Both the prefix and the suffix survive the overwrite. Optional reads
distinguish a missing output byte from an actual zero. -/
theorem gap (run : Replay c d p off) (j : Nat) (lt : j < d.size)
    (out : j < off ∨ off+4 ≤ j) : c.bytes.data[p+j]? = d.data.data[j]? := by
  obtain ⟨full,bounded,b,mid,last,q,v,copy,_,patch,final⟩ := run
  obtain ⟨len,fit,inside,_⟩ := Patch.put_exact copy
  obtain ⟨len',_,_,outside⟩ := Patch.put_exact patch
  rw [width] at outside
  rw [full] at fit inside
  have size : last.data.size = b.size := len'.trans len
  have size' : mid.data.size = b.size := len
  have written := congrArg (fun a : ByteArray => a.data[j]?) inside
  have seen := congrArg (fun a : ByteArray => a.data[j]?) final
  simp only [ByteArray.data_extract,Array.getElem?_extract] at written seen
  rw [ite_eq_left (by omega)] at written
  rw [ite_eq_left (show j < min (q+d.size) last.data.size - q by omega),
    outside _ (by omega),written] at seen
  split at seen
  · exact seen
  · have h : j < d.data.data.size := show j < d.data.size by omega
    rw [Array.getElem?_eq_getElem h] at seen
    contradiction

theorem agreement (run : Replay c d p off) (j : Nat) (lt : j < d.size) :
    Covered [(off,4)] j ∨ Relr.Elf.bytes c.bytes (p+j) = Relr.Elf.bytes d.data j := by
  by_cases h : off ≤ j ∧ j < off+4
  · exact .inl ⟨_,List.mem_singleton_self _,h⟩
  right
  have src : j < d.data.size := run.full.symm ▸ lt
  have eq := gap run j lt (by omega)
  rw [Array.getElem?_eq_getElem (show j < d.data.data.size from src)] at eq
  obtain ⟨dst,same⟩ := Array.getElem?_eq_some_iff.mp eq
  unfold Relr.Elf.bytes
  rw [dite_eq_left (show p+j < c.bytes.size from dst),dite_eq_left src]
  exact congrArg UInt8.toNat same

theorem copies (run : Replay c d p off) : c.copies d p [(off,4)] = true :=
  SectionMeans.copies (agreement run)

/-- For a static section untouched by the loader, leave only placement
and the semantic check of the one field. No section walk or copy check
is assumed. -/
theorem holds {r : Reloc} (placed : Placed c (c.data i) base p)
    (one : (c.data i).relocs = #[r]) (code : r.code = 2)
    (run : Replay c (c.data i) p r.offset)
    (field : c.field base c.program.atoms[i]!.file (c.data i) r pc32 = some (r.offset,4))
    (quiet : c.file.still base (c.data i).size = true) : c.holds i base = true := by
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
    exact ⟨rfl,pc32,rfl,field⟩
  · rw [one]
    exact agreement run
  · intro w mem
    have h := List.all_eq_true.mp quiet w mem
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.imp_right Or.inl

#print axioms width
#print axioms ofStores
#print axioms gap
#print axioms agreement
#print axioms copies
#print axioms holds
end DriverCopyGaps
