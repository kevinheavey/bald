import PatchField

/-! The two same-room cases. For a window operation the input may change around
stable fields. For field operations the raw input stays and the relocation values
may change. Neither case assumes the patched bytes. -/
namespace PatchField
open LinkPatch LinkLayout Relr.Elf Relr.Store PatchedLink

def image (b : ByteArray) : PatchedLink.Image Nat :=
  fun j => if j < b.size then some (bytes b j) else none

variable {old data out : ByteArray} {ops : List Copy} {base : Nat} {fs : List Field}

/-- Discharge the restored-piece branch directly from a decoded window copy. -/
theorem window_mends (r : Parallel.Result old data out ops) {a b : List Nat}
    (mem : Copy.mk base b (windows base fs) ∈ ops)
    (size : b.length = a.length) (lo : ∀ f ∈ fs, base ≤ f.file)
    (fill : Nat → Nat → Nat → Nat) :
    Mends fill (image old) (image out) (piece base a fs) (piece base b fs) := by
  refine .restored _ (steady size lo) ?_
  intro j has
  change base ≤ j ∧ j < base + b.length at has
  obtain ⟨k,rfl⟩ : ∃ k, j = base+k := ⟨j-base,by omega⟩
  have bound : base+b.length ≤ old.size := ((Parallel.checked r.safe).1 _ mem).1
  have lt : k < b.length := by omega
  have val := r.byte mem k lt
  change bytes out (base+k) = if protectedAt (windows base fs) k then bytes old (base+k) else b[k] at val
  simp only [piece,Nat.add_sub_cancel_left,image,r.size,ite_eq_left (show base+k < old.size by omega),
    List.getElem?_eq_getElem lt,val]
  constructor
  · intro _ miss
    rw [ite_eq_right miss]
  · intro miss
    rw [ite_eq_left (by apply Classical.byContradiction; intro h; exact miss ⟨by omega,h⟩)]

/-- A read of a full field determines each byte of the overlay. -/
private theorem placed {j : Nat} (holds : ∀ f ∈ fs, Holds (bytes out) f)
    (hit : (overlay base fs j).isSome) :
    overlay base fs j = some (bytes out (base+j)) := by
  unfold overlay at *
  cases h : fs.find? (covers (base+j)) with
  | none => simp [h] at hit
  | some f =>
    have bound := List.find?_some h
    simp only [covers,decide_eq_true_eq] at bound
    have eq := holds f (List.mem_of_find?_eq_some h)
    unfold Holds at eq
    simp only [Option.bind_some,← eq]
    rw [List.getElem?_eq_getElem (by rw [read_length]; omega),read_at,Nat.add_sub_of_le bound.1]

/-- The only edit is to relocation values in a fixed section. Equal spans
allow a change of target or addend but exclude moved and deleted fields. -/
theorem field_agreement {raw : List Nat} {prior : List Field} {w v : Written Nat}
    (readPlanOk : readPlan data old.size = .ok ops) (safe : Parallel.prepare old.size ops)
    (pass : check old ops fs)
    (room : base + raw.length ≤ old.size)
    (within : ∀ f ∈ fs, base ≤ f.file ∧ f.file+f.width ≤ base+raw.length)
    (spans : prior.map (fun f => (f.file,f.width)) = fs.map (fun f => (f.file,f.width)))
    (keeps : Keeps w v [(piece base raw prior,piece base raw fs)])
    (apart : Apart w) (full : image old = w.image) :
    ∃ out, Parallel.Result old data out ops ∧
      stamped v.zero v.stamp (image out) = v.image ∧
      ∀ j, (∀ f ∈ fs, write f ∈ ops → j < f.file ∨ f.file+f.width ≤ j) →
        image out j = image old j := by
  obtain ⟨out,_,r⟩ := Parallel.total old readPlanOk safe
  obtain ⟨holds,frame⟩ := PatchField.exact r pass
  have same (j) (free : ∀ f ∈ fs, write f ∈ ops → j < f.file ∨ f.file+f.width ≤ j) :
      image out j = image old j := by simp only [image,r.size,frame j free]
  have ps : v.pieces = [piece base raw fs] := by rw [keeps.after]; rfl
  refine ⟨out,r,mended keeps ?_ ?_,same⟩
  · intro j outside _
    rw [← full]
    apply same
    intro f m _
    have := outside _ (ps ▸ List.mem_singleton_self _)
    change ¬(base ≤ j ∧ j < base+raw.length) at this
    have := within f m
    omega
  · intro p m j has
    rw [ps,List.mem_singleton] at m
    subst p
    change base ≤ j ∧ j < base+raw.length at has
    obtain ⟨k,rfl⟩ : ∃ k, j = base+k := ⟨j-base,by omega⟩
    simp only [Written.byte,piece,ite_eq_left has.2,Nat.add_sub_cancel_left]
    by_cases hit : (overlay base fs k).isSome
    · rw [placed holds hit]
      simp [image,r.size,show base+k < old.size by omega]
    have miss : overlay base fs k = none := by simpa using hit
    rw [support] at hit
    have oldMiss : overlay base prior k = none := by
      suffices ¬(overlay base prior k).isSome by simpa using this
      rw [support]
      rintro ⟨f,m,lo,hi⟩
      have mem : (f.file,f.width) ∈ fs.map (fun g => (g.file,g.width)) :=
        spans ▸ List.mem_map_of_mem (f := fun g => (g.file,g.width)) m
      obtain ⟨g,mg,eq⟩ := List.mem_map.mp mem
      simp only [Prod.mk.injEq] at eq
      exact hit ⟨g,mg,by omega,by omega⟩
    have free (f) (m : f ∈ fs) (_ : write f ∈ ops) : base+k < f.file ∨ f.file+f.width ≤ base+k :=
      by apply Classical.byContradiction; intro bad; exact hit ⟨f,m,by omega,by omega⟩
    have was : piece base raw prior ∈ w.pieces := by rw [keeps.before]; simp
    rw [same _ free,full,found apart was has]
    simp only [Written.byte,piece,ite_eq_left has.2,Nat.add_sub_cancel_left,oldMiss,miss]

end PatchField

#print axioms PatchField.window_mends
#print axioms PatchField.field_agreement
