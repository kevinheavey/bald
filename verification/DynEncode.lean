import DynEncodeMir
import DynWriter

/-! Compare replacement's sequential vector appends with the full linker's
independently translated section stores on the same ordered requirements. -/
namespace Relr.Dynamic.Encode

open Writer Store

private theorem narrow (w x : Nat) : octets w (x % 256^w) = octets w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [Nat.pow_succ, octets, octets, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih]

private theorem link (n : Nat) :
    octets 4 ((16 + 16 * (n % 2^32)) % 2^32) = octets 4 (16 + n * 16) := by
  have eq : (16 + 16 * (n % 2^32)) % 2^32 = (16 + n * 16) % 2^32 := by
    rw [Nat.add_mod, Nat.mul_mod 16 (n % _), Nat.mod_mod, Nat.mul_comm n 16]
    rw [Nat.add_mod 16 (16*n), Nat.mul_mod 16 n]
  rw [eq]
  exact narrow 4 _

private theorem size (xs : List Aux) : (requirements xs).length = xs.length * 16 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [requirements,List.length_append,List.length_cons,octets,List.length_nil,ih]
    omega

private theorem header (v : VerNeed) (last : Bool) :
    Mir.header v last = octets 2 1 ++ octets 2 v.auxes.length ++ octets 4 v.file ++
      octets 4 16 ++ octets 4 (if last then 0 else 16 + (requirements v.auxes).length) := by
  have h : octets 2 (v.auxes.length % 2^16) = octets 2 v.auxes.length := narrow 2 _
  cases last <;> simp only [Mir.header,serialize,order,ite_false,ite_true,Bool.false_eq_true,
    List.append_nil,List.append_assoc,h,size,link]

private theorem versions (xs : List Aux) (buf : List Nat) :
    Mir.versions buf xs = buf ++ requirements xs := by
  induction xs generalizing buf with
  | nil => simp [Mir.versions,requirements]
  | cons a xs ih => rw [Mir.versions,ih,List.append_assoc]; rfl

private theorem libraries (xs : List VerNeed) (buf : List Nat) :
    Mir.libraries buf xs = buf ++ needs xs := by
  induction xs generalizing buf with
  | nil => simp [Mir.libraries,needs]
  | cons v vs ih =>
    rw [Mir.libraries,ih,versions,header,needs]
    simp only [List.append_assoc]

/-- No imposed list bound. The reported provider count is the low 32
bits. The two-byte auxiliary counts always use their low 16 bits. -/
theorem equivalent (xs : List VerNeed) :
    Mir.encode xs = (needs xs,xs.length % 2^32) := by
  simp only [Mir.encode,libraries,List.nil_append]

theorem readback (xs : List VerNeed) (p : Nat) (f : File) :
    (Mir.encode xs).1 =
      read (queue f (stores (Writer.Mir.needs p xs))) p (needs xs).length := by
  have h := reopen (tables 0 p 0 [] xs []).2.1 f [] (by simp)
  rw [equivalent]
  simpa using h.symm

private theorem bounded {xs : List Nat} (ys : List Nat) (distinct : xs.Nodup)
    (within : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have h := ih (ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (within y (by simp [hy])))
    have hx := within x (by simp)
    rw [List.length_erase_of_mem hx] at h
    have pos : 0 < ys.length := List.length_pos_iff.mpr (by rintro rfl; contradiction)
    simp only [List.length_cons]
    omega

def indices (xs : List VerNeed) := ((xs.map VerNeed.auxes).flatten).map Aux.index

private theorem counts {xs : List VerNeed} (nonempty : ∀ x ∈ xs, x.auxes ≠ []) :
    xs.length ≤ (indices xs).length ∧ ∀ x ∈ xs, x.auxes.length ≤ (indices xs).length := by
  unfold indices
  simp only [List.length_map]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y hy => nonempty y (by simp [hy]))
    have pos := List.length_pos_iff.mpr (nonempty x (by simp))
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.length_append,List.forall_mem_cons]
    exact ⟨by omega,by omega,fun y hy => by have := b y hy; omega⟩

/-- In the ordinary shared 15-bit index space, distinct requirements
and nonempty libraries exclude truncation and arithmetic overflow. -/
theorem representable {xs : List VerNeed} (nonempty : ∀ x ∈ xs, x.auxes ≠ [])
    (distinct : (indices xs).Nodup) (fit : ∀ i ∈ indices xs, i < 32768) :
    Mir.encode xs = (needs xs, xs.length) ∧
      ∀ v ∈ xs, v.auxes.length < 2^16 ∧ 16 + 16 * v.auxes.length < 2^32 := by
  have lim := bounded (List.range 32768) distinct (fun i hi => List.mem_range.mpr (fit i hi))
  rw [List.length_range] at lim
  obtain ⟨len,each⟩ := counts nonempty
  constructor
  · rw [equivalent, Nat.mod_eq_of_lt (show xs.length < 2^32 by omega)]
  intro v hv
  have := each v hv
  omega

end Relr.Dynamic.Encode
