import ImageStageJoin

/-! The two numerical premises of `LayoutClaim.complete` for regular x86-64 objects.
Count all section headers, even when the section is discarded. Charge each surviving
section separately, so overlapping file ranges need no disjointness hypothesis. -/
namespace SystemLink.Stages.DriverInputBounds
open Meaning

/-- A file-backed section fits inside the object. NOBITS requires a separate
memory limit, since even a tiny object can request arbitrarily large BSS. -/
def regular (f : ObjectFile) (limit alignment : Nat) : Bool :=
  f.machine == .x86 && 64 * f.sections.size ≤ f.bytes.size && f.bytes.size ≤ limit &&
  f.sections.all fun d => d.size ≤ (if d.zero then limit else f.bytes.size) && d.align ≤ alignment

def key (p : Selection) (i : Nat) : Section :=
  (p.atoms[i]!.file, p.atoms[i]!.data.index)

/-- Selection can edit code. Only the index and two inequalities need to
survive from the original section. The file and section lookups must succeed. -/
def within (p : Selection) (i : Nat) : Bool :=
  let a := p.atoms[i]!
  match p.link.source.files[a.file]? with
  | none => false
  | some f => match f.sections[a.data.index]? with
    | none => false
    | some d => a.data.size ≤ d.size && a.data.align ≤ d.align

structure Regular (p : Selection) (limit alignment : Nat) : Prop where
  files : p.link.source.files.all (regular · limit alignment) = true
  origin : (List.range p.atoms.size).all (within p) = true
  distinct : ((List.range p.atoms.size).map (key p)).Nodup

/-- The number of bytes in the regular inputs, counting repeated files again. -/
def bytes (p : Selection) : Nat :=
  ((List.range p.link.source.files.size).map fun i => p.link.source.files[i]!.bytes.size).sum

private theorem sumBound {α : Type} (xs : List α) (cost : α → Nat) (n : Nat)
    (h : ∀ x ∈ xs, cost x ≤ n) : (xs.map cost).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun x m => h x (by simp [m])
    have := h a (by simp)
    omega

variable {p : Selection} {limit alignment : Nat}

private theorem fromFile (h : Regular p limit alignment) {i : Nat} (hi : i < p.atoms.size) :
    key p i ∈ Live.places p.link.source ∧
    (LayoutPart.of p i).size + (LayoutPart.of p i).align ≤ limit + alignment := by
  have ok := List.all_eq_true.mp h.origin i (List.mem_range.mpr hi)
  simp only [within] at ok
  split at ok
  · contradiction
  next f hf =>
    split at ok
    · contradiction
    next d hd =>
      obtain ⟨fi, fe⟩ := Array.getElem?_eq_some_iff.mp hf
      obtain ⟨si, se⟩ := Array.getElem?_eq_some_iff.mp hd
      have file := Array.all_eq_true_iff_forall_mem.mp h.files f (fe ▸ Array.getElem_mem fi)
      simp only [regular, Bool.and_eq_true, decide_eq_true_eq] at file
      have row := Array.all_eq_true_iff_forall_mem.mp file.2 d (se ▸ Array.getElem_mem si)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at row ok
      have size : d.size ≤ limit := Nat.le_trans row.1 (by split <;> first | exact Nat.le_refl _ | exact file.1.2)
      have orig : p.link.source.files[p.atoms[i]!.file]!.sections[p.atoms[i]!.data.index]! = d := by
        rw [getElem!_pos p.link.source.files _ fi, fe, getElem!_pos f.sections _ si, se]
      constructor
      · apply List.mem_flatMap.mpr
        refine ⟨p.atoms[i]!.file, List.mem_range.mpr fi, List.mem_map.mpr ?_⟩
        rw [getElem!_pos p.link.source.files _ fi, fe]
        exact ⟨_, List.mem_range.mpr si, rfl⟩
      · change (Slots.source p p.atoms[i]!).size + (Slots.source p p.atoms[i]!).align ≤ _
        unfold Slots.source
        simp only [orig]
        split
        · exact Nat.add_le_add size row.2
        · exact Nat.add_le_add (Nat.le_trans ok.1 size) (Nat.le_trans ok.2 row.2)

private theorem tableBytes (h : Regular p limit alignment) :
    64 * (Live.places p.link.source).length ≤ bytes p := by
  unfold Live.places bytes
  simp only [List.length_flatMap, List.length_map, List.length_range]
  generalize he : List.range p.link.source.files.size = xs
  have valid : ∀ i ∈ xs, i < p.link.source.files.size := by simp [← he]
  clear he
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have fi := valid i (by simp)
    have file := Array.all_eq_true_iff_forall_mem.mp h.files _ (Array.getElem_mem fi)
    simp only [regular, Bool.and_eq_true, decide_eq_true_eq] at file
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, getElem!_pos p.link.source.files i fi]
    exact Nat.add_le_add file.1.1.2 (ih fun j m => valid j (by simp [m]))

theorem parts (h : Regular p limit alignment) (kept : Section → Bool) :
    (placed p kept).length ≤ bytes p / 64 ∧
    ((placed p kept).map fun i => (LayoutPart.of p i).size + (LayoutPart.of p i).align).sum ≤
      (placed p kept).length * (limit + alignment) := by
  have subset : (List.range p.atoms.size).map (key p) ⊆ Live.places p.link.source := by
    intro x m
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
    exact (fromFile h (List.mem_range.mp hi)).1
  have count := h.distinct.length_le_of_subset subset
  rw [List.length_map] at count
  constructor
  · have le : (placed p kept).length ≤ (List.range p.atoms.size).length := List.length_filter_le _ _
    have := tableBytes h
    omega
  · exact sumBound _ _ _ fun _ m => (fromFile h (mem_placed.mp m).1).2

/-- A small-object profile. Up to 16 MiB in total gives at most 2^18
section headers. Each section costs at most 2 MiB plus 1 MiB for alignment.
The allowance for tables includes the empty list and a GNU property note. -/
theorem bounds (h : Regular p (2^21) (2^20)) (total : bytes p ≤ 2^24)
    (kept : Section → Bool) (still : Bool) (extras : List Extra) (names : List String)
    (few : extras.length ≤ 4) (small : ∀ e ∈ extras, e.size ≤ 4096 ∧ e.align ≤ 4096)
    (used : names.length ≤ 2^30) :
    let x := LayoutInput.of p kept still extras names
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 := by
  obtain ⟨count, load⟩ := parts h kept
  have tables := sumBound extras (fun e => e.size + e.align) 8192 fun e m =>
    Nat.add_le_add (small e m).1 (small e m).2
  simp only [LayoutInput.load, LayoutInput.of, List.map_map, Function.comp_def, List.length_map]
  omega

/-- Static case with no requested tables or linker-defined names.
The ELF header and program header table are not entries of `LayoutInput.extras`. -/
theorem minimal (h : Regular p (2^21) (2^20)) (total : bytes p ≤ 2^24)
    (kept : Section → Bool) (still : Bool) :
    let x := LayoutInput.of p kept still [] []
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 :=
  bounds h total kept still [] [] (by decide) (by simp) (by decide)

end SystemLink.Stages.DriverInputBounds
