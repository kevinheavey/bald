import LinkReferenceElf
import LinkReference

/-!
From a decoded static job to a complete byte array. No postcondition is
used as an admission test. Physical writes are proved to leave every ELF
directory entry intact and to fill every live field.
-/
namespace LinkReference
open LinkPlan LinkLayout LinkObjects Relr.Elf

def Directory.Protected (d : Directory) (fs : List Field) : Prop :=
  (∀ c ∈ d.head, c.stop ≤ d.body) ∧ (∀ c ∈ d.tail, d.limit ≤ c.pos) ∧
  (∀ f ∈ fs, d.body ≤ f.file ∧ f.file + f.width ≤ d.limit) ∧
  ∀ c ∈ d.fill, d.body ≤ c.pos ∧ c.stop ≤ d.limit ∧
    ∀ f ∈ fs, f.file + f.width ≤ c.pos ∨ c.stop ≤ f.file

instance (d : Directory) (fs : List Field) : Decidable (d.Protected fs) := by
  unfold Directory.Protected
  infer_instance

theorem Directory.Protected.apart {d : Directory} {fs : List Field}
    (safe : d.Protected fs) {c : Cell} (m : c ∈ d.cells) {f : Field} (hf : f ∈ fs) :
    f.file + f.width ≤ c.pos ∨ c.stop ≤ f.file := by
  obtain ⟨lo,hi⟩ := safe.2.2.1 f hf
  rcases List.mem_append.mp m with head | rest
  · exact .inr (Nat.le_trans (safe.1 c head) lo)
  rcases List.mem_append.mp rest with fill | tail
  · exact (safe.2.2.2 c fill).2.2 f hf
  · exact .inl (Nat.le_trans hi (safe.2.1 c tail))

def Directory.Present (d : Directory) (b : ByteArray) : Prop :=
  b.size = d.size ∧ ∀ c ∈ d.cells, number b c.pos c.width = c.val

theorem Directory.Present.read_tail {d : Directory} {b : ByteArray} (h : d.Present b) :
    ∀ c ∈ d.tail, number b c.pos c.width = c.val :=
  fun c m => h.2 c (List.mem_append_right _ (List.mem_append_right _ m))

theorem Directory.Present.read_fill {d : Directory} {b : ByteArray} (h : d.Present b) :
    ∀ c ∈ d.fill, number b c.pos c.width = c.val :=
  fun c m => h.2 c (List.mem_append_right _ (List.mem_append_left _ m))

instance (d : Directory) (b : ByteArray) : Decidable (d.Present b) := by
  unfold Directory.Present
  infer_instance

def build (j : Job) : Option ByteArray := do
  let d := directory j
  guard (d.Protected (plan j.source (layout j) (LinkResolve.lookup j.source.input)))
  let base ← Cell.pack d.size d.cells
  emit j.source (layout j) base

def Buildable (j : Job) : Prop :=
  let d := directory j
  d.Protected (plan j.source (layout j) (oracle j.source.input)) ∧
  Cell.Fits 0 d.size d.cells ∧ Feasible j.source (layout j) d.size

/-- The canonical executable contract. Other producers can choose a
different directory and placement and still satisfy ValidAt. -/
def Executable (j : Job) (b : ByteArray) (machine : Nat := 62) (flags : Nat := 0) :=
  (directory j machine flags).Present b ∧ ValidAt j.source (layout j) b

def validate (j : Job) (b : ByteArray) : Bool :=
  decide ((directory j).Present b) && validateAt j.source (layout j) b

theorem validate_iff (j : Job) (b : ByteArray) :
    validate j b = true ↔ Executable j b := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,validateAt_iff,Executable]

variable {j : Job} {b : ByteArray}

theorem phases : build j = some b ↔
    (directory j).Protected (plan j.source (layout j) (oracle j.source.input)) ∧
    ∃ base, Cell.pack (directory j).size (directory j).cells = some base ∧
      emit j.source (layout j) base = some b := by
  by_cases ok : (directory j).Protected (plan j.source (layout j) (oracle j.source.input)) <;>
    simp [build,lookup_oracle,ok,guard,failure,Option.bind_eq_some_iff]

theorem build_iff (j : Job) : (∃ b, build j = some b) ↔ Buildable j := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨safe,base,packed,wrote⟩ := phases.mp h
    refine ⟨safe,(Cell.pack_iff ..).mp ⟨base,packed⟩,?_⟩
    rw [← (Cell.pack_correct packed).1]
    exact progress.mp ⟨b,wrote⟩
  · rintro ⟨safe,fits,feasible⟩
    obtain ⟨base,packed⟩ := (Cell.pack_iff ..).mpr fits
    have size := (Cell.pack_correct packed).1
    obtain ⟨b,wrote⟩ := (progress (s := j.source) (l := layout j) (base := base)).mpr
      (by rw [size]; exact feasible)
    exact ⟨b,phases.mpr ⟨safe,base,packed,wrote⟩⟩

theorem pack_emit_correct {d : Directory} {s : Source} {l : Layout} {base : ByteArray}
    (safe : d.Protected (plan s l (oracle s.input)))
    (packed : Cell.pack d.size d.cells = some base) (wrote : emit s l base = some b) :
    d.Present b ∧ ValidAt s l b := by
  obtain ⟨size,contents⟩ := Cell.pack_correct packed
  obtain ⟨cert,len,_⟩ := emit_correct wrote
  refine ⟨⟨len.trans size,?_⟩,cert⟩
  intro c m
  have unchanged := frame wrote c.pos c.width
  unfold number
  rw [unchanged]
  · exact contents c m
  intro f hf
  exact safe.apart m hf

theorem build_correct (ok : build j = some b) : Executable j b := by
  obtain ⟨safe,base,packed,wrote⟩ := phases.mp ok
  exact pack_emit_correct safe packed wrote

theorem roundTrip (ok : build j = some b) : validate j b = true :=
  (validate_iff ..).mpr (build_correct ok)

/-- A successful full build and any other accepted placement agree on
observations of all live sites. No hypothesis about the reference image
appears in the other producer's validation. -/
theorem compare (ok : build j = some b) {l : Layout} {other : ByteArray}
    (pass : validateAt j.source l other = true) :
    observations (observed j.source (layout j) b) = observations (observed j.source l other) :=
  equivalent (build_correct ok).2 ((validateAt_iff ..).mp pass)

end LinkReference
