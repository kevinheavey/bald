import DriverOwesJoin
import StaticNoDynamicTables
import TraceCoverage

/-! For a static image the same successful read serves tables and contents. -/
namespace LinkReference.Equivalence.DriverOwesJoin
open SystemLink.Meaning

structure Layout (c : Case) : Prop where
  listed : c.listed = true
  apart : c.apart = true
  required : c.required = true
  enters : c.enters = true
  ranges : c.ranges = true
  walked : c.walked = true
  headers : c.headers = true
  stepped : c.stepped = true
  pages : c.pages = true

structure Contents (c : Case) : Prop where
  sections : c.sections = true
  routines : c.routines = true
  edges : c.edges = true
  slots : c.slots = true
  featured : c.featured = true
  resolvers : c.resolvers = true
  guarded : c.guarded = true

set_option maxHeartbeats 1500000

theorem Layout.delivers {c : Case} (h : Layout c) : Delivers .layout c := by
  intro x mem own
  simp only [Case.conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; dsimp only at own; revert own; decide)
    | exact h.listed
    | exact h.apart
    | exact h.required
    | exact h.enters
    | exact h.ranges
    | exact h.walked
    | exact Bool.and_eq_true_iff.mpr ⟨h.headers,h.stepped⟩
    | exact h.pages

theorem Contents.delivers {c : Case} {b : ByteArray} {a : Nat} (h : Contents c)
    (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) : Delivers .contents c := by
  rw [empty] at opened
  obtain ⟨_,tags,_,rows⟩ := StaticNoDynamic.startup opened
  change c.view.tags = [] at tags
  have entries : c.view.entries = [] := rows rfl
  have applied : c.applied = true := by simp [Case.applied,empty,entries]
  have words : (c.fillable && c.bindable && c.counted && c.answerable) = true := by
    rw [Case.fillable,Case.bindable,Case.counted,Case.answerable,tags,entries]
    simp
  intro x mem own
  simp only [Case.conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; dsimp only at own; revert own; decide)
    | exact h.sections
    | exact h.routines
    | exact h.edges
    | exact applied
    | exact words
    | exact h.slots
    | exact h.featured
    | exact h.resolvers
    | exact h.guarded

theorem unwinding {c : Case} (disabled : c.options.frameHeader = false)
    (absent : (c.present.all fun x => !SystemLink.Frames.named (c.data x.1)) = true) :
    Delivers .unwinding c := by
  have ok : c.unwinds = true := by
    rw [Case.unwinds,disabled]
    have all := List.all_eq_true.mp absent
    simp only [Bool.not_false,Bool.true_or,Bool.true_and]
    apply Bool.or_eq_true_iff.mpr
    right
    rw [List.all_eq_true]
    intro x mem
    exact Bool.or_eq_true_iff.mpr (.inl (all x mem))
  intro x mem own
  simp only [Case.conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ok | (exfalso; dsimp only at own; revert own; decide)

/-- Check only section names, sizes and paired constructor boundaries. -/
def noArrays (c : Case) : Bool :=
  Case.arrays.all fun t =>
    (List.range c.program.atoms.size).all (fun i =>
      let d := c.program.atoms[i]!.data
      SystemLink.outputName d.name != "." ++ t.1 || d.size == 0) &&
    c.places.edge[s!"__{t.1}_start"]? == c.places.edge[s!"__{t.1}_end"]?

theorem emptyArrays {c : Case} (checked : noArrays c = true) : StaticNoDynamic.EmptyArrays c := by
  simp only [noArrays,List.all_eq_true,Bool.and_eq_true,List.mem_range,beq_iff_eq] at checked
  constructor
  · intro t mem i lt name
    have h := (checked t mem).1 i lt
    simpa [name] using h
  · intro t mem a b first last
    exact Option.some.inj (first.symm.trans (((checked t mem).2).trans last))

structure Static (c : Case) : Prop where
  layout : Layout c
  fixed : StaticNoDynamic.Fixed c
  empty : ∃ a, c.places.startup = some (a,a)
  contents : Contents c
  disabled : c.options.frameHeader = false
  absent : (c.present.all fun x => !SystemLink.Frames.named (c.data x.1)) = true
  quiet : TraceCoverage.quiet c = true
  bare : TraceCoverage.bare c.view = true

theorem Static.five {c : Case} {b : ByteArray} (h : Static c)
    (opened : File.open b c.places.startup = .ok c.file) : Five c := by
  obtain ⟨_,empty⟩ := h.empty
  exact ⟨h.layout.delivers,StaticNoDynamic.ordinary h.fixed opened empty,
    h.contents.delivers opened empty,unwinding h.disabled h.absent,TraceCoverage.delivers h.quiet h.bare⟩

#print axioms Static.five

end LinkReference.Equivalence.DriverOwesJoin
