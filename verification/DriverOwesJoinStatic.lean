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

-- Check the name lookups once. The stage proofs below only reduce the
-- stage tags, leaving the conditions themselves unevaluated.
private theorem stages (c : Case) :
    c.conditions.map (fun x => (owner x.1,x.2)) =
      (owners.map Prod.snd).zip (c.conditions.map Prod.snd) := by
  have names : (owners.map Prod.fst).map owner = owners.map Prod.snd := by decide +kernel
  rw [← names,← every_condition c]
  rfl

private theorem deliver {stage : Stage} {c : Case}
    (ok : ((((owners.map Prod.snd).zip (c.conditions.map Prod.snd)).filter
      fun x => decide (x.1 = stage)).map Prod.snd).all id = true) :
    Delivers stage c := by
  rw [← stages c] at ok
  intro x mem own
  have m := List.mem_map_of_mem (f := fun y : String × Bool => (owner y.1,y.2)) mem
  exact List.all_eq_true.mp ok _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true own⟩))

theorem Layout.delivers {c : Case} (h : Layout c) : Delivers .layout c := by
  apply deliver
  change [c.listed,c.apart,c.required,c.enters,c.ranges,c.walked,c.headers && c.stepped,c.pages].all id = true
  rw [h.listed,h.apart,h.required,h.enters,h.ranges,h.walked,h.headers,h.stepped,h.pages]
  rfl

theorem Contents.delivers {c : Case} {b : ByteArray} {a : Nat} (h : Contents c)
    (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) : Delivers .contents c := by
  rw [empty] at opened
  have read := StaticNoDynamic.startup opened
  have tags : c.view.tags = [] := read.2.1
  have entries : c.view.entries = [] := read.2.2.2 rfl
  have applied : c.applied = true := by simp [Case.applied,empty,entries]
  have words : (c.fillable && c.bindable && c.counted && c.answerable) = true := by
    unfold Case.fillable Case.bindable Case.counted Case.answerable
    rw [tags,entries]
    change (true && (true && ((!c.loaded || c.view.eager) || true)) && true && true) = true
    rw [Bool.or_true]
    rfl
  apply deliver
  change [c.sections,c.routines,c.edges,c.applied,
    c.fillable && c.bindable && c.counted && c.answerable,c.slots,c.featured,c.resolvers,c.guarded].all id = true
  rw [h.sections,h.routines,h.edges,applied,words,h.slots,h.featured,h.resolvers,h.guarded]
  rfl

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
  apply deliver
  change [c.unwinds].all id = true
  rw [ok]
  rfl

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
