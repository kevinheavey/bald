import DriverCtorOrder
import StaticNoDynamicTables

/-! Stream 124. Use the static reader with an empty resolver range.
Constructor ranges are separate and can contain arbitrarily many pointers. -/
namespace SystemLink.Meaning.DriverCtorOrder
open LinkReference.Equivalence Case

def Covered (c : Case) (name : String) : Prop :=
  ∃ xs a z, Placed c name xs a z ∧ xs.Pairwise (Earlier c)

structure Arrays (c : Case) : Prop where
  preinit : Covered c "preinit_array"
  init : Covered c "init_array"
  fini : Covered c "fini_array"

theorem constructors {c : Case} (tags : c.view.tags = []) (h : Arrays c) :
    c.startsAndStops = true := by
  rw [startsAndStops,List.all_eq_true]
  rintro ⟨name,start,len⟩ mem
  have covered : Covered c name := by
    simp only [arrays,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h.preinit
    · exact h.init
    · exact h.fini
  obtain ⟨xs,a,z,placed,order⟩ := covered
  dsimp only
  rw [placed.parts_eq,tags,placed.first,placed.last]
  simp [in_order order,placed.filled]

/-- Only command, header and placement facts. The open below supplies the
actual tags, versions and relocation rows for this same file. -/
structure Fixed (c : Case) : Prop where
  exec : c.options.kind = .exec
  noLoader : c.options.interp = none
  kind : c.view.kind = 2
  interp : c.view.interp = none
  count : c.places.count = 0

set_option maxHeartbeats 1000000 in
theorem delivers {c : Case} {b : ByteArray} {a : Nat} (fixed : Fixed c)
    (placed : Arrays c) (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) : Delivers Stage.tables c := by
  rw [empty] at opened
  obtain ⟨_,tags,versions,rows⟩ := StaticNoDynamic.startup opened
  change c.view.tags = [] at tags
  change c.view.versions = [] at versions
  have entries : c.view.entries = [] := rows rfl
  have sharedOff : c.shared = false := by rw [shared,fixed.exec]; rfl
  have unloaded : c.loaded = false := by rw [loaded,sharedOff,fixed.interp]; rfl
  have dir : c.directory = true := by
    simp [directory,Options.fileType,Options.static,fixed.exec,fixed.noLoader,fixed.kind,fixed.interp,tags]
  have symbols : (c.requests && c.versioned) = true := by
    rw [requests,Case.versioned,unloaded,entries,tags,versions,fixed.count]
    rfl
  have flags : (c.manners && c.understood && c.anchored) = true := by
    rw [manners,understood,anchored,tags,sharedOff]
    rfl
  intro x mem own
  simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; dsimp only at own; revert own; decide)
    | exact constructors tags placed
    | exact dir
    | exact flags
    | exact symbols
    | (dsimp only; rw [aliases,entries]; rfl)
    | (dsimp only; rw [spelled,tags]; rfl)
    | (dsimp only; rw [exports,unloaded]; rfl)
    | (dsimp only; rw [hashed,tags]; rfl)

/-- The remaining driver obligation concerns the same selection, placements
and opened file as the other stages. -/
theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (facts : ∀ files args p extra kept x t l b (f : File),
      Ready s m files args p extra kept x t l → s.write x t l = some b → f.bytes = b →
      File.open b (m.places t l).startup = .ok f →
      Fixed ⟨p.grown extra,m.places t l,f⟩ ∧ Arrays ⟨p.grown extra,m.places t l,f⟩ ∧
      ∃ a, (m.places t l).startup = some (a,a)) : Owes s m Stage.tables := by
  intro files args p extra kept x t l b f ready written bytes opened
  obtain ⟨fixed,placed,a,empty⟩ := facts files args p extra kept x t l b f ready written bytes opened
  exact delivers fixed placed opened empty

/-- A failed order check refutes the stage itself. -/
theorem rejected {c : Case} (bad : c.startsAndStops = false) : ¬ Delivers Stage.tables c := by
  intro ok
  have good := ok ("constructors",c.startsAndStops) (by
    simp only [conditions,List.mem_cons,true_or,or_true]) rfl
  exact Bool.false_ne_true (bad.symm.trans good)

#print axioms constructors
#print axioms delivers
#print axioms owes
#print axioms rejected
end SystemLink.Meaning.DriverCtorOrder
