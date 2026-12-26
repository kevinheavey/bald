import StaticNoDynamic
import ClaimStages

/-! The static branch of Stage.tables. TablesClaim.complete requires a
dynamic room. Here no room is needed, and the conclusion is the whole
link's Delivers directly. -/
namespace SystemLink.Meaning.StaticNoDynamic
open LinkReference.Equivalence Case

/-- Facts supplied by the command, output headers and placement. -/
structure Fixed (c : Case) : Prop where
  exec : c.options.kind = .exec
  noLoader : c.options.interp = none
  kind : c.view.kind = 2
  interp : c.view.interp = none
  count : c.places.count = 0
  arrays : EmptyArrays c

/-- A startup resolver does not look up a dynamic symbol. -/
def Resolvers (c : Case) : Prop := ∀ e ∈ c.view.entries,
  c.view.machine.request e.code = some .indirect ∧ e.row = 0

set_option maxHeartbeats 1000000 in
private theorem checked {c : Case} (fixed : Fixed c) (tags : c.view.tags = [])
    (versions : c.view.versions = []) (rows : Resolvers c) : Delivers Stage.tables c := by
  have sharedOff : c.shared = false := by rw [shared,fixed.exec]; rfl
  have unloaded : c.loaded = false := by rw [loaded,sharedOff,fixed.interp]; rfl
  have dir : c.directory = true := by
    simp [directory,Options.fileType,Options.static,fixed.exec,fixed.noLoader,fixed.kind,fixed.interp,tags]
  have req : c.requests = true := by
    unfold requests
    rw [unloaded]
    simp only [Bool.not_false,ite_true,List.all_eq_true]
    intro e mem
    obtain ⟨code,row⟩ := rows e mem
    simp only [code,row]
    rfl
  have copies : c.aliases = true := by
    rw [aliases,List.all_eq_true]
    intro e mem
    rw [(rows e mem).1]
    rfl
  have ver : c.versioned = true := by
    rw [Case.versioned,tags,versions,fixed.count]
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
    | exact constructors tags fixed.arrays
    | exact dir
    | exact flags
    | exact copies
    | (dsimp only; rw [req,ver]; rfl)
    | (dsimp only; rw [spelled,tags]; rfl)
    | (dsimp only; rw [exports,unloaded]; rfl)
    | (dsimp only; rw [hashed,tags]; rfl)

/-- No PT_DYNAMIC on an opened file rules out all loader tables.
Startup may still have symbol-free resolver relocations. -/
theorem delivers {c : Case} {b : ByteArray} (fixed : Fixed c)
    (opened : File.open b c.places.startup = .ok c.file)
    (missing : c.view.segments.filter (·.kind == 2) = []) (rows : Resolvers c) :
    Delivers Stage.tables c := by
  obtain ⟨tags,versions⟩ := absent opened missing
  exact checked fixed tags versions rows

/-- For an empty startup range the reader establishes both the absence of
PT_DYNAMIC and the absence of relocations. -/
theorem ordinary {c : Case} {b : ByteArray} {a : Nat} (fixed : Fixed c)
    (opened : File.open b c.places.startup = .ok c.file)
    (empty : c.places.startup = some (a,a)) : Delivers Stage.tables c := by
  rw [empty] at opened
  obtain ⟨_,tags,versions,entries⟩ := startup opened
  refine checked fixed tags versions ?_
  intro e mem
  rw [show c.view.entries = [] from entries rfl] at mem
  contradiction

theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (fixed : ∀ files args p extra kept x t l b (f : File),
      Ready s m files args p extra kept x t l → s.write x t l = some b → f.bytes = b →
      File.open b (m.places t l).startup = .ok f →
      Fixed ⟨p.grown extra,m.places t l,f⟩ ∧ ∃ a, (m.places t l).startup = some (a,a)) :
    Owes s m Stage.tables := by
  intro files args p extra kept x t l b f ready written bytes opened
  obtain ⟨facts,a,empty⟩ := fixed files args p extra kept x t l b f ready written bytes opened
  exact ordinary facts opened empty

#print axioms delivers
#print axioms owes

end SystemLink.Meaning.StaticNoDynamic
