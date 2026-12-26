import DriverStaticTableJoinRows

/-! Stream 124 for a fixed static command. Join constructor placement,
header fields and startup records on the very file opened by Owes. -/
namespace SystemLink.Meaning.DriverStaticTableJoin
open Case DriverNoInterpreter LinkReference.Equivalence

variable {c : Case} {b : ByteArray} {a z : Nat}

private theorem versioned_iff (tags : c.view.tags = []) (versions : c.view.versions = []) :
    c.versioned = true ↔ c.places.count = 0 := by
  have none_ : c.view.attributes c.bytes 0 = none := by rw [View.attributes,tags]; rfl
  rw [Case.versioned,tags,versions,none_]
  simp

set_option maxHeartbeats 1200000 in
private theorem checked (h : Launch c) (tags : c.view.tags = [])
    (versions : c.view.versions = []) (machine : c.view.machine = .x86)
    (count : c.places.count = 0) (rows : ∀ e ∈ c.view.entries, Good e)
    (ctors : c.startsAndStops = true) : Delivers Stage.tables c := by
  have req := (requests_iff h tags machine).mpr rows
  have ver := (versioned_iff tags versions).mpr count
  have flags : (c.manners && c.understood && c.anchored) = true := by
    rw [manners,understood,tags,h.anchored,shared,h.exec]
    rfl
  intro x mem own
  simp only [conditions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; dsimp only at own; revert own; decide)
    | exact ctors
    | exact h.directory tags
    | exact flags
    | exact h.exports
    | exact aliases machine rows
    | (dsimp only; rw [req,ver]; rfl)
    | (dsimp only; rw [spelled,tags]; rfl)
    | (dsimp only; rw [hashed,tags]; rfl)

set_option maxHeartbeats 1500000 in
/-- Exact residual conditions. In particular an interpreter or a nonzero
dynamic symbol count cannot be hidden by an empty tag list. This is about
the table owner only. Stage.contents separately checks startup application. -/
theorem tables_iff (static : c.options.static = true)
    (opened : File.open b c.places.startup = .ok c.file)
    (bounds : c.places.startup = some (a,z)) :
    Delivers Stage.tables c ↔ Relr.Elf.number b 16 2 = 2 ∧ NoInterp b ∧
      c.places.count = 0 ∧ records b a z = true ∧ c.startsAndStops = true := by
  rw [bounds] at opened
  obtain ⟨r,rows⟩ := reads (c := c) opened
  obtain ⟨_,tags,versions,_⟩ := StaticNoDynamic.startup opened
  change c.view.tags = [] at tags
  change c.view.versions = [] at versions
  constructor
  · intro ok
    have dir : c.directory = true := ok ("dynamic section",c.directory)
      (by simp only [conditions,List.mem_cons,true_or,or_true]) rfl
    have symbols : (c.requests && c.versioned) = true :=
      ok ("dynamic symbols",c.requests && c.versioned)
        (by simp only [conditions,List.mem_cons,true_or,or_true]) rfl
    have exec := (Bool.and_eq_true_iff.mp static).1
    simp only [directory,Bool.and_eq_true] at dir
    have kind : Relr.Elf.number b 16 2 = 2 := by
      rw [Short.num_eq,← r.kind]
      simpa [Options.fileType,beq_iff_eq.mp exec] using dir.1.1.1
    have absent : NoInterp b := by
      apply (noInterp_iff opened).mp
      change c.view.interp = none
      simpa [tags] using dir.1.2
    have h := launch static opened kind absent
    obtain ⟨req,ver⟩ := Bool.and_eq_true_iff.mp symbols
    exact ⟨kind,absent,(versioned_iff tags versions).mp ver,
      rows.mp ((requests_iff h tags r.machine).mp req),
      ok ("constructors",c.startsAndStops) (by simp only [conditions,List.mem_cons,true_or,or_true]) rfl⟩
  · rintro ⟨kind,absent,count,info,ctors⟩
    exact checked (launch static opened kind absent) tags versions r.machine count (rows.mpr info) ctors

/-- Absence of PT_DYNAMIC forces the reader to have used the startup
branch. No separate existence, equality or emptiness premise on its bounds. -/
theorem delivers (static : c.options.static = true)
    (opened : File.open b c.places.startup = .ok c.file)
    (missing : c.view.segments.filter (·.kind == 2) = [])
    (kind : Relr.Elf.number b 16 2 = 2) (absent : NoInterp b)
    (count : c.places.count = 0) (placed : DriverCtorOrder.Arrays c)
    (info : c.places.startup.all (fun (a,z) => records b a z) = true) :
    Delivers Stage.tables c := by
  obtain ⟨tags,_⟩ := StaticNoDynamic.absent opened missing
  cases eq : c.places.startup with
  | none =>
    rw [eq] at opened
    change c.file.view.segments.filter (·.kind == 2) = [] at missing
    generalize c.file = f at opened missing
    unfold File.open at opened
    split at opened
    · rename_i v read
      cases opened
      obtain ⟨_,one,_⟩ := View.read_dynamic read
      change v.segments.filter (·.kind == 2) = [] at missing
      rw [one] at missing
      contradiction
    · contradiction
  | some pair =>
    obtain ⟨a,z⟩ := pair
    rw [eq] at info
    exact (tables_iff static opened eq).mpr
      ⟨kind,absent,count,info,DriverCtorOrder.constructors tags placed⟩

/-- Use the command and program from Ready itself, including the extra
sections allowed by the claim. No independent settings or launch witness. -/
theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (jobs : ∀ files args j, m.on files args → HandsFor m.invocation files args j →
      j.kind = .executable)
    (facts : ∀ files args p extra kept x t l b (f : File),
      Ready s m files args p extra kept x t l → s.write x t l = some b →
      File.open b (m.places t l).startup = .ok f →
      f.view.segments.filter (·.kind == 2) = [] ∧ Relr.Elf.number b 16 2 = 2 ∧ NoInterp b ∧
      (m.places t l).count = 0 ∧ DriverCtorOrder.Arrays ⟨p.grown extra,m.places t l,f⟩ ∧
      (m.places t l).startup.all (fun (a,z) => records b a z) = true) :
    Owes s m Stage.tables := by
  intro files args p extra kept x t l b f ready written _ opened
  obtain ⟨missing,kind,absent,count,placed,info⟩ := facts files args p extra kept x t l b f ready written opened
  obtain ⟨on_,asks,_⟩ := ready.chose.linked
  cases asks with
  | intro hands _ chosen _ _ =>
    exact delivers (program_static (p := p) (jobs files args _ on_ hands) chosen) opened missing kind absent count placed info

/-- Recover the resolver condition of StaticNoDynamicTables when the
startup application check also passes. Application supplies the type,
while the table owner supplies the zero symbol index. Neither check
alone establishes both, and delivers above needs no application premise. -/
theorem resolvers (static : c.options.static = true)
    (opened : File.open b c.places.startup = .ok c.file)
    (bounds : c.places.startup = some (a,z))
    (tables : Delivers Stage.tables c) (applied : c.applied = true) :
    StaticNoDynamic.Resolvers c := by
  obtain ⟨kind,absent,_,info,_⟩ := (tables_iff static opened bounds).mp tables
  have h := launch static opened kind absent
  rw [bounds] at opened
  have rows := (reads (c := c) opened).2.mpr info
  intro e mem
  refine ⟨?_,(rows e mem).2⟩
  have ne : c.view.entries ≠ [] := List.ne_nil_of_mem mem
  simp [Case.applied,bounds,h.unloaded,h.kind,ne,List.all_eq_true] at applied
  exact applied.2.2 e mem

#print axioms reads
#print axioms requests_iff
#print axioms aliases
#print axioms resolvers
#print axioms tables_iff
#print axioms delivers
#print axioms owes
end SystemLink.Meaning.DriverStaticTableJoin
