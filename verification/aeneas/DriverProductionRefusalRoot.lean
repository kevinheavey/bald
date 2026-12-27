import DriverProductionRefusal
import BaldStages

/-! The static driver's parsed objects and the diagnostic extraction use
different Rust type families. Compare observations by occurrence, never by
path. A caller supplies the full resolution and the foreign readers. -/
namespace LinkReference.Equivalence.DriverProductionRefusal
open Aeneas Aeneas.Std bald_undefined_diagnose
variable {α σ : Type} [SharedTypes.Foreign α] [Foreign σ] [Calls σ]

/-- Leave the root's raw inputs and all intermediate stage types alone. -/
def stages (i : Between) (α : Type) [SharedTypes.Foreign α] : Between :=
  { i with
    Settings := BaldStage.Settings
    Object := BaldStage.Parsed α
    Binding := BaldStage.Binding α
    Sections := BaldStage.Sections
    Addresses := BaldStage.Addresses }

variable {i : Between}

def program (x : LinkRoutes.Program (stages i α).types) : BaldStage.Program α :=
  ⟨x.settings,x.files,x.binding,x.live⟩

def fromRoot (pick : BaldStage.Program α → Option (Job σ)) : Read (stages i α) σ :=
  fun x => pick (program x)

def relocation (r : SharedTypes.bald_elf_abi.Rela) : bald_elf_abi.Rela :=
  ⟨r.r_offset,r.r_info,r.r_addend⟩

def symbol (s : SharedTypes.bald_elf_abi.Sym) : bald_elf_abi.Sym :=
  ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩

def header (s : SharedTypes.bald_elf_abi.Shdr) : bald_elf_abi.Shdr :=
  ⟨s.sh_name,s.sh_type,s.sh_flags,s.sh_addr,s.sh_offset,s.sh_size,s.sh_link,s.sh_info,
    s.sh_addralign,s.sh_entsize⟩

/-- A projection contract for the fields used below. In particular, the
ordered file-global rows and input symbols must describe the same slots.
Origin, storage and the resolver's handling of names are not reconstructed.
The root chooses how to read them and when to supply a job. -/
structure Projection (p : BaldStage.Program α) (j : Job σ) : Prop where
  gc : j.args.gc_sections = p.settings.gc
  fixed : j.args.pic = false
  exe : j.args.shared = false
  files : j.args.files.val.length = p.files.length
  slot : ∀ (k : Nat) o, j.args.files.val[k]? = some o →
    ∃ u, p.files[k]? = some u ∧ u.file.data = o.data ∧
      u.file.first_global = o.first_global ∧ u.file.symbols.val.map symbol = o.symbols.val ∧
      u.file.sections.val.map header = o.sections.val
  numbers : j.res.file_globals.val.map (fun row => row.val) = p.binding.files
  size : j.res.globals.val.length = p.binding.globals.length
  globals : ∀ (k : Nat) g, j.res.globals.val[k]? = some g →
    ∃ b, p.binding.globals[k]? = some b ∧ b.rank = g.rank ∧ b.strong = g.strong ∧
      b.visibility = g.visibility ∧ (b.def = .WeakUndef ↔ g.def = .WeakUndef)
  kept : ∀ (f : Nat) o (s : Nat) sh mask, j.args.files.val[f]? = some o → o.sections.val[s]? = some sh →
    sh.sh_type = 1#u32 → sh.sh_flags = 6#u64 → j.args.discarded.val[f]? = some (some mask) →
    mask.val[s]? = some false → p.live f s = true

variable {p : BaldStage.Program α} {j : Job σ}

/-- Evidence on the stage side for this very diagnostic site. The RELA
entry includes the addend and the full packed symbol and relocation code. -/
def AtSite (p : BaldStage.Program α) (h : Hit j) : Prop :=
  let f := h.ref.source.file
  let s := h.site.sec.val
  p.live f s = true ∧
  (∃ u, p.files[f]? = some u ∧ u.file.data = h.ref.source.obj.data ∧
    u.file.symbols.val[h.ref.source.index.val]?.map symbol = some h.ref.sym ∧
    u.file.sections.val[s]?.map header = some h.site.header ∧
    h.site.relocation ∈ (u.rows s).map relocation) ∧
  (∃ row, p.binding.files[f]? = some row ∧
    row[h.ref.source.index.val - h.ref.source.obj.first_global.val]? = some h.id) ∧
  (∃ b, p.binding.globals[(show Aeneas.Std.U32 from h.id).val]? = some b ∧
    b.def = .WeakUndef ∧ b.def ≠ .DeferredUndef ∧ b.rank.val = 0 ∧ 3 ≤ b.strong.val)

/-- Agreement on the decoded section is needed at just one occurrence. -/
def RowsAt (p : BaldStage.Program α) (h : Hit j) : Prop :=
  ∀ u, p.files[h.ref.source.file]? = some u →
    (u.rows h.site.sec.val).map relocation = h.rows h.ref.source.obj h.site.sec.val

theorem atSite (same : Projection p j) (h : Hit j) (rows : RowsAt p h) : AtSite p h := by
  obtain ⟨u,atFile,data,_,symbols,sections⟩ := same.slot _ _ h.ref.source.atFile
  obtain ⟨g,is,rank,weak,_,strong⟩ := h.nonDeferred
  obtain ⟨b,atGlobal,br,bs,_,bw⟩ := same.globals _ _ is
  refine ⟨same.kept _ _ _ _ _ h.ref.source.atFile h.site.atSection h.site.code h.site.flags
      h.site.atMask h.site.clear,
    ⟨u,atFile,data,?_,?_,?_⟩,⟨h.ref.source.row.val,?_,h.ref.source.maps⟩,
    ⟨b,atGlobal,bw.mpr weak,?_,?_,?_⟩⟩
  · rw [← List.getElem?_map,symbols,h.ref.source.atSymbol]
  · rw [← List.getElem?_map,sections,h.site.atSection]
  · rw [rows u atFile]
    exact h.site.recorded
  · rw [← same.numbers,List.getElem?_map,h.ref.source.atRow]
    rfl
  · rw [bw.mpr weak]; simp
  · rw [br,rank]; rfl
  · rw [bs]; exact strong

variable {c : LinkRoutes.Calls (stages i α).types} {x : LinkRoutes.Program (stages i α).types}
    {pick : BaldStage.Program α → Option (Job σ)} {fs : CoreLink.Files} {xs : List String}

/-- Selection is for the original calls. The installed guard consumes a
job from that program and propagates a Rust error through the driver. -/
theorem rootRefusal (sel : LinkRoutes.Stage.inputs c fs xs = some x)
    (found : pick (program x) = some j) (same : Projection (program x) j)
    (hit : Hit j) (rows : RowsAt (program x) hit) (ran : j.Returns) :
    let adapter := fromRoot (i := i) pick
    let calls := connect c adapter
    AtSite (program x) hit ∧
      (∃ e after back, j.call = Result.ok (.Err e,after,back) ∧ run c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven calls).link fs xs = none := by
  obtain ⟨⟨e,bad⟩,guard,link⟩ := reached (read := fromRoot pick) sel found hit ran
  obtain ⟨after,back,err⟩ := (rustError (c := c) (read := fromRoot pick) (x := x) found e).mp bad
  exact ⟨atSite same hit rows,⟨e,after,back,err,bad⟩,guard,link⟩

/-- Test the root binding itself. The explicit list of indices and tail
remain in the diagnostic resolution, outside BaldStage.Binding. -/
theorem rootPasses (found : pick (program x) = some j) (same : Projection (program x) j)
    (required : DriverPositiveDiag.EmptyRequired σ) (gnu : j.args.ld_lld = false)
    (empty : j.args.require_defined.val = [])
    (quiet : ∀ b ∈ (program x).binding.globals, b.rank = 0#u8 → b.def = .WeakUndef → b.strong = 0#u32)
    (valid : ∀ id ∈ j.res.undefined.val, (show Aeneas.Std.U32 from id).val < (program x).binding.globals.length) :
    let calls := connect c (fromRoot pick)
    calls.undefined x.settings x.files x.binding x.live = some () ∧
    (driven calls).scan x = LinkRoutes.Stage.slots calls x (LinkRoutes.Stage.last calls x) := by
  apply passes (connected c (fromRoot pick) x) found
  refine ⟨required,gnu,same.fixed,same.exe,empty,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro g mem
    obtain ⟨k,atIndex⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨b,atGlobal,rank,strong,_,weak⟩ := same.globals _ _ atIndex
    exact (DriverPositiveDiag.quiet_iff g).mpr fun zero w =>
      strong.symm.trans (quiet b (List.mem_of_getElem? atGlobal) (rank.trans zero) (weak.mpr w))
  · intro id mem
    exact decide_eq_true (by rw [same.size]; exact valid id mem)

#print axioms atSite
#print axioms rootRefusal
#print axioms rootPasses
end LinkReference.Equivalence.DriverProductionRefusal
