import DriverPcContentsSections
import DriverProtectPair
import DriverFeaturePairExample
import DriverNoGotAlias
import DriverNoRoutines
import ShortWholeProofs

/-! The contents stream for the direct GNU pair, on the writer's opened
image. No reference layout, finish operation or whole-file verdict. -/
open Aeneas Aeneas.Std SystemLink SystemLink.Meaning FieldsWritten
open LinkReference.Equivalence DriverPositiveExample
open DriverFieldTransfer.Controls
namespace DriverPcContents
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {w : SystemLink.Meaning.Places} {f : File} {s d e : Nat}

theorem sections (h : Image w f s d e) (copy : Stored (audit w f) s resultBytes)
    (quiet : f.view.writes f.bytes = [])
    (lock : ∀ a n, f.view.allows 5 a n = true → (audit w f).writable a n = false) :
    (audit w f).sections = true := by
  obtain ⟨left,right⟩ := executable h copy quiet lock
  apply List.all_eq_true.mpr
  rintro ⟨i,a⟩ here
  obtain ⟨lt,key⟩ := Short.mem_present.mp here
  change i < 6 at lt
  simp only [Bool.or_eq_true]
  right
  interval_cases i
  · have eq : s = a := Option.some.inj (h.left.symm.trans key)
    exact eq ▸ left
  · have eq : d = a := Option.some.inj (h.dataA.symm.trans key)
    subst a
    apply singleton h.first quiet (lock _ _)
    rw [dataAt]
    decide_cbv
  · unfold Case.holds
    rw [dataAt]
    simp [show (PC.case.data 2).size = 0 by kernel_rfl,
      show (PC.case.data 2).align = 1 by kernel_rfl,Nat.mod_one]
  · have eq : s+8 = a := Option.some.inj (h.right.symm.trans key)
    rw [← eq]
    exact right
  · have eq : e = a := Option.some.inj (h.dataB.symm.trans key)
    subst a
    apply singleton h.second quiet (lock _ _)
    rw [dataAt]
    decide_cbv
  · unfold Case.holds
    rw [dataAt]
    simp [show (PC.case.data 5).size = 0 by kernel_rfl,
      show (PC.case.data 5).align = 1 by kernel_rfl,Nat.mod_one]

structure Headers (w : SystemLink.Meaning.Places) (f : File) (b : ByteArray) (a : Nat) : Prop where
  read : File.open b w.startup = .ok f
  startup : w.startup = some (a,a)
  fixed : f.view.kind = 2
  bare : f.view.interp = none
  wx : DriverProtectPair.wx (DriverLoadAlign.rows b) = true
  noRelro : ∀ r ∈ DriverLoadAlign.rows b, r.1.kind ≠ 0x6474e552
  property : DriverFeaturePair.NoProperty b
  edges : w.edge.toList = []

variable {b : ByteArray} {a : Nat}

set_option cbv.maxSteps 100000000 in
private theorem selected :
    DriverNoRoutines.inputs PC.case.program = true ∧
    DriverNoSlotPC.covers PC.case.program (fun _ => true) = true ∧
    PC.case.options.kind = .exec ∧ PC.case.options.protect = false := by
  decide_cbv

/-- All seven checks use the same view. Empty startup eliminates both
loader writes and resolver rows, and W^X excludes writable text. -/
theorem contents (headers : Headers w f b a) (image : Image w f s d e)
    (copy : Stored (audit w f) s resultBytes) :
    DriverOwesJoin.Contents ⟨PC.program.grown [],w,f⟩ := by
  have program := congrArg Case.program PC.case_is
  change PC.program.grown [] = PC.case.program at program
  rw [program]
  let c := audit w f
  have read := headers.read
  rw [headers.startup] at read
  have quiet := (DriverNoChangeBytes.reader read).2.2.1
  have entries : c.view.entries = [] := (StaticNoDynamic.startup read).2.2.2 rfl
  obtain ⟨absent,direct,exec,soft⟩ := selected
  refine DriverNoGotAlias.contents (c := c) headers.read headers.startup
    (DriverNoGotAlias.ofCovers (kept := fun _ => true) direct (fun _ _ => rfl))
    (sections image copy quiet (fun _ _ => DriverProtectPair.locked (c := c) headers.read headers.wx))
    (DriverNoRoutines.routines absent (by change w.startup.isSome = true; rw [headers.startup]; rfl))
    ?_ ?_ ?_ (DriverProtectPair.startup (c := c) headers.read headers.startup exec
      headers.fixed headers.bare soft headers.noRelro).1
  · unfold Case.edges
    rw [show c.places.edge.toList = [] from headers.edges]
    rfl
  · change (Case.mk PC.case.program w f).featured = true
    rw [← program]
    exact (DriverFeaturePair.featured_iff headers.read headers.property PC.program []
      DriverFeaturePair.plain).mpr DriverFeaturePair.unforced
  · unfold Case.resolvers
    rw [entries]
    rfl

open bald_output_apply_x86_64_section Aeneas.Std.Result in
/-- Consume the actual successful row and its mapped share. The address
of the caller is the job address, and symbol 2 supplies the second base. -/
theorem written {σ L : Type} [Foreign σ] [ForeignCalls σ]
    {S : bald_output_apply_x86_64_section.Section (σ := σ)} {look : Lookups L} {l : L}
    {target : Std.U64} {M I : Bool} {u : Slice Std.U8}
    (headers : Headers w f b a) (image : Image w f S.job.addr.val d e)
    (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S 2#u32 target)
    (whole : S.base = 0#usize) (next : target.val = S.job.addr.val + 8)
    (ran : row.Section.row M false I look S l false src record = ok (.Ok false,l,false,u))
    (stored : Stored (audit w f) S.job.addr.val u.val) :
    DriverOwesJoin.Contents ⟨PC.program.grown [],w,f⟩ ∧
    Delivers .contents ⟨PC.program.grown [],w,f⟩ := by
  rw [share settled ordinary whole next ran] at stored
  have ok := contents headers image stored
  exact ⟨ok,ok.delivers headers.read headers.startup⟩

#print axioms sections
#print axioms contents
#print axioms written
end
end DriverPcContents
