import DriverJoinedLoads
import DriverLoadAlignWitness

/-! The two LOADs share a file page. Moving data back one virtual page
or increasing just its p_align leaves the static reader successful. -/
namespace DriverJoinedLoads.Examples
open LinkReference Relr.Elf Relr.Dynamic.Place SystemLink.Meaning SystemLink.Stages
open DriverLoadAlign.Witness (input)

private def groups : List Group :=
  [⟨.headers 176,5,[⟨8,16,6,false,false,false⟩]⟩,
   ⟨.after false 8,6,[⟨8,8,3,false,false,false⟩]⟩]

private def placedLoads : List Load :=
  [⟨0x400000,0,0x400000,5,184,184,[⟨0x4000b0,176,0x4000b0⟩]⟩,
   ⟨0x4010b8,184,0x4010b8,6,8,8,[⟨0x4010b8,184,0x4010b8⟩]⟩]

private def result : LayoutResult :=
  {DriverLoadAlign.Witness.layout with image := {DriverLoadAlign.Witness.layout.image with
    places := #[⟨0x4000b0,176,8⟩,⟨0x4010b8,184,8⟩]
    headers := [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,0x4010b8,8,8⟩,6,4096)]}}

private def cells (addr align : Nat) : List Cell :=
  elfHeader 0 0x4000b0 2 0 0 ++
    programCells 64 (.linear ⟨1,0,0x400000,184,184⟩ 5 4096) ++
    programCells 120 (.linear ⟨1,184,addr,8,8⟩ 6 align) ++
    [⟨176,8,0x050f0000003cb8⟩,⟨184,8,42⟩]

private def bytes (addr align : Nat) : ByteArray :=
  ⟨((cells addr align).flatMap fun c => digits c.width c.val).toArray⟩

private def succeeds (b : ByteArray) : Bool :=
  match File.open b (some (0,0)) with
  | .ok _ => true
  | .error _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

#guard Cell.pack 192 (cells 0x4010b8 4096) == some (bytes 0x4010b8 4096)

private theorem serves : result.Serves input := by
  unfold LayoutResult.Serves
  simp only [LayoutResult.conditions,LayoutRooms.parts,LayoutImage.parts,List.cons_append,
    List.nil_append,List.forall_mem_cons,List.not_mem_nil]
  repeat' apply And.intro
  all_goals first | decide +kernel | exact fun _ h => h.elim | skip
  all_goals
    first | unfold LayoutImage.separate | unfold LayoutImage.files
    rw [Bool.and_eq_true]
    constructor <;> apply LayoutImage.pairs_apart <;> decide +kernel

theorem multiLoad : ∃ f, File.open (bytes 0x4010b8 4096) (some (0,0)) = .ok f ∧
    f.view.access = result.image.headers ∧ f.view.segments.length = 2 ∧
    ∀ p w, (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = true := by
  obtain ⟨ok,fixed,rows⟩ : succeeds (bytes 0x4010b8 4096) = true ∧
      number (bytes 0x4010b8 4096) 16 2 = 2 ∧
      DriverLoadAlign.rows (bytes 0x4010b8 4096) = result.image.headers := by decide +kernel
  unfold succeeds at ok
  split at ok
  · rename_i f h
    have placed : loads 4096 ⟨0x400000,0⟩ groups = some placedLoads := by decide +kernel
    have written : Written (bytes 0x4010b8 4096) result.image placedLoads (fun _ => 4096) :=
      ⟨rows,rfl⟩
    have ordinary : DriverLoadPages.Ordinary true groups := by simp [DriverLoadPages.Ordinary,groups]
    have small : 0x400000 + (groups.map DriverLoadPages.cost).sum ≤ 2^47 := by decide +kernel
    refine ⟨f,h,(DriverLoadAlign.opened h).1.trans written.rows,?_,fun p w => ?_⟩
    · rw [(DriverLoadPages.opened h).1,DriverLoadPages.decoded,rows]
      rfl
    · have plain := ofOpen ordinary placed small h fixed written (by simp [result]) p w
      have packed := ofOpenPacked serves ordinary placed small h fixed written
        (p := p) (by simp [DriverLoadAlign.Packed,result]) w
      exact ⟨packed.1,plain.2⟩
  · exact Bool.noConfusion ok

-- Even an unchanged, accepted image cannot witness the opposite LOAD order.
theorem reversed (align : Load → Nat) :
    ¬ Written (bytes 0x4010b8 4096) result.image placedLoads.reverse align := by
  intro h
  have offset := congrArg (fun hs : List Header => hs.map (·.1.offset)) h.ordered
  change [0,184] = [184,0] at offset
  contradiction

private theorem control (b : ByteArray) (addr align : Nat) (step page : Bool)
    (ok : succeeds b = true)
    (fixed : number b 16 2 = 2)
    (written : DriverLoadAlign.rows b =
      [(⟨1,0,0x400000,184,184⟩,5,4096),(⟨1,184,addr,8,8⟩,6,align)])
    (check : (align % 4096 == 0 && 2^align.log2 == align && addr % align == 184 % align) = step)
    (bounds : (184 % 4096 == addr % 4096 && addr+8 ≤ 2^47 &&
      CoreLink.Layout.alignUp (0x400000+184) 4096 ≤ addr/4096*4096) = page) :
    ∃ f, File.open b (some (0,0)) = .ok f ∧
      ∀ p w, (Case.mk p w f).stepped = step ∧ (Case.mk p w f).pages = page := by
  unfold succeeds at ok
  split at ok
  · rename_i f h
    obtain ⟨access,kind⟩ := DriverLoadAlign.opened h
    refine ⟨f,h,fun p w => ⟨?_,?_⟩⟩
    · unfold Case.stepped Case.view
      rw [access,written,kind,fixed]
      simpa [show (4096 : Nat).log2 = 12 by decide] using check
    · unfold Case.pages Case.view
      rw [(DriverLoadPages.opened h).1,DriverLoadPages.decoded,written]
      rw [← bounds]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
      simp
  · exact Bool.noConfusion ok

-- Bundle the three reader premises so the kernel can share reductions of the same bytes.
theorem overAligned : ∃ f, File.open (bytes 0x4010b8 8192) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = false ∧ (Case.mk p w f).pages = true :=
  And.elim (And.elim (control (bytes 0x4010b8 8192) 0x4010b8 8192 false true))
    (by decide +kernel) (by decide) (by decide)

theorem sharedPage : ∃ f, File.open (bytes 0x4000b8 4096) (some (0,0)) = .ok f ∧
    ∀ p w, (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = false :=
  And.elim (And.elim (control (bytes 0x4000b8 4096) 0x4000b8 4096 true false))
    (by decide +kernel) (by decide) (by decide)

#print axioms reversed
#print axioms serves
#print axioms multiLoad
#print axioms control
#print axioms overAligned
#print axioms sharedPage
end DriverJoinedLoads.Examples
