import DriverRawGroupsParser
import DriverRawGroupsProjection
import DriverReadIdentity

/-! Project a successful direct GNU read to the stage fields used by
resolution. The disk theorem assumes the actual extraction order and the
parser-to-stage field copies. It does not require a successful link. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverRawGroups
open LinkReference.Equivalence.DriverGnuDomain
open Relr.Elf.Objects (readInfoAs)
variable {τ : Type} [bald_output_apply_types.Foreign τ]

theorem copied {u : BaldStage.Parsed τ} {a} (h : ResultFields (σ := Sample.World) a)
    (copy : DriverReadIdentity.Copies a u) : Guards u := by
  refine ⟨?_,by rw [copy.groups,h.groups,List.map_nil],copy.order.trans h.order,
    copy.offsets.trans h.offsets⟩
  rw [copy.tables.sections]
  intro x mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  exact h.sections y hy

theorem direct {look b} {u : BaldStage.Parsed τ} (reg : regular b = true)
    (call : DriverReadIdentity.Direct look b u) : Guards u := by
  obtain ⟨_,_,_,_,_,_,_,rfl,run,gnu,_,_,_,copy,_⟩ := call
  exact copied (parsed Sample.layouts reg gnu run) copy

variable {s : BaldStage.Stages τ}

/-- With a successful reference read, recover the indexed rows from the
translated group reader as well as the stronger physical header facts. -/
theorem decoded (wide : System.Platform.numBits = 64)
    (calls : ∀ b u, s.parse b = some u → DriverReadIdentity.Direct s.look b.1 u)
    {b u f} (reg : regular b.1 = true) (run : s.parse b = some u)
    (read : readInfoAs 8 1 b.1 = .ok f) :
    Guards u ∧ BaldStage.ReadsTables u b.1 f ∧ BaldStage.Indexed s.look u b.1 f ∧
      ∀ x ∈ f.sections.toList, x.kind ≠ 17 ∧ x.flags.testBit 31 = false := by
  have small : b.1.size < 2^32 := by
    simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at reg
    exact lt_of_le_of_lt reg.2.1 (by decide)
  have guards := direct reg (calls _ _ run)
  have reads : BaldStage.ReadsTables u b.1 f := by
    obtain ⟨_,_,_,_,_,_,_,eq,parse,gnu,_,_,_,copy,_⟩ := calls _ _ run
    rw [eq] at read ⊢
    exact object_file_reads Sample.layouts gnu parse copy.tables read
  exact ⟨guards,reads,DriverReadIdentity.parse_indexed wide s calls _ _ _ small run read,
    guards.reference reads⟩

open bald_output_apply_types.bald_input_origin (Origin)

/-- Direct occurrences, including repeated paths. The count bound comes
from the command and the two list traversals. -/
theorem inputs {disk strip paths} {raw : List (ByteArray × Origin)} {us}
    (domain : Domain disk (argv strip paths))
    (extracted : List.Forall₂ (fun p b => disk.read p = some b.1) paths raw)
    (calls : ∀ b u, s.parse b = some u → DriverReadIdentity.Direct s.look b.1 u)
    (run : raw.mapM s.parse = some us) : Batch us := by
  obtain ⟨other,ps,eq,_,few,files⟩ := domain
  have same : paths = ps := by
    cases strip <;> cases other <;> simp [argv] at eq <;> exact eq
  subst ps
  have regulars : ∀ b ∈ raw, regular b.1 = true := by
    intro b mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    have left : i < paths.length := by rwa [extracted.length_eq]
    have at_ := (List.forall₂_iff_get.mp extracted).2 i left lt
    simp only [List.get_eq_getElem] at at_
    obtain ⟨_,_,read,reg⟩ := (files _ (List.getElem_mem left)).read
    rwa [Option.some.inj (read.symm.trans at_)] at reg
  have all : List.Forall₂ (fun _ u => Guards u) raw us := by
    clear extracted
    induction raw generalizing us with
    | nil => cases run; exact .nil
    | cons b bs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at run
      obtain ⟨u,head,vs,tail,rfl⟩ := run
      exact .cons (direct (regulars b List.mem_cons_self) (calls _ _ head))
        (ih tail fun x hx => regulars x (List.mem_cons_of_mem _ hx))
  refine ⟨by rw [← all.length_eq,← extracted.length_eq,U32.max_eq]; omega,?_⟩
  intro u mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  exact (List.forall₂_iff_get.mp all).2 i (by rwa [all.length_eq]) lt

#print axioms copied
#print axioms direct
#print axioms decoded
#print axioms inputs
end bald_input_parse.DriverRawGroups
