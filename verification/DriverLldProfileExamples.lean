import DriverLldProfileHands
import LinkShared

/-! Nonempty witnesses and controls for the raw driver boundary. -/
namespace LinkReference.DriverLldProfile
open CoreLink (Files Snapshot)
open LinkReference.Equivalence

private def disk : Files where
  read name := match name with
    | "a.o" => some LinkShared.first
    | "b.o" => some LinkShared.second
    | "rsp" => some "'a\\.o' b.o".toUTF8
    | _ => none

private def paths := ["a.o","b.o"]

set_option maxRecDepth 8192 in
private theorem regular : ∀ x ∈ paths, Regular disk x := by
  intro x hx
  simp only [paths,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.first,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,LinkShared.second,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem witness :
    HandsFor (.driver "bald") disk (args paths) (job paths) ∧
    HandsFor (.driver "ld.lld") disk (args paths) (job paths) ∧
    HandsFor (.driver "bald") disk ("--flavor" :: "ld.lld" :: args paths) (job paths) ∧
    HandsFor (.driver "ld.bfd") disk ("-flavor" :: "GNU" :: args paths) (job paths) := by
  have bare : Bare (args paths) := by constructor <;> decide
  exact ⟨(Launch.bald bare).hands regular,(Launch.lld bare).hands regular,
    (Launch.flavor (by decide) (by decide) (by decide +kernel)).hands regular,
    (Launch.flavor (by decide) (by decide) (by decide +kernel)).hands regular⟩

example : ¬ HandsFor (.driver "ld.bfd") disk (args paths) (job paths) :=
  bfd_excluded (bfd (ws := args paths) (by constructor <;> decide)) disk paths

example : ¬ HandsFor (.driver "bald") disk ("--flavor" :: "ld.bfd" :: args paths) (job paths) :=
  bfd_excluded (rest := args paths) (by rfl) disk paths

example (j : Command.Job) : ¬ HandsFor (.driver "bald") disk ["-flavor"] j :=
  refused (missing _ (by decide)) disk j

example (j : Command.Job) :
    ¬ HandsFor (.driver "bald") disk ("--flavor" :: "darwin" :: args paths) j :=
  refused (badFlavor _ _ (by decide) (by decide +kernel) _) disk j

-- The same response file distinguishes native GNU quoting from ELF quoting.
example : ((Invocation.driver "bald").expand ["@rsp"] : Snapshot _).run disk =
    .ok ["a\\.o","b.o"] := by
  rw [(Launch.bald (ws := ["@rsp"]) (by constructor <;> decide)).expand]
  kernel_rfl

example : ((Invocation.driver "ld.lld").expand ["@rsp"] : Snapshot _).run disk =
    .ok paths := by
  rw [(Launch.lld (ws := ["@rsp"]) (by constructor <;> decide)).expand]
  kernel_rfl

example : ((Invocation.driver "bald").expand ["--flavor","ld","@rsp"] : Snapshot _).run disk =
    .ok paths := by kernel_rfl

#print axioms bridge
#print axioms witness
#print axioms bfd_excluded
#print axioms refused
#print axioms missing
#print axioms badFlavor

end LinkReference.DriverLldProfile
