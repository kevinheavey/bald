import DriverPostPolicyCaller

/-! Start at the successful resolution branch. The table projection
moves out of _604 into _602 (unchecked _603 into _601) and is shared with materialize_for_link.
Keep the ordered tuple writes between these two observations. -/
namespace DriverPostPolicy
open Aeneas.Control Aeneas.Control.Data
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The overflow check at bb103 adds a temporary before resolution.
Use the shift operation to distinguish the two extracted numberings.
Every subsequent source and destination is checked with that offset. -/
def slot (n : Nat) : String :=
  match at? Control_bald_elf_finish.data_fn_finish 103 "_228" with
  | some (.binary (.shl .panic) _ _) => "_" ++ toString n
  | some (.binary (.shl .wrap) _ _) => "_" ++ toString (n-1)
  | _ => ""

def validationSite : List Write :=
  [move (slot 818) ("(" ++ slot 605 ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0"),
   move (slot 604) (slot 818), move (slot 601) (slot 604 ++ ".discarded"), move (slot 602) (slot 604 ++ ".resolution"),
   move (slot 603) (slot 604 ++ ".pre_core"), put (slot 821) "&(*_153)", put (slot 823) ("&" ++ slot 602),
   put (slot 822) ("&(*" ++ slot 823 ++ ")"), put (slot 827) ("&" ++ slot 544), put (slot 826) ("&(*" ++ slot 827 ++ ")"), deref (slot 825) (slot 826),
   borrow (slot 824) (slot 825), copy (slot 828) (slot 559),
   call (slot 820) "bald_elf_partial_policy::validate" [(slot 821),(slot 822),(slot 824),(slot 828)],
   branch (slot 819) (slot 820), copy (slot 831) ("(" ++ slot 819 ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0"),
   put (slot 833) "&(*(*_153).common).dependency_file", call (slot 832) (opt "is_some") [(slot 833)]]

theorem validation : caller 12 436 [continued (slot 605), continued (slot 819), bit (slot 832) false] =
    some (validationSite, some 451) := by kernel_rfl

theorem gnuDependency : caller 12 436 [continued (slot 605), continued (slot 819), bit (slot 832) true,
    bit (slot 834) false] = some (validationSite ++ [copy (slot 834) "(*(*_153).elf).linking.ld_lld" .bool],
      some 451) := by kernel_rfl

def assignments : List Write :=
  [move (slot 840) "_17", move (slot 841) "_18",
   ⟨(slot 839), .construct "()<alloc::vec::Vec<&'11140 [u8]>, alloc::vec::Vec<&'11141 [u8]>>"
     none [mov (slot 840),mov (slot 841)]⟩,
   move (slot 837) (slot 839 ++ ".0"), move (slot 838) (slot 839 ++ ".1"), move (slot 842) (slot 837),
   move (slot 602 ++ ".lazy_definitions") (slot 842), move (slot 843) (slot 838), move (slot 602 ++ ".lazy_default_versions") (slot 843)]

theorem stores : caller 9 451 [] = some (assignments, some 460) := by kernel_rfl

def handoff : List Write :=
  [put (slot 845) "&two-phase-mut _12", put (slot 846) "&(*_1)", put (slot 849) "&(*_2)",
   call (slot 848) "bald_input_load::{bald_input_load::InputContext<'a>}::storage" [(slot 849)],
   put (slot 847) ("&(*" ++ slot 848 ++ ")"), put (slot 853) "&_27", put (slot 852) ("&(*" ++ slot 853 ++ ")"), deref (slot 851) (slot 852),
   borrow (slot 850) (slot 851), put (slot 857) "&_24", put (slot 856) ("&(*" ++ slot 857 ++ ")"), deref (slot 855) (slot 856),
   borrow (slot 854) (slot 855), put (slot 859) ("&" ++ slot 602), put (slot 858) ("&(*" ++ slot 859 ++ ")"),
   call (slot 844) "bald_symbol_insertion_names::deferred::{bald_symbol_insertion_names::Insertions<'a>}::materialize_for_link"
     [(slot 845),(slot 846),(slot 847),(slot 850),(slot 854),(slot 858)]]

theorem shared : caller 4 460 [] = some (handoff, some 464) := by kernel_rfl

#print axioms validation
#print axioms gnuDependency
#print axioms stores
#print axioms shared
end DriverPostPolicy
