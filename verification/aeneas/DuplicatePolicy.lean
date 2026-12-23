import ArgsCommon

/-! Whether duplicate strong definitions are allowed, after any options that change it. -/
open Aeneas Aeneas.Std Result
namespace bald_args_common
set_option linter.unusedSimpArgs false

inductive Duplicates where
  /-- `--allow-multiple-definition` and its opposite -/
  | long (allow : Bool)
  /-- `-z muldefs` -/
  | muldefs

def Duplicates.apply (lld : Bool) (p : MultipleDefinitions) : Duplicates → Result MultipleDefinitions
  | .long allow => MultipleDefinitions.set_long_option allow p
  | .muldefs => MultipleDefinitions.allow_from_z p lld

def Duplicates.allows : Duplicates → Bool
  | .long allow => allow
  | .muldefs => true

private theorem test (p q : MultipleDefinitions) :
    core.cmp.PartialEq.ne.trait_default MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions p q =
      ok (!decide (p.read_discriminant = q.read_discriminant)) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions,
    MultipleDefinitions.Insts.CoreCmpPartialEqMultipleDefinitions.eq,Discriminant.read_discriminant]

/-- The last option decides, except that ELF LLD only looks for `-z muldefs` anywhere on the command line and
then for the last long option. -/
theorem history (lld : Bool) (options : List Duplicates) :
    (do let p ← options.foldlM (Duplicates.apply lld) .Reject; p.allowed) =
      ok (if lld then options.any (· matches .muldefs) || ((options.filter (!· matches .muldefs)).getLast?.map Duplicates.allows).getD false
        else (options.getLast?.map Duplicates.allows).getD false) := by
  let long := ((options.filter (!· matches .muldefs)).getLast?.map Duplicates.allows).getD false
  let last := (options.getLast?.map Duplicates.allows).getD false
  let state : MultipleDefinitions :=
    if lld then if options.any (· matches .muldefs) then .LldMuldefs else if long then .Allow else .Reject
    else if last then .Allow else .Reject
  have run : options.foldlM (Duplicates.apply lld) .Reject = ok state := by
    induction options using List.reverseRecOn with
    | nil => cases lld <;> rfl
    | append_singleton options o ih =>
      simp only [List.foldlM_append] at ih ⊢
      rw [ih]
      cases lld <;> rcases o with (_ | _) | _ <;>
        simp [state,long,last,Duplicates.apply,MultipleDefinitions.set_long_option,MultipleDefinitions.allow_from_z,test,
          Duplicates.allows,List.filter_append] <;>
        split_ifs <;> simp_all [MultipleDefinitions.read_discriminant]
  rw [run]
  simp only [bind_ok,bind_tc_ok,MultipleDefinitions.allowed,test,state,long,last]
  cases lld <;> split_ifs <;> simp_all [MultipleDefinitions.read_discriminant]

#print axioms history
end bald_args_common
