import ArgsPeCompat
import Straight

/-! `/thinlto-index-only[:LIST]` of lld-link: the last option with a value names the list, and an empty value clears it. -/
open Aeneas Aeneas.Std Result bald_args_pe_compat
namespace PeIndexList
variable {σ : Type} [Foreign σ]
set_option linter.unusedSimpArgs false

abbrev Path := List Std.U8

/-- The list that the options leave. -/
def listed (options : List (Option Path)) : Option Path :=
  match (options.filterMap id).getLast? with
  | some file => if file = [] then none else some file
  | none => none

def mode (list : Option Path) : bald_llvm_lto_types.index_only.IndexOnly :=
  match list with
  | none => .Index
  | some file => .List file

/-- After any number of options the link stops at the index, with that list. -/
theorem last_list (tuning : bald_llvm_lto_types.Tuning) (fresh : tuning.thin_lto = none) (options : List (Option Path)) (some_ : options ≠ []) :
    ∃ after thin, options.foldlM (fun t o => request_index o t) tuning = ok after ∧ after.thin_lto = some thin ∧
      thin.index_only = mode (listed options) := by
  have asks (t : bald_llvm_lto_types.Tuning) (o : Option Path) :
      ∃ thin, request_index o t = ok {t with thin_lto := some thin} ∧
        thin.index_only = match o with
          | none => match t.thin_lto with
            | none => .Index
            | some old => match old.index_only with | .Link => .Index | kept => kept
          | some file => if file = [] then .Index else .List file := by
    let fresh : bald_llvm_lto_types.ThinLto := ⟨.Link,false,none,none,none⟩
    have made : bald_llvm_lto_types.ThinLto.Insts.CoreDefaultDefault.default = ok fresh := by
      simp [bald_llvm_lto_types.ThinLto.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
        core.option.Option.Insts.CoreDefaultDefault.default,
        bald_llvm_lto_types.index_only.IndexOnly.Insts.CoreDefaultDefault.default,
        bald_llvm_lto_types.index_only.State.Insts.CoreDefaultDefault.default,fresh]
    have got : core.option.Option.get_or_insert_with (P.Insts.CoreOpsFunctionFnOnceTupleBox
        bald_llvm_lto_types.ThinLto.Insts.CoreDefaultDefault) t.thin_lto (Box.Insts.CoreDefaultDefault.default
        bald_llvm_lto_types.ThinLto.Insts.CoreDefaultDefault) = ok (t.thin_lto.getD fresh,some) := by
      cases t.thin_lto <;> simp [core.option.Option.get_or_insert_with,P.Insts.CoreOpsFunctionFnOnceTupleBox,
        P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,Box.Insts.CoreDefaultDefault.default,
        bald_llvm_lto_types.ThinLto.Insts.CoreDefaultDefault,made]
    have asked (i : bald_llvm_lto_types.index_only.IndexOnly) : bald_llvm_lto_types.index_only.IndexOnly.request i o =
        ok (match o with
          | none => match i with | .Link => .Index | kept => kept
          | some file => if file = [] then .Index else .List file) := by
      cases o with
      | none => cases i <;> simp [bald_llvm_lto_types.index_only.IndexOnly.request,bald_llvm_lto_types.index_only.IndexOnly.enabled]
      | some file => by_cases e : file = [] <;>
          simp [bald_llvm_lto_types.index_only.IndexOnly.request,std.path.Path.as_os_str,std.ffi.os_str.OsStr.is_empty,
            std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,e]
    refine ⟨{t.thin_lto.getD fresh with index_only := _},by
      unfold request_index; rw [got]; refine (bind_tc_ok _ _).trans ?_
      exact (Straight.pass (asked _) _).trans rfl,?_⟩
    cases o <;> cases t.thin_lto <;> rfl
  induction options using List.reverseRecOn with
  | nil => contradiction
  | append_singleton options o ih =>
    rw [List.foldlM_append]
    have now (t) : [o].foldlM (fun t o => request_index o t) t = request_index o t := by simp
    have grows : listed (options ++ [o]) = match o with | none => listed options | some file => if file = [] then none else some file := by
      cases o <;> simp [listed]
    by_cases first : options = []
    · subst first
      obtain ⟨thin,run,is⟩ := asks tuning o
      refine ⟨{tuning with thin_lto := some thin},thin,?_,rfl,?_⟩
      · refine (bind_tc_ok _ _).trans ?_
        rw [now,run]
      · rw [is,grows,fresh]
        cases o with
        | none => rfl
        | some file => by_cases e : file = [] <;> simp [e,mode]
    · obtain ⟨before,old,ran,had,is⟩ := ih first
      obtain ⟨thin,run,now_is⟩ := asks before o
      refine ⟨{before with thin_lto := some thin},thin,?_,rfl,?_⟩
      · rw [ran]
        refine (bind_tc_ok _ _).trans ?_
        rw [now,run]
      · rw [now_is,grows,had]
        cases o with
        | none => dsimp only; rw [is]; unfold mode; cases listed options <;> rfl
        | some file => by_cases e : file = [] <;> simp [e,mode]

/-- `/thinlto-index-only:list /thinlto-index-only` -/
theorem list_example (tuning : bald_llvm_lto_types.Tuning) : ∃ after thin,
    [some [108#u8,105#u8,115#u8,116#u8],none].foldlM (fun t o => request_index o t) {tuning with thin_lto := none} = ok after ∧
      after.thin_lto = some thin ∧ thin.index_only = .List [108#u8,105#u8,115#u8,116#u8] :=
  last_list _ rfl _ (by simp)

#print axioms last_list
#print axioms list_example
end PeIndexList
