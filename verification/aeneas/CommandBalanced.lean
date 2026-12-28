import Args

/-! The default order and the effect of requesting verbose compression ordering. -/
open Aeneas Aeneas.Std Result bald_args
namespace CommandBalanced
variable {σ : Type} [Foreign σ]

theorem no_sections : ∃ order : bald_balanced_order_types.BalancedOrder,
    bald_balanced_order_types.BalancedOrder.Insts.CoreDefaultDefault.default = ok order ∧
    order.sections.val = [] := by
  simp [bald_balanced_order_types.BalancedOrder.Insts.CoreDefaultDefault.default,
    bald_balanced_order_types.Compression.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default]

theorem verbose_preserves_sections (input : bald_args_state.InputState) (common : bald_args_state.CommonState)
    (layout : bald_args_state.ElfLayoutState) (link : bald_args_state.ElfLinkState)
    (optimization : bald_args_state.OptimizationState) :
    bald_args_tables.hint.Hint.set .VerboseOrder input common layout link optimization =
      ok (input,common,layout,link,{optimization with args := {optimization.args with
        balanced_order := {optimization.args.balanced_order with verbose := true}}}) := by
  rfl

#print axioms no_sections
#print axioms verbose_preserves_sections
end CommandBalanced
