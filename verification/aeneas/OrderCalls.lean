import LayoutDefaultOrder
import OrderNotes
import RankNames

/-! `bald_layout_default_order::arrange` calls functions of four other crates, which have translations of their own.
This gives `arrange` those translations. Each translation has types of its own for the same Rust structures. -/
open Aeneas Aeneas.Std Result
namespace OrderCalls
open LoadStage

namespace Given
abbrev Section := bald_layout_default_order.bald_layout_merge_types.OutputSection
abbrev Id := bald_layout_default_order.bald_layout_merge_types.OutputSectionId
abbrev Rules := bald_layout_default_order.bald_layout_builtin_step.relro.RankRules
end Given

def taken (s : Given.Section) : Step.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def given (s : Step.Section) : Given.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def rules (r : Given.Rules) : bald_layout_builtin_step.relro.RankRules :=
  { lld := r.lld, now := r.now, scripted := r.scripted, ppc64 := r.ppc64, ppc32 := r.ppc32, aarch64 := r.aarch64 }

variable {σ : Type} [bald_layout_builtin_order.Foreign σ]

instance named : bald_layout_default_order.Foreign Unit where

/-- The shipped functions. -/
instance shipped : bald_layout_default_order.Calls Unit where
  function0 lld outs order insert machine :=
    bald_layout_builtin_order.sort lld (over (fun s => OrderStage.sorted (taken s)) outs) order insert machine
  function1 r n flags ty link := bald_layout_builtin_step.relro.linked_rank r n flags ty (rules link)
  function2 inst outs order shared inputs :=
    bald_layout_gnu_notes.place inst (over (fun s => OrderNotes.moved (OrderStage.sorted (taken s))) outs) order shared inputs
  function3 n flags ty := bald_layout_script_order.rank.section_rank n flags ty

end OrderCalls
