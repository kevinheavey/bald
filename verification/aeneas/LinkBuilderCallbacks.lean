import LinkBuilderCallbackValues
import Control_bald_input_cache_patch

/-! Both cache policies, the comparison and table callbacks given to
inspect, and all six callbacks updating the ordinary hash fields. -/
namespace LinkPatch.Builder.Callbacks
open Mutation Control_bald_input_cache_patch

structure Closures where
  policy : Code
  aggregate : Code
  compare : Code
  table : Code
  sectionChanged : Code
  windowChanged : Code
  sectionOff : Code
  windowOff : Code
  sectionNote : Code
  windowNote : Code

def closures : Closures :=
  ⟨⟨fn_policy,data_fn_policy⟩,⟨fn_aggregate,data_fn_aggregate⟩,
   ⟨fn_compare,data_fn_compare⟩,⟨fn_table,data_fn_table⟩,
   ⟨fn_sectionChanged,data_fn_sectionChanged⟩,⟨fn_windowChanged,data_fn_windowChanged⟩,
   ⟨fn_sectionOff,data_fn_sectionOff⟩,⟨fn_windowOff,data_fn_windowOff⟩,
   ⟨fn_sectionNote,data_fn_sectionNote⟩,⟨fn_windowNote,data_fn_windowNote⟩⟩

def invoke (c : Code) (f a : V) (last : Nat) (result : V) (calls : List V := []) : Option Unit := do
  let done ← machine.path c {env := [("_1",f),("_2",a)]} 0 last .ret
  done.check [("_0",result)] calls

def tables (c : Code) : Option Unit := do
  let rel ← machine.path c {env := [("_1",.tables)]} 0 2 (branch "_3" 3 4)
  rel.check [("_3",.isRel)] [.target,.isRel]
  let rela ← machine.path c rel 3 3 (.jump 13)
  let a ← machine.path c rela 13 13 .ret
  a.check [("_0",.relas)] [.target,.isRel]
  let sym ← machine.path c rel 4 5 (branch "_9" 6 7)
  sym.check [("_9",.isSym)] [.target,.isRel,.isSym]
  let symbols ← machine.path c sym 6 6 (.jump 12)
  let b ← machine.path c symbols 12 13 .ret
  b.check [("_0",.symtab)] [.target,.isRel,.isSym]
  let eh ← machine.path c sym 7 8 (branch "_15" 9 10)
  let calls : List V := [.target,.isRel,.isSym,.isFrame]
  eh.check [("_15",.isFrame)] calls
  let frames ← machine.path c eh 9 9 (.jump 11)
  let d ← machine.path c frames 11 13 .ret
  d.check [("_0",.unwind)] calls
  let e ← machine.path c eh 10 13 .ret
  e.check [("_0",.ordinary)] calls

def ready (c : Closures) : Option Unit := do
  invoke c.policy .policy .index 3 .useOutput [.id,.check,.useOutput]
  invoke c.aggregate .aggregate .index 3 .useAggregate [.id,.check,.useAggregate]
  let compared ← machine.path c.compare {env := [("_1",.compare)]} 0 5 .ret
  compared.check [("_0",.answer)] [.view,.bytes,.atJob,.atCuts,.answer]
  tables c.table
  invoke c.sectionChanged .refresh .relative 1 .different [.oldRef]
  invoke c.windowChanged .refresh .relative 1 .differentWindow [.oldRef]
  invoke c.sectionOff .position .relative 0 .absolute
  invoke c.windowOff .position .relative 0 .absolute
  invoke c.sectionNote .save .offset 0 .secNote
  invoke c.windowNote .save .offset 0 .windowNote

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem decoded : ready closures = some () := by decide +kernel

end LinkPatch.Builder.Callbacks
#print axioms LinkPatch.Builder.Callbacks.decoded
