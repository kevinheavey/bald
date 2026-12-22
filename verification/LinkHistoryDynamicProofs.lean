import Lean
import LinkHistoryDynamicExit
import LinkHistoryStartupDriver

namespace LinkHistoryDynamic

#guard (keyOf "lib3.so").toOption == some 3
#guard (keyOf "lib03.so").toOption.isNone
#guard (keyOf "lib0.so").toOption.isNone
#guard (keyOf "foo1.so").toOption.isNone
#guard (Invocation.request ⟨["--incremental"],fun _ => none,[]⟩).toOption.isNone
#guard decide (¬Current ⟨fun _ => none,fun _ => none⟩ ⟨[],fun _ => none,[]⟩
  {dst := 0,soname := [], inputs := [],runtime := [8]})
#guard decide (¬Current ⟨fun _ => none,fun _ => some "A".toUTF8⟩ ⟨[],fun _ => some "B".toUTF8,[]⟩
  {dst := 0,soname := [], inputs := [.library 1 true]})

run_cmd do
  for name in [``Agreement.bindings,``Agreement.advertised,``Agreement.functions,``Agreement.exits,
      ``Agreement.scalars,``Agreement.reading,``Read.Observation.each,``fast_read,
      ``Agreement.written,``Mutation.visible,``Mutation.state,``fast_writes,
      ``Agreement.nested,``Relay.Routes.atOperand,``Relay.Path.reaches,``Relay.Path.wrappers,``Relay.Agreement.samePath,
      ``Agreement.pointers,``LinkReference.Dynamic.Compare.Pointers.samePointers,
      ``Publication.dispatch,``Publication.repaired,``Publication.both,``providers,
      ``every_edit,``Captured.input,``every_record,``fast_publication,``fast_exit,``fast_nested] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkHistoryDynamic
