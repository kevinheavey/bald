import LinkDeltaDynamic
import LinkDeltaIO

/-! The CLI performs the same input preparation for both commands.
Read the predecessor only for --repair. The caller uses writeNew to
publish after the selected writer and current loader checks succeed. -/
namespace LinkDelta.Dynamic

def materialize (prior : Option String) (t : Target) : IO ByteArray :=
  LinkDelta.materialize prior () repairTarget Target.fresh t

end LinkDelta.Dynamic
