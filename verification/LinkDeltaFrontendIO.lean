import LinkDeltaFrontend
import LinkDeltaIO

namespace LinkDelta.Frontend

def materialize (prior : Option String) (cmd : Command) : IO ByteArray :=
  LinkDelta.materialize prior [] (fun s => repair s []) fresh cmd

end LinkDelta.Frontend
