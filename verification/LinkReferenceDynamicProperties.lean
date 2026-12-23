import LinkReferenceDynamicLayout
import LinkProperty

/-! Reuse the GNU x86-64 property merge for selected runtime inputs.
The loader consumes the property segment independently of the section
directory. Startup code without a note counts as an unmarked input. -/
namespace LinkReference.Dynamic.Properties
open LinkResolve

def stub (i : Nat) : Object := ⟨[],[],[],some i,[],[],[],[],{}⟩

def inputs (os : List Object) (startup : Bool) : Input :=
  ⟨if startup then stub os.length :: os else os,[],.gnu⟩

def merge (os : List Object) (startup : Bool) := LinkProperty.merged (inputs os startup)

end LinkReference.Dynamic.Properties
