import LinkReferenceDynamicLayout
import LinkProperty

/-! Reuse the GNU x86-64 property merge for selected runtime inputs.
The loader consumes the property segment independently of the section
directory. A synthesized entry stub is an unmarked code contribution. -/
namespace LinkReference.Dynamic.Properties
open LinkResolve

def stub (i : Nat) : Object := ⟨[],[],[],some i,[],[],[],[],{}⟩

def inputs (os : List Object) (startup : Bool) : Input :=
  ⟨if startup then stub os.length :: os else os,[],.gnu⟩

def merge (os : List Object) (startup : Bool) := LinkProperty.merged (inputs os startup)

def chunks (rows : LinkProperty.Rows) : List Chunk :=
  if rows.isEmpty then [] else
    [⟨".note.gnu.property",7,2,8,0,"",0,literalCells 0 (LinkProperty.encode rows)⟩]

end LinkReference.Dynamic.Properties
