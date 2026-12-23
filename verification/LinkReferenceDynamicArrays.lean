import LinkReferenceDynamicInput
import LinkArrayOrder

/-! The names of the callback arrays. -/
namespace LinkReference.Dynamic.Callbacks
open LinkArrays

def label : Family → String
  | .preinit => ".preinit_array"
  | .init => ".init_array"
  | .fini => ".fini_array"

end LinkReference.Dynamic.Callbacks
