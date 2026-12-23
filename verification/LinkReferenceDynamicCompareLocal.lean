import LinkReferenceDynamic

/-! A local displacement may also change when a dynamic caller is
relinked. Locate the destination using the caller itself, its dynamic
symbol table or a RELATIVE pointer in a named object. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic

abbrev Fetch := Nat → Nat → Except String (List Nat)

end LinkReference.Dynamic.Compare
