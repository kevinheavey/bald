import LinkReferenceDynamicProvider
import LinkReferenceDynamic

/-! The decoded relocations of a file with variable-sized rows. -/
namespace LinkReference.Dynamic.Resolver
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.PltX86 (disp fits)

def Records (o : Mixed.Image) := (Runtime.records o).toOption.getD []

end LinkReference.Dynamic.Resolver
