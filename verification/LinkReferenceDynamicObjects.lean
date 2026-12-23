import LinkReferenceDynamicRoutines
import LinkReferenceDynamicCommon
import LinkReferenceDynamicHandle
import LinkReferenceDynamicCopyAlias
import LinkReferenceDynamicTlsRelax

/-! The startup code of a program, and which symbols other files can see. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

/-- Optional runtime entry code precedes the packed .text inputs.
Keep its imported rows first so the entry call has a stable PLT index. -/
structure Startup where
  name : String := "_start"
  space : Nat := 0
  fixed : List Import := []
  functions : List Import := []
  -- A mixed link interleaves ordinary and TLS providers in the retained order.
  offers : Option (List Offer) := none
  -- Only direct inputs can supply executable copies, including a DSO
  -- with its own TLS template and ordinary object exports.
  copySources : Option (List Relr.Dynamic.Mixed.Image) := none
  addresses : List Import := []
  tls : Bool := false
  handle : Bool := false
  allowHost : Bool := false
  -- A collected link supplies its live names in relocation order.
  live : Option (List Name) := none
  -- A dead strong declaration in another file cannot strengthen a
  -- surviving weak reference with the same spelling.
  liveByFile : Option (List (List Name)) := none

def visible (s : Objects.Symbol) := s.other == 0 || s.other == 3

end LinkReference.Dynamic.Batch
