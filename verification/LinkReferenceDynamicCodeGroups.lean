import LinkReferenceDynamicExceptionInput
import LinkReferenceDynamicVtables

/-! C++ inline functions and Clang's termination helper can own their
own COMDAT groups. A grouped LSDA and the FDE selecting it must have
exactly the same lifetime as the code. -/
namespace LinkReference.Dynamic.Exceptions.CodeGroups
open LinkObjects Relr.Elf Relr.Elf.Objects LinkResolve

/-- GCC puts the deleting destructor in a second text section of
the same D5 group as the aliased complete and base destructors.
Require all three names to belong to that exact group signature. -/
def destructorPair (signature : Name) (aliases deleting : List Name) : Bool :=
  let stem := signature.take (signature.length-4)
  let base := stem ++ ascii "D2Ev"
  let whole := stem ++ ascii "D1Ev"
  (ascii "_ZN").isPrefixOf stem &&
    (Rtti.Mangled.full .name {rest := stem.drop 2 ++ ascii "E"}).isSome &&
    signature == stem ++ ascii "D5Ev" &&
    (aliases == [base,whole] || aliases == [whole,base]) &&
    deleting == [stem ++ ascii "D0Ev"]

def connected (groups : List Group) (r : Record) :=
  groups.all fun g => g.sections.contains r.frame.code == g.sections.contains r.table

def frames (lost : List Nat) (rs : List Frames.Record) := rs.filter fun r => !lost.contains r.code

def exceptional (lost : List Nat) (rs : List Record) := rs.filter fun r => !lost.contains r.frame.code

end LinkReference.Dynamic.Exceptions.CodeGroups
