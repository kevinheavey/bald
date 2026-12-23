import LinkReferenceArch
import LinkReferenceSequence

/-! Select target objects using the same physical archive slots and
ordered search boundaries as the x86-64 reference. -/
namespace LinkReference.Arch
open LinkObjects LinkResolve Relr.Elf

/-- A probe chooses a decoder only. The decoder independently checks every
member, including members that the lazy search does not extract. -/
private def firstMember : Archive → ResultOf (Option ByteArray)
  | .regular b => do
    let (names,pos) ← Ar.memberStart b (← Thin.firstMember b)
    if pos == b.size then return none
    let (data,_,_) ← Ar.headerAt b pos (.member names)
    return some data
  | .bsd b => do
    let d ← Bsd.directory b true
    if d.start == b.size then return none
    return some (← Bsd.header b d.start).data
  | .thin b fs => do
    let d ← Thin.directory b true
    if d.start == b.size then return none
    return some (← Thin.fetch fs (← Thin.header b d.names d.start))

def firstObject (stages : List Sequence.Stage) : Option ByteArray :=
  let probe := fun a => (firstMember a).toOption.getD none
  stages.findSome? fun
    | .required inputs => inputs.findSome? fun
      | .object b => some b
      | .archive a => probe a
    | .group libs => libs.findSome? probe
    | .mixed items => (Sequence.inputs items).findSome? fun
      | .object b => some b
      | .archive a => probe a

@[macro_inline] def reader (arch : Backend) (opt : LinkOptions) : Ar.Reader :=
  let rs := Packing.ScriptLayout.rules opt
  fun idx b _ => Prod.fst <$> readObject arch rs idx b

def search (arch : Backend) (opt : LinkOptions) (reg : List ByteArray)
    (archives : List Archive) (pick : Sequence.Pick α) : ResultOf α := do
  let files ← archiveGroup reg.length archives .reference (reader arch opt)
  let units ← (reg ++ files).indexed.mapM fun (idx,b) => reader arch opt idx b .reference
  let (i,_,_) ← assemble reg.length opt .reference units
  let input := Got.supply i
  pick files ((select input).drop input.regular.length)

def advance (arch : Backend) (opt : LinkOptions) (reg : List ByteArray)
    (archives : List Archive) : ResultOf (List ByteArray) :=
  search arch opt reg archives fun files picked => do
    let added ← picked.mapM (Sequence.member reg.length files)
    return reg ++ added

/-- Close even the last group before relocation, so the relaxation pass
can renumber symbols in every selected object in extraction order. -/
def lower (arch : Backend) (opt : LinkOptions) (reg : List ByteArray) :
    List Sequence.Stage → ResultOf (List ByteArray)
  | [] => pure reg
  | .required xs :: rest => do
    let more ← Whole.expand reg.length xs .reference (reader arch opt)
    lower arch opt (reg ++ more) rest
  | .mixed items :: rest => do
    let more ← Sequence.mixed opt reg items .reference (reader arch opt) Got.supply (Sequence.additions reg.length)
    lower arch opt (reg ++ more) rest
  | .group libs :: rest => do
    lower arch opt (← advance arch opt reg libs) rest

end LinkReference.Arch
