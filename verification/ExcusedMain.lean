import ExcusedLinks

/-! Print for which reasons the claim lets Bald refuse a link, without the damaged objects. The arguments are those of a linker. -/
namespace LinkReference.Equivalence
open Command SystemLink SystemLink.Meaning

def reasons (p : Selection) : List String :=
  let uses := fun (f : Atom → SystemLink.Reloc → Bool) => p.atoms.any fun a => a.data.relocs.any (f a)
  let ds := Stages.described p (fun _ => true)
  (if uses (narrowUse p) then ["narrow"] else []) ++
  (if 2^30 ≤ (p.atoms.toList.map fun a => a.data.size * (if Case.mergeable a.data then a.data.align else 1) + a.data.align).sum then ["large"] else []) ++
  (if p.atoms.any (openEnd p) then ["mergeable"] else []) ++ (if uses (outsideUse p) then ["outside"] else []) ++
  (if p.link.source.files.any fun f => match Relr.Elf.Objects.readInfoAs 8 1 f.bytes with | .ok b => strayFile f.bytes b | .error _ => false then ["stray"] else []) ++
  (if 2^31 ≤ p.atoms.size + (p.atoms.toList.map (·.data.relocs.size)).sum + p.link.source.globals.size then ["many"] else []) ++
  (if 2^63 ≤ (p.link.source.libraries.toList.map fun l => (l.symbols.toList.map fun s => s.size+s.align).sum).sum then ["copies"] else []) ++
  (match ds with | .ok ds => if p.options.frameHeader && !Stages.separate ds then ["twice"] else [] | .error _ => [])

end LinkReference.Equivalence

open LinkReference LinkReference.Equivalence in
def main (args : List String) : IO UInt32 := do
  try
    let state ← Command.interpret args
    let p : SystemLink.Meaning.Selection ← System.program state.job
    IO.println (" ".intercalate (reasons p))
    return 0
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
