import LinkStaticVersion

/-! GNU ld preserves the original spellings. LLD may publish several
static versions under the same bare name. Use their addresses, types,
sizes and visibility to account for the entire multiset. -/
namespace LinkReference.StaticVersion
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

abbrev Rows := Name → List Symbol

def candidates (find : Resolve) (rows : Rows) (name : Name) : List Symbol := Id.run do
  let exact := rows name
  if !exact.isEmpty || !name.contains 64 then return exact
  let some base := bare name | return []
  if (find (key base)).isSome then return []
  return (rows base).filter (·.binding != 0)

def present (j : Job) := j.parts.any fun p =>
  p.labels.any fun s => s.binding != 0 && s.name.contains 64

def checkRows (j : Job) (l : Layout) (out : FileInfo) (rows : Rows)
    (kept : Part → Symbol → Bool) : ResultOf Unit := do
  let requested := j.parts.flatMap fun p => p.labels.filterMap fun s => do
    guard (s.binding != 0 && s.name.contains 64 && kept p s)
    let base ← bare s.name
    return (base,s.name,(atId l p.block.id).address+s.value,s.info,s.size,j.other s.name s.info)
  let missing := requested.filter fun x => (rows x.2.1).isEmpty
  for base in (missing.map Prod.fst).eraseDups do
    let wanted := (missing.filter fun x => x.1 == base).map fun x => x.2.2
    let found := (rows base).filterMap fun s =>
      if s.binding != 0 && 0 < s.sect && s.sect < out.sections.size then
        some (s.value,s.info,s.size,s.other)
      else none
    need (wanted.isPerm found) "missing or mismatched static symbol version"
    need (out.symbols.all fun s => s.binding == 0 || bare s.name != some base ||
      requested.any fun x => x.2.1 == s.name) "unmatched static symbol version"

end LinkReference.StaticVersion
