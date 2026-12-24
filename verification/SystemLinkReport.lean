import SystemLinkImage

/-! Reports about a finished layout, in the words of GNU ld or LLD: what --gc-sections removes, and how full the
regions of MEMORY are. -/
namespace SystemLink

/-- Sections that --gc-sections removes. GNU ld leaves out empty ones. -/
def removed (lld : Bool) (x : Image) : List String :=
  let r := x.plan.link.source
  let kept := Std.HashSet.ofList (x.plan.atoms.toList.map fun a => (a.file,a.data.index))
  r.files.toList.zipIdx.flatMap fun (f,i) =>
    let gone := f.sections.toList.filter fun c =>
      Live.candidate r i c.index && !kept.contains (i,c.index) && (lld || c.size != 0)
    gone.map fun c => if lld then s!"removing unused section {f.path}:({c.name})" else s!"removing unused section '{c.name}' in file '{f.path}'"

private def padded (width : Nat) (s : String) (c : Char := ' ') : String := "".pushn c (width-s.length) ++ s

/-- A size in the largest unit that divides it. -/
def quantity (n : Nat) : String :=
  let (n,unit) := if n == 0 then (n," B") else if n % 2^30 == 0 then (n/2^30," GB") else if n % 2^20 == 0 then (n/2^20," MB") else
    if n % 2^10 == 0 then (n/2^10," KB") else (n," B")
  padded 13 (toString n ++ unit)

/-- The table of --print-memory-usage. -/
def memoryUsage (x : Image) : String :=
  let banks := (x.script.map fun f => (f.context.run (some f.later) f.headers).env.banks).getD []
  "Memory region         Used Size  Region Size  %age Used\n" ++ String.join (banks.map fun m =>
    let used := m.cur-m.bank.origin
    let share := if m.bank.length == 0 then "" else
      let hundredths := (used*20000+m.bank.length)/(2*m.bank.length)
      padded 11 s!"{hundredths/100}.{padded 2 (toString (hundredths%100)) '0'}%"
    s!"{padded 16 m.name}: {quantity used}{quantity m.bank.length}{share}\n")

#guard quantity 2153 == "       2153 B" && quantity 65536 == "        64 KB"

end SystemLink
