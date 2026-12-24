import SystemLinkAudit

/-! `-Ttext`, `--section-start` and their relatives give an output section its address. Our own plan
does not follow them, as the comparison lets every section be anywhere. So ask the file itself. Its section
headers say where a section is, and have to agree with the places of the input sections that were compared. -/
namespace SystemLink.Compare
open Std Relr.Elf

/-- The address and size of a section by its name, or none if the file has no section headers. -/
def headed (b : ByteArray) (name : String) : Option (List (Nat × Nat)) :=
  let start := number b 40 8
  let count := number b 60 2
  if start == 0 || number b 58 2 != 64 || start+64*count > b.size then none else
    let names := number b (start+64*number b 62 2+24) 8
    some <| (List.range count).filterMap fun i =>
      let p := start+64*i
      if number b (p+8) 8 &&& 2 != 0 && View.text b (names+number b p 4) == letters name then
        some (number b (p+16) 8,number b (p+32) 8) else none

/-- `places` has the compared input sections. -/
def started (x : Image) (b : ByteArray) (places : HashMap Nat Nat) : Result Unit := do
  let mut done : List String := []
  for (name,wanted) in x.plan.options.starts do
    if done.contains name then continue
    done := name::done
    let some rows := headed b name | throw s!"unsupported address for ({name}) in a file without section headers"
    let pieces := (x.layout.sections.toList.filter (·.name == name)).flatMap fun s => s.pieces.toList.filterMap fun (i,_) =>
      let size := (x.plan.atoms[i]!).data.size
      if size == 0 then none else (places[i]?).map (·,size)
    match rows with
    | [] => require pieces.isEmpty s!"the file has no section ({name})"
    | [(a,n)] =>
      require (a == wanted) s!"({name}) is not at the address that the command gives it"
      require (pieces.all fun (p,k) => a ≤ p && p+k ≤ a+n) s!"({name}) does not hold its contents"
    | _ => throw s!"several sections ({name})"

end SystemLink.Compare
