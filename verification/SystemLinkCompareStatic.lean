import SystemLinkCompareStale

/-! A static program has no table that says where to start. Its startup code finds the
initializers, the relocations for indirect functions and perhaps the unwind records
through symbols. The section headers suggest where the last two are, since reading the file
needs them first. The comparison then checks each place against the symbols. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- Loaded sections of the file with this type, as names, addresses and sizes. -/
private def parts (b : ByteArray) (kind : Nat) : List (List Nat × Nat × Nat) := Id.run do
  let start := number b 40 8
  let count := number b 60 2
  let names := number b (start+64*number b 62 2+24) 8
  if number b 58 2 != 64 || start+64*count > b.size then return []
  return (List.range count).filterMap fun i =>
    let p := start+64*i
    if number b (p+4) 4 == kind && number b (p+8) 8 &&& 2 != 0 then
      some (View.text b (names+number b p 4),number b (p+16) 8,number b (p+32) 8)
    else none

/-- The bounds of the relocations that a program without a dynamic section applies itself. -/
def startup (b : ByteArray) : Result (Option (Nat × Nat)) := do
  let headers := (List.range (number b 56 2)).map fun i => number b (number b 32 8+56*i) 4
  if headers.contains 2 then return none
  match (parts b 4).filter (·.2.2 != 0) with
  | [] => return some (0,0)
  | [(_,a,n)] => return some (a,a+n)
  | _ => throw "several relocation sections in a static file"

/-- The unwind records of a program that registers them itself, sorted by function, and where
each record starts, headers and the end included. If the unwinder finds nothing in the sorted
list, it uses the search table of the file. It can miss a record there because of an empty
one, which is what remains of a function that has moved. So without a search table these are
rows like any other. No two records may describe the same code. -/
def registered (v : View) (b : ByteArray) : Result (Option (HashSet Nat) × Array Unwind.Row) := do
  let [(_,a,n)] := (parts b 1).filter (·.1 == ".eh_frame".toUTF8.toList.map UInt8.toNat) | return (none,#[])
  let some p := v.offset b a n | throw "unmapped .eh_frame"
  let rows ← Frames.index b p a n
  let mut starts := {}
  let mut q := 0
  while q+4 ≤ n do
    starts := starts.insert (a+q)
    let len := number b (p+q) 4
    if len == 0 then break
    q := q+4+len
  let rows := rows.qsort fun s t => s.code < t.code
  let used := rows.filter (·.size != 0)
  require ((List.range (used.size-1)).all fun i => used[i]!.code+used[i]!.size ≤ used[i+1]!.code) "overlapping unwind records"
  return (some starts,rows.map fun r => (r.code,r.record))

/-- Symbols that bound a table which only static programs look up by name. -/
def bounds : List (String × String × String) :=
  [("__preinit_array_start","__preinit_array_end",".preinit_array"),
   ("__init_array_start","__init_array_end",".init_array"),
   ("__fini_array_start","__fini_array_end",".fini_array")]

/-- The output section that such a symbol bounds, and whether it is the start. -/
def arrayPart (x : Image) (name : String) : Option (OutputSection × Bool) := do
  let (start,_,part) ← bounds.find? fun (s,e,_) => s == name || e == name
  return (x.layout.sections[← x.layout.at_[part]?]!,start == name)

/-- Both ends of a table without contents are at one place, and the ends of the startup
relocations are where they were read. -/
def closed (x : Image) (edges : Array (String × Nat)) (relocations : Nat × Nat) : Result Unit := do
  let at_ := fun name => (edges.find? (·.1 == name)).map (·.2)
  for (start,stop,part) in bounds do
    require (x.layout.has part || at_ start == at_ stop) s!"unexpected {part}"
  let (start,stop) := (at_ "__rela_iplt_start",at_ "__rela_iplt_end")
  if relocations.1 == relocations.2 then require (start == stop) "unread startup relocations"
  else require (start == some relocations.1 && stop == some relocations.2) "the program does not apply its relocations"

end SystemLink.Compare
