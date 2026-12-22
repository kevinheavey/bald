import LinkFinishSymbols

/-! `--emit-relocs`: describe the output with the input's relocations, moved to
output positions. Each table names one output section and the final symbol
table. A relocation whose instruction the linker rewrote is described by what
the new instruction does, or left out. This stage knows x86-64 only. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

def fieldWidth (kind : Nat) : Nat :=
  if [1,17,24,25,27,28,29,31,33,18,16].contains kind then 8 else if [12,13].contains kind then 2
  else if [14,15].contains kind then 1 else if kind == 0 || kind == 35 then 0 else 4

/-- The bytes that the linker leaves alone just before a field. -/
def sameCode (input output : ByteArray) (from' to off : Nat) (fields : Std.HashSet Nat) : Bool :=
  (List.range (min off 4)).all fun i =>
    let p := off-1-i
    fields.contains p || input.get! (from'+p) == output.get! (to+p)

/-- Relocations against a rewritten instruction. A load from the GOT becomes
an address computation (PC-relative) or an immediate operand. -/
def relaxed (b : ByteArray) (p kind addend place value : Nat) : Option (Nat × Nat) :=
  let field := number b p 4
  if ![9,41,42,43].contains kind then none
  else if field == (value+addend+2^64-place)%2^64%2^32 then some (2,addend)
  else if field == value%2^32 then some (11,0) else none

structure Emitted where
  /-- Section index of the relocated section. -/
  target : Nat
  offset : Nat
  kind : Nat
  sym : Nat
  addend : Nat

/-- One output symbol for each section, placed among the local symbols. -/
def sectionSymbols (x : Image) (kept debug : Nat) : Array Symbol :=
  (Array.range (kept+debug)).filterMap fun i =>
    if i == 0 then none else
      let a := if i < kept then (x.rows[i]?.map (·.addr)).getD 0 else 0
      some {name := .empty, info := 3, sect := i, value := a}

/-- Names without a version also find the default version. -/
def symbolIndex (symbols : Array Symbol) : Std.HashMap Name Nat × Std.HashMap Nat Nat := Id.run do
  let mut names := {}
  let mut sections := {}
  for h : i in [:symbols.size] do
    let s := symbols[i]
    if s.isLocal && !(s.hidden && !s.name.isEmpty) then
      if s.kind == 3 && !sections.contains s.sect then sections := sections.insert s.sect i
    else
      names := names.insert s.name i
      match s.name.data.findIdx? (· == 64) with
      | some k => if !names.contains (s.name.extract 0 k) then names := names.insert (s.name.extract 0 k) i
      | none => pure ()
  return (names,sections)

/-- `symbols` is the final table, in order. `first` is the index of the first
debug section, in the order of `combine`. -/
def emitted (x : Image) (l : Linked) (edit : Object → Object) (strip : Bool) (symbols : Array Symbol) (first : Nat) :
    ResultOf (Array Emitted) := do
  let us ← l.units.mapM Input.expanded
  let c := combine us strip
  let dead := duplicates us
  let (names,sections) := symbolIndex symbols
  let base := x.tlsBase
  let dynamic := x.rows.any (·.kind == 6)
  let mut out := #[]
  for h : i in [:us.size] do
    let u := us[i]
    need (u.object.machine == 62) "--emit-relocs supports x86-64 only"
    let o := edit u.object
    for (s,j) in o.sections.toList.zipIdx do
      if s.relocs.isEmpty || s.name == ascii ".eh_frame" then continue
      let spot : Option (Nat × Nat × Nat) := if s.allocated then do
          let a ← u.place j 0
          let a := if s.flags &&& 0x400 != 0 then a+base else a
          let t := x.sectionAt (s.flags &&& 0x400 != 0) a
          guard (t != absolute)
          let r ← x.rows[t]?
          some (t,a,r.start+(a-r.addr))
        else match c.spots[(i,j)]? with
          | some (.whole k b) => some (first+k,b,0)
          | _ => none
      let some (target,start,file) := spot | continue
      let fields : Std.HashSet Nat := s.relocs.foldl (init := {}) fun acc r =>
        (List.range (fieldWidth r.kind)).foldl (fun acc k => acc.insert (r.offset+k)) acc
      for r in s.relocs do
        if r.kind == 0 then continue
        let some sym := o.symbols[r.sym]? | throw "bad relocation symbol"
        -- The symbol and addend, and the value they stand for if it is known.
        let own := sym.sect != 0 && sym.sect < 0x100000000 && o.sections[sym.sect-1]?.any (!·.allocated)
        let found : Option (Nat × Nat × Option Nat) :=
          if internal sym.name then do
            let a ← l.symbol sym.name
            let k := x.sectionAt false a
            some (← sections[k]?,(a+r.addend+2^64-(← x.rows[k]?).addr)%2^64,some (← x.rows[k]?).addr)
          else if !sym.isLocal && !own then do
            let k ← names[sym.name]?
            let t ← symbols[k]?
            some (k,r.addend,if t.sect == 0 || t.kind == 10 then none else some t.value)
          else if sym.sect == absolute then some (0,sym.value+r.addend,some 0)
          else if sym.sect == 0 || sym.sect ≥ 0x100000000 then none
          else do
            let t ← o.sections[sym.sect-1]?
            let (inside,after) := if sym.kind == 3 then ((sym.value+r.addend)%2^64,0) else (sym.value,r.addend)
            if t.allocated then
              let tls := t.flags &&& 0x400 != 0
              let a ← u.place (sym.sect-1) inside
              let a := if tls then a+base else a
              -- An address like `section-4` belongs to its section, not to the one before.
              let origin ← u.place (sym.sect-1) (if scattered o.machine t then inside else 0)
              let k := x.sectionAt tls (if tls then origin+base else origin)
              let row ← x.rows[k]?
              some (← sections[k]?,(a+after+2^64-row.addr)%2^64,some row.addr)
            else
              let key ← match dead[(i,sym.sect-1)]? with
                | some other => other
                | none => some (i,sym.sect-1)
              let (k,b) ← (c.spots[key]?).bind (·.offset inside)
              some (← sections[first+k]?,b+after,some 0)
        let some (k,addend,value) := found | continue
        if !s.allocated then
          out := out.push ⟨target,start+r.offset,r.kind,k,addend%2^64⟩
          continue
        let place := start+r.offset
        if sameCode s.data x.file 0 file r.offset fields then
          if let some v := value then
            let sum := v+addend
            let expected := match r.kind with
              | 2 | 4 => some (4,(sum+2^64-place)%2^64)
              | 10 | 11 => some (4,sum) | 1 => some (8,sum) | 24 => some (8,sum+2^64-place) | _ => none
            if let some (w,e) := expected then
              if !dynamic && number x.file (file+r.offset) w != e%2^(8*w) then
                throw s!"cannot describe a relocation of type {r.kind} in {u.name}"
          out := out.push ⟨target,place,r.kind,k,addend%2^64⟩
        else if let some (kind,addend) := value.bind (relaxed x.file (file+r.offset) r.kind addend place) then
          out := out.push ⟨target,place,kind,k,addend%2^64⟩
  return out

/-- One table for each relocated section. The symbol table has section index
`table`, and the relocation tables follow the string tables. -/
def relocationTables (nameOf : Nat → Name) (table : Nat) (rows : Array Emitted) : List Extra := Id.run do
  let mut groups : Std.HashMap Nat (Array Emitted) := {}
  let mut order := #[]
  for r in rows do
    if !groups.contains r.target then order := order.push r.target
    groups := groups.insert r.target ((groups.getD r.target #[]).push r)
  let mut out := []
  for t in order.qsort (· < ·) do
    let rows := (groups.getD t #[]).qsort fun a b => a.offset < b.offset
    let data := rows.foldl (init := ByteArray.empty) fun b r =>
      b |> push 8 r.offset |> push 4 r.kind |> push 4 r.sym |> push 8 r.addend
    out := ⟨ascii ".rela" ++ nameOf t,4,0x40,8,24,table,t,data⟩::out
  return out.reverse

end LinkFinish
