import SystemLinkCompareDebugFields
import SystemLinkCompareDebugHeaders
import SystemLinkCompareDebugSymbols

/-! The records that `--emit-relocs` keeps next to a program. A tool that moves code reads
them, so each has to say where a field is and what it stands for. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- A record of the finished file, for the section with this number. -/
structure Kept where
  section_ : Nat
  /-- An address in the program, or an offset in a debug section. -/
  site : Nat
  kind : Nat
  sym : Nat
  addend : Nat
  deriving BEq, Hashable

/-- The kinds that describe an instruction after a linker has simplified it. A 64-bit one
extends the sign of its operand. -/
def simpler (kind : Nat) (wide : Bool) : List Nat :=
  if [9,41,42,43].contains kind then [2,if wide then 11 else 10]
  else if [22,44,50].contains kind then [23]
  else if [34,45,51].contains kind then [22,23]
  else if kind == 19 then [22,23,18]
  else if kind == 20 || kind == 21 then [23]
  else if kind == 4 then [2] else []

/-- What the bytes of a field have to be, if the record says so by itself. -/
def applied (kind place sum tls : Nat) : Option (Nat × Nat) :=
  match kind with
  | 1 => some (8,sum)
  | 2 | 4 => some (4,(sum+2^64-place)%2^32)
  | 24 => some (8,(sum+2^64-place)%2^64)
  | 10 | 11 => some (4,sum%2^32)
  | 23 => some (4,(sum+2^64-tls)%2^32)
  | _ => none

def File.kept (f : File) : Check (Array Kept) := do
  let part := "retained relocations"
  let mut out := #[]
  for (r,n) in f.rows.toList.zipIdx do
    if r.kind != 4 || r.allocated then continue
    let some t := f.rows[r.info]? | wrong part s!"{text r.name} belongs to no section"
    must (r.name == ascii ".rela" ++ t.name && r.info != 0 && r.info != n && (f.rows[r.link]?).any (·.kind == 2) && r.size%24 == 0 && r.align == 8)
      part s!"invalid header of {text r.name}"
    for i in [:r.size/24] do
      let p := r.start+24*i
      out := out.push ⟨r.info,number f.bytes p 8,number f.bytes (p+8) 4,number f.bytes (p+12) 4,number f.bytes (p+16) 8⟩
  return out

/-- Where the thread pointer is. -/
def File.threads (f : File) : Nat :=
  match f.programs.find? (·.kind == 7) with
  | some p => CoreLink.Layout.alignUp (p.vaddr+p.memsz) (max 1 p.align)
  | none => 0

/-- The address that a record gives. Values of thread-local symbols count from their template. -/
def Context.sum (c : Context) (k : Kept) : Option (Symbol × Nat) := do
  let s ← c.symbols[k.sym]?
  return (s,(s.value+k.addend+(if s.kind == 6 then c.file.tlsBase else 0))%2^64)

/-- Whether a record stands for what the input's relocation does. A named target keeps its
name, as two names can have one address. -/
def Context.leads (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (i : Nat) (u : Input) (r : Reloc) (k : Kept) (like := false) : Check Bool := do
  let some s := u.object.symbols[r.sym]? | unsupported "bad relocation symbol"
  let some (t,sum) := c.sum k | return false
  let owned := s.sect != 0 && s.sect < 0x100000000 && (u.object.sections[s.sect-1]?).any (!·.allocated)
  if !s.isLocal && !owned then
    if bare t.name == bare s.name && k.addend == r.addend%2^64 then return true
    -- LLD writes a record without a target if garbage collection drops the target.
    if c.linker == .lld && k.sym == 0 && k.addend == 0 then
      if let some (j,d) := c.owners[s.name]? then
        if d.sect != 0 && d.sect < 0x100000000 && !at_.contains (j,d.sect-1) then return true
    if !customary.contains (text s.name) then return false
  if s.sect == 0 && r.sym == 0 then return k.sym == 0 && k.addend == r.addend%2^64
  -- All sections that are not loaded have the address 0, so a place there does not say which one is meant.
  if owned && k.sym != 0 && (c.file.rows[t.sect]?).map (·.name) != (u.object.sections[s.sect-1]?).map (·.name) then return false
  -- Start-up code finds the unwind table by its first or last byte.
  if s.isLocal && s.sect != 0 && s.sect < 0x100000000 && (u.object.sections[s.sect-1]?).any (·.name == ascii ".eh_frame") then
    -- LLD writes a record without a target.
    return like && k.sym == 0 && k.addend == 0 || c.file.rows.any fun x => x.name == ascii ".eh_frame" && x.addr ≤ sum+4 && sum ≤ x.addr+x.size
  let (targets,extra) ← c.targets sheet at_ i u r (.set 8)
  -- A local target is a place. If the record names it, the name has to be the same.
  let named := t.kind == 3 || k.sym == 0 || t.name == s.name || customary.contains (text s.name)
  let direct := targets.any fun
    | .gone => k.sym == 0
    | .value n => k.sym != 0 && n%2^64 == sum || k.sym == 0 && s.sect == absolute && n%2^64 == sum
    | .string table s => stringAt table sum == some s
  return named && (direct || match extra with
    | some (key,inside,after) => c.constant key inside (((sum : Int)-after)%2^64).toNat
    | none => false)

/-- Whether the linker changed the instruction or its place in the file differs. -/
def Context.changed (c : Context) (s : LinkEdit.Section) (r : Reloc) (base : Nat) : Bool :=
  let (a,b) := slack r
  match c.file.offset base s.size 4 with
  | none => false
  | some p => (List.range (b-a)).any fun q =>
    let q := a+q
    q < s.size && !(r.offset ≤ q && q < r.offset+fieldWidth r.kind) && s.data.get! q != c.file.bytes.get! (p+q)

structure Matched where
  count : Nat
  unwind : Nat

/-- Records by section and place. -/
abbrev Rows := Std.HashMap (Nat × Nat) (List Kept)

/-- Whether this is a library. Position-independent programs carry a flag. -/
def File.library (f : File) : Bool :=
  f.kind == 3 && !f.programs.any (·.kind == 3) && !f.programs.any fun p => p.kind == 2 &&
    (List.range (p.filesz/16)).any fun i => number f.bytes (p.offset+16*i) 8 == 0x6ffffffb && number f.bytes (p.offset+16*i+8) 8 &&& 0x8000000 != 0

/-- What the dynamic linker does at each place: the address that it writes, or none if it
looks up a name. -/
def File.loaded (f : File) : Std.HashMap Nat (Option Nat) := Id.run do
  let mut out := {}
  for r in f.rows do
    if r.kind != 4 || !r.allocated then continue
    for i in [:r.size/24] do
      let p := r.start+24*i
      out := out.insert (number f.bytes p 8) (if number f.bytes (p+8) 4 == 8 then some (number f.bytes (p+16) 8) else none)
  return out

/-- Whether the program has at a record's place what the record says. Calls of functions
elsewhere, and of those with a resolver, go to a stub. -/
def Context.agrees (c : Context) (loaded : Std.HashMap Nat (Option Nat)) (k : Kept) (place threads : Nat) : Bool := Option.getD (do
  let (t,sum) ← c.sum k
  let p ← c.file.offset place 4 4
  let (w,v) ← applied k.kind place sum threads
  guard (t.sect != 0 && t.kind != 10)
  match loaded[place]? with
  | some none => none
  | some (some a) => return a == sum
  | none =>
    -- A library can call another definition of its own names.
    guard (!c.file.library || t.isLocal || t.other%4 != 0 || loaded.isEmpty)
    return number c.file.bytes p w == v%2^(8*w)) true

/-- A section without a name or address elsewhere can be where a record leads, if its contents
are there. The caller checks that no two sections overlap. -/
def Context.learn (c : Context) (at_ : Std.HashMap Key Nat) (i : Nat) (u : Input) (r : Reloc) (k : Kept) : Std.HashMap Key Nat := Option.getD (do
  let s ← u.object.symbols[r.sym]?
  let (_,sum) ← c.sum k
  let key := (i,s.sect-1)
  guard (k.kind == r.kind && s.isLocal && s.sect != 0 && s.sect < 0x100000000 && !at_.contains key && !c.dead.contains key && c.kept key)
  let d ← c.section? key
  let base := (sum+2^65-s.value-r.addend)%2^64
  guard (solid d && decide (c.file.Has d base))
  return at_.insert key base) at_

/-- What the records of the unwind table have led to so far. -/
structure Unwound where
  at_ : Std.HashMap Key Nat
  left : Rows
  /-- Records of the common parts, which several functions use. -/
  shared : Std.HashSet Kept := {}
  count : Nat := 0

/-- Match the relocations of the frame description `r` in section `s`, and of its common part at `cie`, with the
records for `home`, the description of the same function in the finished table `t`. -/
def Context.frameRecords (c : Context) (sheet : Sheet c) (x : Unwound) (loaded : Std.HashMap Nat (Option Nat)) (threads : Nat)
    (n : Nat) (t : Row) (i j : Nat) (u : Input) (s : LinkEdit.Section) (r : Frame) (cie : Nat) (home : Frame) : Check Unwound := do
  let part := "retained relocations"
  let mut ⟨at_,left,shared,count⟩ := x
  for q in s.relocs do
    if q.kind == 0 then continue
    let own := r.start ≤ q.offset && q.offset < r.start+r.size
    if !own && !(cie ≤ q.offset && q.offset < cie+4+number s.data cie 4) then continue
    let site := t.addr+(if own then home.start+(q.offset-r.start) else (home.cie.getD 0)+(q.offset-cie))
    let where_ := s!"offset {q.offset} of {c.label (i,j)}"
    let rows := left.getD (n,site) []
    let mut found := none
    for k in rows do
      if k.kind != q.kind then continue
      at_ := c.learn at_ i u q k
      if ← c.leads sheet at_ i u q k then found := some k
    let some k := found | wrong part s!"missing or wrong for {where_}"
    must (c.agrees loaded k site threads) part s!"{where_} has a record of another value"
    if own then
      left := left.insert (n,site) (rows.erase k)
      count := count+1
    else shared := shared.insert k
  return ⟨at_,left,shared,count⟩

/-- The records of the unwind table. Linkers share the common parts, so each function's record
is found by its address. This also places exception tables that no name leads to. -/
def Context.unwound (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (left : Rows) (n : Nat)
    (loaded : Std.HashMap Nat (Option Nat)) :
    Check (Std.HashMap Key Nat × Rows × Nat) := do
  let part := "retained relocations"
  let f := c.file
  let some t := f.rows[n]? | return (at_,left,0)
  let given := fun {α} (x : ResultOf α) => x.mapError fun e => Problem.unsupported s!"unwind table: {e}"
  let data := f.data t
  let threads := f.threads
  let mut homes : Std.HashMap Nat Frame := {}
  for r in ← given (LinkEdit.frames data) do
    if r.cie.isNone then continue
    homes := homes.insert ((t.addr+r.start+8+2^64+(CoreLink.signed 4 (number data (r.start+8) 4))).toNat%2^64) r
    if r.size ≥ 24 then homes := homes.insertIfNew ((t.addr+r.start+8+number data (r.start+8) 8)%2^64) r
  let mut at_ := at_
  let mut left := left
  let mut shared : Std.HashSet Kept := {}
  let mut count := 0
  let crowds := c.crowds at_
  let mut settled : Std.HashSet Nat := {}
  let mut failed : Std.HashMap Nat Problem := {}
  let mut dropped : Array (Nat × LinkEdit.Section × Frame) := #[]
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.name != ascii ".eh_frame" || c.dead.contains (i,j) then continue
      for r in ← given (LinkEdit.frames s.data) do
        let some cie := r.cie | continue
        let some first := s.relocs.find? (·.offset == r.start+8) | continue
        -- A local section symbol identifies the input copy described by this FDE.
        -- Ordinary references may follow a discarded COMDAT to its winner, but
        -- the discarded copy has no FDE there. Only the winner consumes records.
        if let some sym := u.object.symbols[first.sym]? then
          if sym.isLocal && sym.kind == 3 && sym.sect != 0 && c.dead.contains (i,sym.sect-1) then continue
        let (targets,_) ← c.targets sheet at_ i u first (.set 8)
        let some a := targets.findSome? (fun | .value a => some (a%2^64) | _ => none) | continue
        let some home := homes[a]? | wrong part s!"no unwind record for offset {r.start} of {c.label (i,j)}"
        -- Folded functions share a description, which has the records of one of them.
        let crowd := ((c.holder i u first).bind (at_[·]?)).any crowds.contains
        if crowd && settled.contains home.start then
          dropped := dropped.push (i,s,r)
          continue
        match c.frameRecords sheet ⟨at_,left,shared,count⟩ loaded threads n t i j u s r cie home with
        | .ok x =>
          at_ := x.at_
          left := x.left
          shared := x.shared
          count := x.count
          if crowd then settled := settled.insert home.start
        | .error e =>
          if !crowd then throw e
          failed := failed.insertIfNew home.start e
          dropped := dropped.push (i,s,r)
  for (start,e) in failed.toList do
    if !settled.contains start then throw e
  -- LLD repeats the records of a shared part, once for each input.
  for k in shared do
    let rows := (left.getD (n,k.site) []).filter (!shared.contains ·)
    must (c.linker == .lld || (left.getD (n,k.site) []).length == rows.length+1) part "repeated"
    left := left.insert (n,k.site) rows
    count := count+1
  -- LLD gives the records of a shared part without a use the start of the table, and also those
  -- of the descriptions that folded functions do not need.
  if c.linker == .lld then
    for (i,s,r) in dropped do
      let some u := c.units[i]? | continue
      for q in s.relocs do
        if q.offset < r.start || r.start+r.size ≤ q.offset then continue
        let site := t.addr+(q.offset-r.start)
        let rows := left.getD (n,site) []
        if let some k ← rows.findM? fun k => return k.kind == q.kind && (← c.leads sheet at_ i u q k) then
          left := left.insert (n,site) (rows.erase k)
    for h : i in [:c.units.size] do
      let u := c.units[i]
      for s in u.object.sections do
        if s.name != ascii ".eh_frame" then continue
        for r in ← given (LinkEdit.frames s.data) do
          if r.cie.isSome then continue
          for q in s.relocs do
            if q.offset < r.start || r.start+r.size ≤ q.offset then continue
            let site := t.addr+(q.offset-r.start)
            let rows ← (left.getD (n,site) []).filterM fun k => return k.kind != q.kind || !(← c.leads sheet at_ i u q k)
            left := left.insert (n,site) rows
  return (at_,left,count)

/-- Match each relocation of a section with one record. `n` is the output section and `base` the place in it.
Returns the records that are left, and how many were used. -/
def Context.sectionRecords (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (left : Rows) (loaded : Std.HashMap Nat (Option Nat))
    (threads : Nat) (like : Bool) (i j n base : Nat) (u : Input) (s : LinkEdit.Section) : Check (Std.HashMap Key Nat × Rows × Nat) := do
  let part := "retained relocations"
  let mut at_ := at_
  let mut left := left
  let mut count := 0
  let mut call := false
  for r in s.relocs do
    if r.kind == 0 then continue
    let site := base+r.offset
    let where_ := s!"offset {r.offset} of {c.label (i,j)}"
    let rows := left.getD (n,site) []
    let after := call
    call := [19,20].contains r.kind
    let mut found : Option Kept := none
    if s.allocated then
      for k in rows do at_ := c.learn at_ i u r k
    for k in rows do
      if k.kind == r.kind && (← c.leads sheet at_ i u r k like) then found := some k
    let changed := s.allocated && c.changed s r base
    let wide := r.offset ≥ 3 && s.data.get! (r.offset-3) &&& 0xf8 == 0x48
    if found.isNone && changed then
      for k in rows do
        if (simpler r.kind wide).contains k.kind &&
          ((← c.leads sheet at_ i u r k like) || (← c.leads sheet at_ i u {r with addend := r.addend+4} k like)) then found := some k
    match found with
    | some k =>
      -- What the record says is what the program has.
      if s.allocated && !changed || k.kind != r.kind then
        must (c.agrees loaded k site threads) part s!"{where_} has a record of another value"
      left := left.insert (n,site) (rows.erase k)
      count := count+1
    | none =>
      -- The call after a thread-local access goes away with it.
      if changed && after || rows.isEmpty && after && s.allocated then continue
      let some k := rows.head? | wrong part s!"missing for {where_}"
      must (k.kind == r.kind || changed && (simpler r.kind wide).contains k.kind) part s!"another type for {where_}"
      wrong part s!"{where_} leads to {((c.symbols[k.sym]?).map fun t => if t.name.isEmpty then s!"section {t.sect}" else text t.name).getD "?"}+{k.addend}"
  return (at_,left,count)

/-- Without names, a complete output section can still give a place. As for a
symbol, `place` checks its contents, alignment, references and disjointness. -/
def Context.wholeSections (c : Context) (e : Evidence) : Evidence := Id.run do
  let mut out := e
  for h : i in [:c.units.size] do
    for (s,j) in c.units[i].object.sections.toList.zipIdx do
      if !solid s || s.size == 0 || c.dead.contains (i,j) || !c.kept (i,j) then continue
      let rows := c.file.rows.filter fun t => t.allocated && t.name == s.name && t.size == s.size && t.kind == s.kind
      if let [t] := rows.toList then out := out.add (i,j) t.addr "section headers"
  return out

/-- Stripping can leave indistinguishable contributions. Never use the records
under test to choose their own sources or targets. -/
def Context.independent (c : Context) (at_ : Std.HashMap Key Nat) : Check Unit := do
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if !s.allocated || c.dead.contains (i,j) then continue
      if solid s && s.size > 0 && c.kept (i,j) && !at_.contains (i,j) then
        unsupported s!"--emit-relocs after stripping: no independent place for {c.label (i,j)}"
      if !c.kept (i,j) && s.name != ascii ".eh_frame" then continue
      for r in s.relocs do
        if r.kind == 0 then continue
        let some sym := u.object.symbols[r.sym]? | unsupported "bad relocation symbol"
        let target := if sym.isLocal then some (i,sym) else c.owners[sym.name]?
        unless target.any (fun (n,t) => t.sect != 0 && at_.contains (n,t.sect-1)) do
          unsupported s!"--emit-relocs after stripping: no independent target in {c.label (i,j)}"

/-- Check the reduced table against the records only after matching them to the inputs. -/
def Context.reducedTable (c : Context) (all : Array Kept) : Check Unit := do
  let used := all.foldl (fun (m : Std.HashSet Nat) k => if k.kind == 0 then m else m.insert k.sym) {}
  for (s,n) in c.symbols.toList.zipIdx do
    if n == 0 then continue
    if s.kind == 3 then
      must (s.isLocal && s.name.isEmpty && s.size == 0 && s.other == 0 && s.sect != 0 &&
        (c.file.rows[s.sect]?).any (·.addr == s.value)) "symbol table" "invalid section symbol"
    else
      must (used.contains n) "symbol table" s!"unneeded symbol `{text s.name}' after stripping"

/-- `gc` says that sections without a use are gone. LLD keeps no records of the unwind table then.
`like` says that the linker follows LLD. -/
def Context.retained (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (gc like reduced : Bool) : Check Matched := do
  let part := "retained relocations"
  if c.symbols.isEmpty then unsupported "--emit-relocs without a symbol table"
  let f := c.file
  let all ← f.kept
  let frame := f.rows.findIdx? (·.name == ascii ".eh_frame")
  let mut left : Rows := {}
  for k in all do
    if k.kind == 0 then continue
    left := left.insert (k.section_,k.site) (k::left.getD (k.section_,k.site) [])
  let threads := f.threads
  let loaded := f.loaded
  let mut count := 0
  let mut at_ := at_
  let mut unwind := 0
  if let some n := frame then
    if !(c.linker == .lld && gc && all.all (·.section_ != n)) then
      let (places,rows,k) ← c.unwound sheet at_ left n loaded
      at_ := places
      left := rows
      unwind := k
  -- Some sections have no name and few bytes of their own. Their records say where they are.
  -- Zeros of thread-local storage have no place in memory, so they take none.
  let mut taken : Std.HashSet Nat := Std.HashSet.ofList (at_.toList.filterMap fun (k,a) => if (c.section? k).any (fun s => s.size > 0 && !(s.kind == 8 && s.flags &&& 0x400 != 0)) then some a else none)
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.relocs.isEmpty || !solid s || at_.contains (i,j) || !c.kept (i,j) || c.dead.contains (i,j) then continue
      let some first := s.relocs.find? (·.kind != 0) | continue
      let mut place := none
      for k in all do
        if place.isSome then break
        if k.kind != first.kind || k.site < first.offset then continue
        let base := k.site-first.offset
        let some t := f.rows[k.section_]? | continue
        if !t.allocated || taken.contains base || !gathers t.name s.name then continue
        if !(← c.leads sheet at_ i u first k like) || !decide (f.Has s base) then continue
        let good ← s.relocs.allM fun r => do
          if r.kind == 0 then return true
          (left.getD (k.section_,base+r.offset) []).anyM fun k => do return k.kind == r.kind && (← c.leads sheet at_ i u r k like)
        if good then place := some base
      let some base := place | wrong part s!"missing or wrong for {c.label (i,j)}"
      at_ := at_.insert (i,j) base
      taken := taken.insert base
  let crowds := c.crowds at_
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.relocs.isEmpty || s.name == ascii ".eh_frame" then continue
      let spot : Option (Nat × Nat) := if s.allocated then do
          let a ← at_[(i,j)]?
          let n ← f.rows.findIdx? fun t => t.allocated && t.kind != 8 && t.addr ≤ a && a+s.size ≤ t.addr+t.size
          some (n,a)
        else match sheet.own.spots[(i,j)]? with
          | some (.whole _ b) => (f.rows.findIdx? (·.name == s.name)).map (·,b)
          | _ => none
      let some (n,base) := spot
        | if s.allocated && !solid s && c.kept (i,j) then unsupported s!"relocations in {text s.name}" else continue
      let own : Key := (i,j)
      -- Only one of several folded sections has records. The bytes there have to suit them all, see `linked`.
      match if s.allocated then crowds[base]? else none with
      | none =>
        let (places,rows,k) ← c.sectionRecords sheet at_ left loaded threads like i j n base u s
        at_ := places
        left := rows
        count := count+k
      | some ks =>
        if ks.getLast? != some own then continue
        let results := ks.filterMap fun (i,j) => do
          let u ← c.units[i]?
          return c.sectionRecords sheet at_ left loaded threads like i j n base u (← u.object.sections[j]?)
        let some result := (results.find? fun r => r matches .ok _).or results.head? | continue
        let (places,rows,k) ← result
        at_ := places
        left := rows
        count := count+k
  for (_,ks) in left.toList do
    if let some k := ks.head? then
      wrong part s!"one of no input, at {k.site} in {((f.rows[k.section_]?).map (text ·.name)).getD "?"}"
  must (CoreLink.Layout.separate 0 (c.spans at_)) part "two sections at one address"
  if reduced then c.reducedTable all
  return ⟨count,unwind⟩

end SystemLink.Debug
