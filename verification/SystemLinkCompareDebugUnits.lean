import SystemLinkCompareDebugFields

/-! What the debug information says as a whole: which code each compilation
unit covers, and where its functions are. `SystemLinkCompareDebugFields` proves
every byte, so an error here can also come from the compiler. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- The sections that a debugger reads together. -/
structure Dwarf where
  info : ByteArray := .empty
  forms : ByteArray := .empty
  str : ByteArray := .empty
  lineStr : ByteArray := .empty
  offsets : ByteArray := .empty
  addr : ByteArray := .empty
  lists : ByteArray := .empty
  /-- `.debug_ranges` of DWARF 4 -/
  ranges : ByteArray := .empty
  aranges : ByteArray := .empty

/-- `suffix` is `.dwo` in the files that `-gsplit-dwarf` makes. -/
def Dwarf.of (sections : List (Name × ByteArray)) (suffix : String) : Dwarf :=
  let get := fun name => ((sections.find? (·.1 == ascii (name ++ suffix))).map (·.2)).getD .empty
  ⟨get ".debug_info",get ".debug_abbrev",get ".debug_str",get ".debug_line_str",get ".debug_str_offsets",
    get ".debug_addr",get ".debug_rnglists",get ".debug_ranges",get ".debug_aranges"⟩

/-! ## Reading -/

/-- A position in some bytes. -/
abbrev Read := StateT Nat Check

private def invalid (what : String) : Check α := wrong "debug information" s!"invalid {what}"

def fixed (b : ByteArray) (n : Nat) : Read Nat := do
  let p ← get
  if p+n > b.size then throw (.wrong "debug information" "a record leaves its section")
  set (p+n)
  return number b p n

def leb (b : ByteArray) (sign : Bool := false) : Read Int := do
  let mut value := 0
  let start ← get
  for i in [:10] do
    let byte ← fixed b 1
    value := value+byte%128*2^(7*i)
    if byte < 128 then
      return if sign && byte ≥ 64 then (value : Int)-2^(7*(i+1)) else value
  throw (.wrong "debug information" s!"a number of over ten bytes at {start}")

def natural (b : ByteArray) : Read Nat := return (← leb b).toNat

def skip (b : ByteArray) (n : Nat) : Read Unit := do
  let p ← get
  if p+n > b.size then throw (.wrong "debug information" "a record leaves its section")
  set (p+n)

def textAt (b : ByteArray) (p : Nat) : Check Name :=
  match stringAt b p with
  | some s => .ok s
  | none => invalid "string"

/-- The parts of an attribute's value that matter here. -/
inductive Value where
  | address (n : Nat)
  /-- A position in the unit's table of addresses. -/
  | index (n : Nat)
  | number (n : Nat)
  | list (n : Nat)
  | text (s : Name)
  | textIndex (n : Nat)
  /-- Another entry of `.debug_info`. -/
  | entry (n : Nat)
  | other

/-- Read a value of this form in the unit at `unit`. -/
def value (d : Dwarf) (unit : Nat) : Nat → Nat → Int → Read Value
  | 0, _, _ => throw (.wrong "debug information" "endless indirect form")
  | fuel+1, form, constant => do
    let b := d.info
    let block := fun n => do skip b n; return Value.other
    match form with
    | 0x01 => return .address (← fixed b 8)
    | 0x03 => block (← fixed b 2)
    | 0x04 => block (← fixed b 4)
    | 0x05 => return .number (← fixed b 2)
    | 0x06 => return .number (← fixed b 4)
    | 0x07 => return .number (← fixed b 8)
    | 0x08 =>
      let s ← textAt b (← get)
      skip b (s.size+1)
      return .text s
    | 0x09 | 0x18 => block (← natural b)
    | 0x0a => block (← fixed b 1)
    | 0x0b => return .number (← fixed b 1)
    | 0x0c => block 1
    | 0x0d => return .number (← leb b true).toNat
    | 0x0e => return .text (← textAt d.str (← fixed b 4))
    | 0x0f => return .number (← natural b)
    | 0x10 => return .entry (← fixed b 4)
    | 0x11 => return .entry (unit+(← fixed b 1))
    | 0x12 => return .entry (unit+(← fixed b 2))
    | 0x13 => return .entry (unit+(← fixed b 4))
    | 0x14 => return .entry (unit+(← fixed b 8))
    | 0x15 => return .entry (unit+(← natural b))
    | 0x16 => value d unit fuel (← natural b) 0
    | 0x17 => return .number (← fixed b 4)
    | 0x19 => return .other
    | 0x1a | 0x1f02 => return .textIndex (← natural b)
    | 0x1b | 0x1f01 => return .index (← natural b)
    | 0x1c | 0x1d | 0x1f20 | 0x1f21 => block 4
    | 0x1e => block 16
    | 0x1f => return .text (← textAt d.lineStr (← fixed b 4))
    | 0x20 | 0x24 => block 8
    | 0x21 => return .number constant.toNat
    | 0x22 => let _ ← natural b; return .other
    | 0x23 => return .list (← natural b)
    | 0x25 => return .textIndex (← fixed b 1)
    | 0x26 => return .textIndex (← fixed b 2)
    | 0x27 => return .textIndex (← fixed b 3)
    | 0x28 => return .textIndex (← fixed b 4)
    | 0x29 => return .index (← fixed b 1)
    | 0x2a => return .index (← fixed b 2)
    | 0x2b => return .index (← fixed b 3)
    | 0x2c => return .index (← fixed b 4)
    | _ => throw (.unsupported s!"DWARF form {form}")

/-- One kind of entry: its tag, whether it has children, and its attributes with
their forms and constants. -/
structure Shape where
  tag : Nat
  children : Bool
  attributes : Array (Nat × Nat × Int)

abbrev Shapes := Std.HashMap Nat Shape

def shapes (b : ByteArray) (at_ : Nat) : Check Shapes := do
  let go : Read Shapes := do
    let mut out : Shapes := {}
    for _ in [:b.size+1] do
      let code ← natural b
      if code == 0 then return out
      let tag ← natural b
      let children ← fixed b 1
      let mut attributes := #[]
      for _ in [:b.size+1] do
        let name ← natural b
        let form ← natural b
        let constant ← if form == 0x21 then leb b true else pure 0
        if name == 0 && form == 0 then break
        attributes := attributes.push (name,form,constant)
      out := out.insert code ⟨tag,children != 0,attributes⟩
    return out
  return (← go.run at_).1

/-! ## Units -/

/-- Addresses from the first up to the second. -/
abbrev Range := Nat × Nat

structure Entry where
  tag : Nat
  values : List (Nat × Value)

def Entry.get? (e : Entry) (names : List Nat) : Option Value :=
  names.findSome? fun n => (e.values.find? (·.1 == n)).map (·.2)

structure Piece where
  start : Nat
  version : Nat
  /-- A number that a split unit shares with the file that has its contents. -/
  id : Option Nat
  root : Entry
  /-- Functions, which have code or describe one that has. -/
  functions : Array Entry
  /-- Bases of the tables of strings, addresses and ranges. -/
  strings : Nat
  addresses : Nat
  lists : Nat

private def kept : List Nat :=
  [0x03,0x11,0x12,0x1b,0x31,0x47,0x55,0x6e,0x72,0x73,0x74,0x76,0x2007,0x2130,0x2131,0x2132,0x2133,0x34]

/-- All units, with every entry that a function can refer to. -/
def Dwarf.units (d : Dwarf) (split : Bool) : Check (Array Piece × Std.HashMap Nat Entry) := do
  let b := d.info
  let mut out := #[]
  let mut entries : Std.HashMap Nat Entry := {}
  let mut cache : Std.HashMap Nat Shapes := {}
  let mut p := 0
  while p < b.size do
    let start := p
    let ((size,version,kind,table,id),q) ← (do
      let size ← fixed b 4
      if size ≥ 0xfffffff0 then throw (.unsupported "64-bit DWARF")
      let version ← fixed b 2
      if version < 2 || version > 5 then throw (.unsupported s!"DWARF version {version}")
      let (kind,table) ← if version == 5 then do
          let kind ← fixed b 1
          let width ← fixed b 1
          if width != 8 then throw (.unsupported s!"addresses of {width} bytes")
          pure (kind,← fixed b 4)
        else do
          let table ← fixed b 4
          let _ ← fixed b 1
          pure (1,table)
      let id ← if kind == 4 || kind == 5 then some <$> fixed b 8 else pure none
      if kind == 2 || kind == 6 then skip b 12
      return (size,version,kind,table,id) : Read _).run start
    let stop := start+4+size
    must (stop ≤ b.size) "debug information" "a unit leaves its section"
    p := stop
    if kind == 2 || kind == 6 then continue
    let codes ← match cache[table]? with
      | some s => pure s
      | none => shapes d.forms table
    cache := cache.insert table codes
    let mut at_ := q
    let mut depth := 0
    let mut root : Option Entry := none
    let mut functions := #[]
    while at_ < stop do
      let place := at_
      let (code,q) ← (natural b).run at_
      at_ := q
      if code == 0 then
        depth := depth-1
        continue
      let some shape := codes[code]? | invalid s!"entry at {place}"
      let mut values := []
      for (name,form,constant) in shape.attributes do
        let (v,q) ← (value d start 4 form constant).run at_
        at_ := q
        if kept.contains name then values := (name,v)::values
      let e : Entry := ⟨shape.tag,values⟩
      if root.isNone then root := some e
      if shape.tag == 0x2e then
        functions := functions.push e
        entries := entries.insert place e
      if shape.children then depth := depth+1
      else if depth == 0 then break
    let some r := root | continue
    must (at_ ≤ stop) "debug information" "an entry leaves its unit"
    let base := fun names fallback => match r.get? names with | some (.number n) => n | _ => fallback
    let small := fun n => if split && version == 5 then n else 0
    let id := match id with
      | some n => some n
      | none => match r.get? [0x2131] with | some (.number n) => some n | _ => none
    out := out.push ⟨start,version,id,r,functions,base [0x72] (small 8),base [0x73,0x2133] 0,base [0x74,0x2132] (small 12)⟩
  return (out,entries)

/-- The address in a value, and the text. `own` has the tables of addresses. -/
def Piece.address (u : Piece) (own : Dwarf) : Value → Check Nat
  | .address n => .ok n
  | .index n => return (← (fixed own.addr 8).run (u.addresses+8*n)).1
  | _ => invalid "address"

def Piece.text (u : Piece) (d : Dwarf) : Value → Check Name
  | .text s => .ok s
  | .textIndex n => do textAt d.str (← (fixed d.offsets 4).run (u.strings+4*n)).1
  | _ => invalid "name"

/-- What linkers write for code that is not there. -/
def absent (a : Nat) : Bool := (tombstones 8).contains a

/-- The ranges in a list of DWARF 5. A base that is absent takes its ranges with it. -/
def Piece.list (u : Piece) (own : Dwarf) (b : ByteArray) (at_ base : Nat) : Check (List Range) := do
  let go : Read (List Range) := do
    let mut out := []
    let mut base := base
    let mut dead := false
    let look := fun n => (fun s => return (← u.address own (.index n),s) : Read Nat)
    for _ in [:b.size+1] do
      match ← fixed b 1 with
      | 0 => return out.reverse
      | 1 => base ← look (← natural b); dead := absent base
      | 2 => let s ← look (← natural b); out := (s,← look (← natural b))::out
      | 3 => let s ← look (← natural b); let n ← natural b; out := (s,if absent s then s else s+n)::out
      | 4 =>
        let s ← natural b
        let e ← natural b
        if !dead then out := (base+s,base+e)::out
      | 5 => base ← fixed b 8; dead := absent base
      | 6 => let s ← fixed b 8; out := (s,← fixed b 8)::out
      | 7 => let s ← fixed b 8; let n ← natural b; out := (s,s+n)::out
      | _ => throw (.wrong "debug information" "invalid range list")
    return out.reverse
  return (← go.run at_).1

/-- The same for DWARF 4 and older. -/
def oldList (b : ByteArray) (at_ base : Nat) : Check (List Range) := do
  let go : Read (List Range) := do
    let mut out := []
    let mut base := base
    let mut dead := false
    for _ in [:b.size+1] do
      let s ← fixed b 8
      let e ← fixed b 8
      if s == 0 && e == 0 then return out.reverse
      if s == 2^64-1 then
        base := e
        dead := absent e
      else if !dead then out := (base+s,base+e)::out
    return out.reverse
  return (← go.run at_).1

/-- The code of an entry that is in the program. -/
def Piece.code (u : Piece) (d own : Dwarf) (e : Entry) : Check (List Range) := do
  let low ← match u.root.get? [0x11] with | some v => u.address own v | none => pure 0
  let found ← match e.get? [0x55], e.get? [0x11], e.get? [0x12] with
    | some v, _, _ =>
      if u.version == 5 then
        let at_ ← match v with
          | .list n => return ← live (← u.list own d.lists (u.lists+(← (fixed d.lists 4).run (u.lists+4*n)).1) low)
          | .number n => pure n
          | _ => invalid "range list"
        u.list own d.lists at_ low
      else match v with
        | .number n => oldList own.ranges ((if d.info.size == own.info.size then 0 else u.lists)+n) low
        | _ => invalid "range list"
    | none, some a, some b => do
      let s ← u.address own a
      let stop ← match b with | .number n => pure (s+n) | v => u.address own v
      pure [(s,stop)]
    | _, _, _ => pure []
  live found
where
  live (rs : List Range) : Check (List Range) := do
    let rs := rs.filter fun r => !absent r.1 && r.1 != r.2
    must (rs.all fun r => r.1 < r.2) "debug information" "a range ends before it starts"
    return rs

/-- Sort, and join ranges that touch. -/
def union (rs : List Range) : Array Range :=
  (rs.mergeSort fun a b => a.1 ≤ b.1).foldl (init := #[]) fun out r => match out.back? with
    | some l => if r.1 ≤ l.2 then out.pop.push (l.1,max l.2 r.2) else out.push r
    | none => #[r]

/-- Every address of `r` is in one of these ranges. -/
def covers (whole : Array Range) (r : Range) : Bool := whole.any fun w => w.1 ≤ r.1 && r.2 ≤ w.2

theorem covers_exact {whole : Array Range} {r : Range} (ok : covers whole r = true) {a : Nat} (low : r.1 ≤ a) (high : a < r.2) :
    ∃ w ∈ whole, w.1 ≤ a ∧ a < w.2 := by
  simp only [covers,Array.any_eq_true',Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨w,mem,lower,upper⟩ := ok
  exact ⟨w,mem,by omega,by omega⟩

/-- The names of a function: its own, or those of the entry that it completes. -/
def names (u : Piece) (d : Dwarf) (entries : Std.HashMap Nat Entry) : Nat → Entry → Check (List Name)
  | 0, _ => .ok []
  | fuel+1, e => do
    let own ← [0x6e,0x2007,0x03].filterMapM fun n => (e.get? [n]).mapM (u.text d)
    match e.get? [0x31,0x47] with
    | some (.entry p) => match entries[p]? with
      | some e => return own ++ (← names u d entries fuel e)
      | none => return own
    | _ => return own

/-- Whether the compiler made up this function, or the one it is a copy of. -/
def artificial (entries : Std.HashMap Nat Entry) (e : Entry) : Bool :=
  (e.get? [0x34]).isSome || match e.get? [0x31] with
    | some (.entry p) => (entries[p]?).any fun e => (e.get? [0x34]).isSome
    | _ => false

/-- Whether a compiler gives a function of this name the symbol `s`. It can add an
ending such as `.cold`, and GCC names constructors in general as `C4`. -/
def spells (n s : Name) : Bool :=
  hasPrefix s ((String.fromUTF8? n).getD "?") && (s.size == n.size || s.get! n.size == 46) ||
    s.size == n.size && (List.range n.size).any fun i => i > 0 && n.get! i == 52 && [67,68].contains (n.get! (i-1)) &&
      (List.range n.size).all fun j => j == i || n.get! j == s.get! j

/-- GCC leaves out the linkage name of some C++ functions, such as those that
depend on a local type. Their symbol has at least the plain name in it. -/
def spelled (known : List Name) (symbol : String) : Bool :=
  !(known.any fun n => hasPrefix n "_Z" || hasPrefix n "_R") && symbol.startsWith "_Z" && known.any fun n =>
    let n := text n
    let plain := ((n.splitOn "<").headD "").dropWhile (· == '~')
    n.startsWith "operator" || symbol.contains s!"{plain.toString.utf8ByteSize}{plain}"

structure Described where
  units : Nat := 0
  functions : Nat := 0
  /-- Functions that are not in the program. -/
  gone : Nat := 0

/-- A split unit and the file with the rest of it. -/
structure Split where
  name : String
  sections : List (Name × ByteArray)

/-- The index from addresses to units. -/
def Dwarf.index (d : Dwarf) : Check (Std.HashMap Nat (List Range)) := do
  let b := d.aranges
  let go : Read (Std.HashMap Nat (List Range)) := do
    let mut out : Std.HashMap Nat (List Range) := {}
    for _ in [:b.size] do
      let start ← get
      if start ≥ b.size then break
      let stop := start+4+(← fixed b 4)
      let _ ← fixed b 2
      let unit ← fixed b 4
      if (← fixed b 1) != 8 then throw (.unsupported "addresses that are not of 8 bytes")
      let _ ← fixed b 1
      set (CoreLink.Layout.alignUp ((← get)-start) 16+start)
      let mut ranges := out.getD unit []
      while (← get) < stop do
        let s ← fixed b 8
        let n ← fixed b 8
        if !absent s && n != 0 then ranges := (s,s+n)::ranges
      out := out.insert unit ranges
    return out
  return (← go.run 0).1

/-- Check that units, functions, the index and the symbol table agree. -/
def Context.surveyed (c : Context) (d : Dwarf) (splits : List Split) (sizes : Bool) : Check Described := do
  let part := "debug information"
  let (units,entries) ← d.units false
  let index ← d.index
  let mut code : Std.HashMap Nat (List Symbol) := {}
  for s in c.symbols do
    if (s.kind == 2 || s.kind == 10) && s.sect != 0 then code := code.insert s.value (s::code.getD s.value [])
  let runs := fun (r : Range) => (c.file.offset r.1 (r.2-r.1) 1).isSome
  let mut out : Described := {}
  for u in units do
    let whole := union (← u.code d d u.root)
    for r in whole do must (runs r) part s!"the compilation-unit range {r} is not code"
    -- The functions of a split unit are in another file.
    let name ← (u.root.get? [0x76,0x2130]).mapM (u.text d)
    let (d',functions,entries,u') ← match u.id, name with
      | some id, some name =>
        let name := text name
        let some s := splits.find? (·.name == name) | unsupported s!"missing compiler file {name}"
        let inner := Dwarf.of s.sections ".dwo"
        let (us,es) ← inner.units true
        let some v := us.find? (·.id == some id) | wrong part s!"{name} has the wrong split compilation unit"
        let v := {v with addresses := u.addresses, lists := if v.version == 5 then v.lists else u.lists, root := {v.root with
          values := v.root.values ++ u.root.values.filter fun (n,_) => n == 0x11}}
        pure (inner,v.functions,es,v)
      | _, _ => pure (d,u.functions,entries,u)
    out := {out with units := out.units+1}
    for f in functions do
      let has := (f.get? [0x11,0x55]).isSome
      if !has then continue
      let ranges ← u'.code d' d f
      let some first := ranges.head? | out := {out with gone := out.gone+1}; continue
      let known ← names u' d' entries 4 f
      let label := ((known.head?).map text).getD "a function"
      must (ranges.all (covers whole)) part s!"the compilation-unit range does not cover {label}"
      out := {out with functions := out.functions+1}
      let there := ranges.flatMap fun r => code.getD r.1 []
      -- Clang makes functions such as `__tls_init`, and gives some of them only an alias.
      if there.isEmpty || known.isEmpty || artificial entries f && known.all (hasPrefix · "__") then continue
      let good := there.filter fun s => known.any fun n =>
        let symbol := ((text s.name).splitOn "@").headD ""
        spells n symbol.toUTF8 || spelled known symbol
      must (!good.isEmpty) part s!"the subprogram {label} is at {first.1}, which has another name"
      must (!sizes || good.any fun s => s.size == 0 || ranges.any fun r => r.2-r.1 == s.size) part s!"the subprogram {label} has another size"
    if let some ranges := index[u.start]? then
      let indexed := union ranges
      must (whole.all (covers indexed)) part "the address index lacks code of its compilation unit"
      must (indexed.all fun r => !runs r || covers whole r) part "the address index has code of another compilation unit"
  return out

end SystemLink.Debug
