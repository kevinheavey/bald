import PeLinkRebase
/-! Compare a dump of Bald's tables with the image that its file explains. -/
open CoreLink PeLink PeLink.Link PeLink.Meaning Std

structure Dump where
  objects : Array (String × Nat × Nat) := #[]
  parts : HashMap (Nat × Nat) Nat := {}
  targets : HashMap (Nat × Nat) (Bool × Nat × String) := {}
  slots : HashMap String Nat := {}
  jumps : HashMap String Nat := {}
  moves : HashMap Nat (List Nat) := {}
  head : ByteArray := .empty
  length : Nat := 0

def Dump.read (text : String) : Dump := (text.splitOn "\n").foldl (init := {}) fun d line =>
  match line.splitOn "\t" with
  | "O" :: _ :: n :: k :: name => {d with objects := d.objects.push ("\t".intercalate name,n.toNat!,k.toNat!)}
  | ["S",o,n,a] => {d with parts := d.parts.insert (o.toNat!,n.toNat!) a.toNat!}
  | "T" :: o :: k :: a :: v :: name => {d with targets := d.targets.insert (o.toNat!,k.toNat!) (a == "1",v.toNat!,"\t".intercalate name)}
  | ["I",a,name] => {d with slots := d.slots.insert name a.toNat!}
  | ["B",a,k] => {d with moves := d.moves.insert a.toNat! (k.toNat! :: d.moves.getD a.toNat! []), length := d.length+1}
  | "H" :: bytes => {d with head := .mk (bytes.map (·.toNat!.toUInt8)).toArray}
  | ["J",a,name] => {d with jumps := d.jumps.insert name a.toNat!}
  | _ => d

def main : List String → IO UInt32
  | dump :: path :: linker :: args => do
    let d := Dump.read (← IO.FS.readFile dump)
    let g ← Call.load (m := IO) ⟨linker,((← IO.getEnv "LIB").getD "").splitOn ";" |>.filter (!·.isEmpty),args⟩ true
    let l := g.link
    let b ← IO.FS.readBinFile path
    let ⟨(v,r),_⟩ ← CoreLink.get (examine b)
    let x ← CoreLink.get (output b v r)
    let im := (find l x).im
    let mut bad : Array String := #[]
    let mut counts := (0,0,0,0)
    -- Objects by name, the first that is not taken yet.
    let mut object : HashMap Nat Nat := {}
    let mut taken : HashSet Nat := {}
    for f in [:l.resolved.files.size] do
      if let some o := l.object? f then
        if o.path.startsWith "<" then continue
        match (List.range d.objects.size).find? fun i => !taken.contains i && (d.objects[i]!.1 == o.path || d.objects[i]!.1.endsWith ("/" ++ o.path)) with
        | some i => object := object.insert f i; taken := taken.insert i
        | none => bad := bad.push s!"no object {o.path} among {d.objects.map (·.1)}"
    for (f,i) in object do
      let o := (l.object? f).get!
      let (_,sections,rows) := d.objects[i]!
      if rows != o.symbols.size then bad := bad.push s!"{o.path}: {rows} and {o.symbols.size} symbols"
      if sections > o.sections.size then bad := bad.push s!"{o.path}: {sections} and {o.sections.size} sections"
      for n in [:sections] do
        let t : Thing := if (l.slotOf f n).isSome then .slot f n else .part f n
        if let some a := im.at t then
          counts := {counts with fst := counts.1+1}
          let left := d.parts[(i,n)]? == none && (l.pointer? f n).any fun slot => im.at slot == some a
          if !left && d.parts[(i,n)]? != some a && !(o.sections[n]!.size == 0) then bad := bad.push s!"{o.path}#{n}: {a} and {d.parts[(i,n)]?}"
    let mut names : HashMap String (Bool × Nat) := {}
    for ((i,k),(absolute,value,name)) in d.targets do
      let some (f,_) := object.toList.find? (·.2 == i) | continue
      let o := (l.object? f).get!
      let s := o.symbols[k]!
      if s.name != name then bad := bad.push s!"{o.path}: symbol {k} is {name} and {s.name}"
      if s.isGlobal then
        if let some old := names[name]? then
          if old != (absolute,value) then bad := bad.push s!"{name} is {old} and {(absolute,value)}"
        names := names.insert name (absolute,value)
      counts := {counts with snd.fst := counts.2.1+1}
      match l.referent f k with
      | .error e => counts := {counts with snd.snd.fst := counts.2.2.1+1}; if (im.place.toList.any fun (t,_) => match t with
          | .part g n => g == f && (l.section? g n).any (·.fixups.any (·.target == k))
          | _ => false) then bad := bad.push s!"{o.path}: {name}: {e}"
      | .ok (.number n) => if (absolute,value) != (true,n) then bad := bad.push s!"{o.path}: {name} is the number {n} and {(absolute,value)}"
      | .ok (.place t offset) => if let some a := im.at t then
          counts := {counts with snd.snd.snd := counts.2.2.2+1}
          if (absolute,value) != (false,a+offset) then bad := bad.push s!"{o.path}: {name} is {a+offset} and {(absolute,value)}"
      | .ok (.imported t) => if let some a := im.at t then
          if (absolute,value) != (false,a) then bad := bad.push s!"{o.path}: {name} is imported at {a} and {(absolute,value)}"
    for f in [:l.resolved.files.size] do
      if let some (.import i) := l.resolved.files[f]? then
        if let some a := im.at (.slot f 0) then if d.slots[i.symbol]? != some a then bad := bad.push s!"slot {i.symbol}: {a} and {d.slots[i.symbol]?}"
        if let some a := im.at (.jump f) then if d.jumps[i.symbol]? != some a then bad := bad.push s!"jump {i.symbol}: {a} and {d.jumps[i.symbol]?}"
    -- `Covered` and `Collected`.
    let mut fields := 0
    let mut needs : HashMap Nat Bool := {}
    for f in [:l.resolved.files.size] do
      let some o := l.object? f | continue
      for n in [:o.sections.size] do
        let s := o.sections[n]!
        let some at_ := im.at (.part f n) | continue
        if s.fixups.isEmpty then continue
        let name := (o.path.drop "<import of ".length).toString.dropEnd 1 |>.toString
        if !(object.contains f) && !(o.path == s!"<import of {name}>" && s.fixups.all (·.target == 1)) then bad := bad.push s!"{o.path}: not covered"
        if ((l.pointer? f n).any fun slot => im.at slot == some at_) || s.size == 0 then continue
        let ruled := s.fixups.toList.filter fun q => match l.rule? q with | .ok none => false | _ => true
        if ruled.any (·.offset ≥ s.size) || s.fixups.any (·.offset ≥ s.size) then bad := bad.push s!"{o.path}: a field outside"
        if (HashSet.ofList (ruled.map (·.offset))).size != ruled.length then bad := bad.push s!"{o.path}#{n}: two fields at one offset"
        for q in s.fixups do
          if q.target ≥ o.symbols.size then bad := bad.push s!"{o.path}: symbol"
          let .ok (some rule) := l.rule? q | continue
          if l.lists f q then continue
          let some r := (l.referent f q.target).toOption | bad := bad.push s!"{o.path}: no meaning"
          let p := at_+q.offset
          fields := fields+1
          let found := d.moves.getD p []
          let need := match Meant.rebase rule (match r with | .number n => .number n | _ => .address 0) with | .ok (some _) => true | _ => false
          if needs.getD p need != need then bad := bad.push s!"{o.path}#{n}+{q.offset}: folded with another"
          needs := needs.insert p need
          match Meant.rebase rule (match r with | .number n => .number n | _ => .address 0) with
          | .error e => bad := bad.push s!"{o.path}: {e}"
          | .ok none => if !found.isEmpty then bad := bad.push s!"{o.path}#{n}+{q.offset}: listed as {found}"
          | .ok (some k) => if !found.contains k then bad := bad.push s!"{o.path}#{n}+{q.offset}: {k} is not in {found}"
    if !v.fixed then
      let there := v.relocations.toList
      for (p,k) in there do if !(d.moves.getD p []).contains k then bad := bad.push s!"{p} is not listed"
      let loaded := HashSet.ofList there
      for (p,ks) in d.moves do for k in ks do if !loaded.contains (p,k) then bad := bad.push s!"{p} is not loaded"
      if there.length != d.length then bad := bad.push s!"{d.length} listed, {there.length} loaded"
    -- `Finished` of the headers.
    let pe := Relr.Elf.number d.head 60 4
    let count := Relr.Elf.number d.head (pe+6) 2
    let table := pe+24+Relr.Elf.number d.head (pe+20) 2
    let mut later := 0
    for i in [:table+40*count] do
      if Relr.Elf.bytes b i != Relr.Elf.bytes d.head i then
        later := later+1
        if !(pe+8 ≤ i && i < pe+20 || pe+88 ≤ i && i < pe+92 || table ≤ i && (i-table)%40 < 8) then bad := bad.push s!"header byte {i} changed (pe {pe})"
    for e in bad.toList.take 6 do IO.eprintln s!"  {(e.take 300).toString}"
    IO.println s!"{if bad.isEmpty then "fits" else s!"{bad.size} differ"}: {counts.1} sections, {counts.2.1} targets, {counts.2.2.1} without meaning, {counts.2.2.2} compared, {fields} fields, {d.length} moves, {later} header bytes changed"
    return if bad.isEmpty then 0 else 1
  | _ => return 2
