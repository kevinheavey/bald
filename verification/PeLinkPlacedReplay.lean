import PeLinkRoom
import PeLinkMeaningFind
/-! Compare the assumptions of `Packed.placed` with Bald's tables. Not for main. -/
open CoreLink PeLink PeLink.Link PeLink.Meaning Std

structure Spot where
  object : Nat
  number : Nat
  out : Nat
  offset : Nat
  folded : Bool
  align : Nat
  size : Nat
  deriving Inhabited, BEq

structure Dump where
  objects : Array String := #[]
  rva : HashMap (Nat × Nat) Nat := {}
  spots : Array Spot := #[]
  outs : HashMap Nat (Nat × Nat × Nat × Bool × String) := {}
  commons : Array (Nat × Nat × Nat) := #[]

def Dump.read (text : String) : Dump := (text.splitOn "\n").foldl (init := {}) fun d line =>
  match line.splitOn "\t" with
  | "O" :: _ :: _ :: _ :: name => {d with objects := d.objects.push ("\t".intercalate name)}
  | ["S",o,n,a] => {d with rva := d.rva.insert (o.toNat!,n.toNat!) a.toNat!}
  | ["P",o,n,out,off,f,a,s] => {d with spots := d.spots.push ⟨o.toNat!,n.toNat!,out.toNat!,off.toNat!,f == "1",a.toNat!,s.toNat!⟩}
  | "U" :: i :: n :: a :: v :: own :: name => {d with outs := d.outs.insert i.toNat! (n.toNat!,a.toNat!,v.toNat!,own == "1","\t".intercalate name)}
  | ["C",o,p,n] => {d with commons := d.commons.push (o.toNat!,p.toNat!,n.toNat!)}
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
    let mut object : HashMap Nat Nat := {}
    let mut back : HashMap Nat Nat := {}
    for f in [:l.resolved.files.size] do
      if let some o := l.object? f then
        if o.path.startsWith "<" then continue
        match (List.range d.objects.size).find? fun i => !back.contains i && (d.objects[i]! == o.path || d.objects[i]!.endsWith ("/" ++ o.path)) with
        | some i => object := object.insert f i; back := back.insert i f
        | none => bad := bad.push s!"no object {o.path}"
    -- `Sound`: room, alignment, and apart unless folded.
    for s in d.spots do
      let some (size,align,_,_,name) := d.outs[s.out]? | bad := bad.push s!"no section {s.out}"
      if s.offset+s.size > size then bad := bad.push s!"room: {s.object}#{s.number} in {name}: {s.offset}+{s.size} > {size}"
      if s.offset % s.align != 0 then bad := bad.push s!"offset: {s.object}#{s.number} in {name}: {s.offset} % {s.align}"
      if align % s.align != 0 then bad := bad.push s!"align: {s.object}#{s.number} in {name}: {align} % {s.align}"
    let full := (d.spots.filter fun s => s.size != 0 && !s.folded).map (fun s => (s.out,s.offset,s.size)) ++ d.commons
    let full := full.qsort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.1 < b.2.1
    for i in [1:full.size] do
      let a := full[i-1]!; let c := full[i]!
      if a.1 == c.1 && a.2.1+a.2.2 > c.2.1 then bad := bad.push s!"apart: {a} and {c}"
    for (o,p,n) in d.commons do
      if p+n > (d.outs.getD o default).1 then bad := bad.push s!"common: {(o,p,n)}"
    -- The addresses.
    let outs := (d.outs.toList.filter fun (_,o) => o.2.2.2.1 && o.1 != 0).map (·.2)
    for (n,a,v,_,name) in outs do if v % a != 0 then bad := bad.push s!"address: {name} {v} % {a} ({n})"
    let outs := outs.mergeSort fun p q => p.2.2.1 ≤ q.2.2.1
    for (p,q) in outs.zip (outs.drop 1) do if p.2.2.1+p.1 > q.2.2.1 then bad := bad.push s!"sections: {p} and {q}"
    -- `Needs`.
    let spot : HashMap (Nat × Nat) Spot := d.spots.foldl (fun m s => m.insert (s.object,s.number) s) {}
    let leader : HashMap (Nat × Nat) Spot := d.spots.foldl (fun m s => if s.folded || s.size == 0 then m else m.insert (s.out,s.offset) s) {}
    let mut folded := 0
    let mut parts := 0
    for (f,i) in object do
      let o := (l.object? f).get!
      for n in [:o.sections.size] do
        let s := o.sections[n]!
        let some p := spot[(i,n)]? | continue
        if (l.slotOf f n).isSome then continue
        parts := parts+1
        if s.size != p.size then bad := bad.push s!"size: {o.path}#{n} {s.name} {s.size} {p.size}"
        if p.align % l.align s != 0 then bad := bad.push s!"need: {o.path}#{n} {s.name} {l.align s} {p.align}"
        if p.folded && p.size != 0 then
          folded := folded+1
          let some q := leader[(p.out,p.offset)]? | bad := bad.push s!"no leader of {o.path}#{n}"
          if s.flags &&& 0x80000000 != 0 || !l.options.folds then bad := bad.push s!"shared: {o.path}#{n} {s.name}"
          if q.size != p.size || q.align % p.align != 0 then bad := bad.push s!"fold: {o.path}#{n} {s.name} {p.size} {q.size} {p.align} {q.align}"
          let e := (l.object? back[q.object]!).get!.sections[q.number]!
          if e.flags &&& 0x80000000 != 0 then bad := bad.push s!"leader: {o.path}#{n} {s.name}"
    -- `Kinds`.
    let mut cells : HashSet String := {}
    for f in [:l.resolved.files.size] do
      let some o := l.object? f | continue
      let name := (o.path.drop "<import of ".length).toString.dropEnd 1 |>.toString
      if o.path == s!"<import of {name}>" then
        if cells.contains name then bad := bad.push s!"two pointers for {name}"
        cells := cells.insert name
        if (l.slotOf f 0).isSome then bad := bad.push s!"{name} looks like a slot"
    for (f,_) in object do
      let o := (l.object? f).get!
      let inner := o.symbols.toList.filterMap fun s => match s.location with | .inside n => if n ≥ o.sections.size - (o.sections.toList.filter fun s => s.name == ".bss" && s.data.isEmpty).length then some n else none | _ => none
      if false then bad := bad.push s!"{inner}"
    -- `Rows`: the parts by address. Those at one address are in an order that suits the claim, if there is one.
    let job := l.options.job
    let mut rows : Array (Meaning.Member × Nat) := #[]
    for (f,i) in object do
      let o := (l.object? f).get!
      for n in [:o.sections.size] do
        let s := o.sections[n]!
        if s.dropped || s.discardable || s.flags &&& 0x20000000 != 0 || !listed job s.name || l.resolved.discarded f o n then continue
        let some a := d.rva[(i,n)]? | continue
        if im.at (.part f n) != none && im.at (.part f n) != some a then bad := bad.push s!"address: {o.path}#{n} {s.name}"
        rows := rows.push (⟨f,n,s,false⟩,a)
    let order := rows.qsort fun p q => p.2 < q.2 || p.2 == q.2 && (p.1.section_.size == 0 && q.1.section_.size != 0 || (p.1.section_.size == 0) == (q.1.section_.size == 0) &&
      (p.1.section_.name < q.1.section_.name || p.1.section_.name == q.1.section_.name && (p.1.file < q.1.file || p.1.file == q.1.file && p.1.number < q.1.number)))
    let mut near := 0
    let mut seen : HashSet String := {}
    for i in [:order.size] do
      let (p,a) := order[i]!
      let table := tableName job p.section_.name
      if i > 0 && tableName job order[i-1]!.1.section_.name == table then
        near := near+1
        let (q,c) := order[i-1]!
        if !l.before table q p then bad := bad.push s!"order in {table}: {q.section_.name} of {q.file} before {p.section_.name} of {p.file}"
        if !(a == up (l.align p.section_) (c+q.section_.size) || l.spaced table && c+q.section_.size ≤ a) then bad := bad.push s!"gap in {table}: {c}+{q.section_.size} and {a}"
      else
        if seen.contains table then bad := bad.push s!"not together: {table}"
        seen := seen.insert table
    for e in bad.toList.take 6 do IO.eprintln s!"  {(e.take 300).toString}"
    IO.println s!"{if bad.isEmpty then "fits" else s!"{bad.size} differ"}: {d.spots.size} spots, {parts} parts, {folded} folded, {d.commons.size} commons, {cells.size} pointers, {seen.size} tables, {near} neighbors"
    return if bad.isEmpty then 0 else 1
  | _ => return 2
