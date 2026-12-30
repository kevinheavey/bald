import MachoLinkMeaningCheck

/-! Find out where a finished image has each piece of its inputs, by following it from the names that it exports.
Nothing here is trusted, since `Link.check` decides whether the answer explains the file. -/
namespace MachoLink.Meaning
open CoreLink
open Std

namespace Seen
variable (x : Seen)

/-- The address behind a cell, if it is in this image. -/
def behind (cell : Nat) : Option Nat :=
  (x.words cell).findSome? fun | (0,.here t _) => some t | _ => none

/-- Where a call of an address ends up after stubs and thunks, if that is in this image. -/
def follow : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, a =>
    match (x.view.position a 6).bind (stubSlot x.bytes x.view.arch a) with
    | some (cell,_) => if x.cells cell then x.behind cell else some a
    | none =>
      if x.view.arch == .x64 then some a else
      match (x.view.position a Layout.thunkSize).bind (Thunks.target x.bytes a) with
      | some t => follow n t
      | none => match Link.jump x a with
        -- Bald fills the rest of a thunk with `brk`. A function can start with a jump of its own.
        | some t => if x.number (a+4) 8 == some 0xd4200000d4200000 then follow n t else some a
        | none => some a

/-- What a field of an instruction or number refers to, on its own. -/
def read (form : Reloc.Form) (a : Nat) : Option Int := do form.read (← x.number a form.width) a

end Seen

namespace Link
variable (l : Link)

/-- The pieces found so far, and those whose fields are still to be followed. -/
structure Search where
  place : HashMap Nat Nat := {}
  todo : List Nat := []

def Search.put (s : Search) (i : Nat) (a : Int) : Search :=
  if a < 0 || s.place.contains i then s else { place := s.place.insert i a.toNat, todo := i :: s.todo }

def Search.placed (l : Link) (s : Search) : Array (Option Nat) := (Array.range l.pieces.all.size).map (s.place[·]?)

/-- The target of a fixup with its addend is at an address. -/
def Search.aim (l : Link) (s : Search) (file : Nat) (e : Target × Int) (t : Int) (behind : Nat := 0) : Search :=
  match l.pieces.reach l.job.resolved file behind e with
  | none => s
  | some (i,offset) => s.put i (t-offset)

/-- Follow the fields of a piece. -/
def Search.follow (l : Link) (x : Seen) (s : Search) (i a : Nat) : Search := Id.run do
  let p := l.pieces.all[i]!
  let some file := p.file | return s
  let f := l.files[file]!
  let mut s := s
  -- `adrp` and what completes it, by what they refer to.
  let mut pages : List ((Nat × Target × Int) × Int) := []
  let mut lows : List ((Nat × Target × Int) × Int) := []
  for q in p.fixups do
    let some r := Reloc.rule f.arch q.kind | continue
    let here := a+q.offset
    let stored := (CoreLink.field p.data q.offset q.kind.width).toOption.getD 0
    let es := ends f q (p.address+q.offset) stored
    match es with
    | [e,m] =>
      let some v := x.read r.form here | continue
      let behind := p.behind f q
      let at_ := fun (s : Search) (e : Target × Int) => (l.pieces.reach l.job.resolved file behind e).bind fun (i,o) =>
        (s.place[i]?).map fun b => (b : Int)+o
      match at_ s m, at_ s e with
      | some b, none => s := s.aim l file e (v+b) behind
      | none, some b => s := s.aim l file m (b-v) behind
      | _, _ => pure ()
    | [e] =>
      match r.form with
      | .page =>
        -- Without this instruction, the register keeps the page of an earlier one.
        let from_ := if (x.number here 4) != some 0xd503201f then some here else
          (((l.hints[i]?).getD []).find? fun h => isPages h && h.2.getLast? == some q.offset).bind fun h => h.2.head?.map (a+·)
        let some from_ := from_ | continue
        if let some v := x.read .page from_ then
          if (x.number from_ 4).any (· &&& 0x9f000000 == 0x90000000) then pages := ((if r.reach == .address then 0 else 1,e),v) :: pages
      | .low => if let some v := x.read .low here then lows := ((if r.reach == .address then 0 else 1,e),v) :: lows
      | .number _ =>
        if let some t := x.behind here then s := s.aim l file e t
        else if p.flags%256 == 0x13 then
          -- A descriptor has an offset into the initial data.
          if let (some (first,_),some v,[]) := (x.template,x.number here 8,x.words here) then s := s.aim l file e (first+v)
      | _ =>
        let some t := x.read r.form here | continue
        match r.reach with
        | .address => s := s.aim l file e t
        | .call => if let some t := x.follow 4 (t-(if e.1 matches .symbol _ then e.2 else 0)).toNat then
            s := s.aim l file (e.1,if e.1 matches .symbol _ then 0 else e.2) t
        | _ =>
          let c := (t-e.2).toNat
          if x.cells c then
            if let some t := x.behind c then s := s.aim l file (e.1,0) t
          else s := s.aim l file (e.1,0) (t-e.2)
    | _ => pure ()
  for (key,page) in pages do
    for (key',low) in lows do
      if key == key' then
        let t := page+low
        if key.1 == 0 then s := s.aim l file key.2 t
        else
          if x.cells t.toNat then
            if let some t := x.behind t.toNat then s := s.aim l file key.2 t
          else s := s.aim l file key.2 t
  -- Optimized groups say it all by their effect.
  if let some at_ := x.view.position a p.size then
    for (_,offsets) in (l.hints[i]?).getD [] do
      let code := offsets.map fun o => (a+o,Relr.Elf.number x.bytes (at_+o) 4)
      let old := fun o => Relr.Elf.number p.data o 4
      let some effect := run (fixed x) code | continue
      let some q := p.fixups.find? fun q => some q.offset == offsets.head? | continue
      let last := offsets.getLastD 0
      let more : Int := if p.fixups.any (·.offset == last) then 0 else
        ((Reloc.scale (BitVec.ofNat 32 (old last))).elim 0 fun k => 2^k*Image.bits (old last) 10 12 : Nat)
      match effect with
      | .value _ ⟨none,t⟩ => s := s.aim l file (q.target,q.addend) t
      | .access _ _ ⟨none,t⟩ _ => s := s.aim l file (q.target,q.addend) (t-more)
      | _ => pure ()
  return s

/-- Follow all fields that are to be followed. -/
def Search.run (l : Link) (x : Seen) (functions : HashMap Nat (List Function)) : Nat → Search → Search
  | 0, s => s
  | n+1, s => match s.todo with
    | [] => s
    | i::rest =>
      let a := s.place.getD i 0
      let s := Search.follow l x { s with todo := rest } i a
      -- The unwinder finds the exception table and the personality function.
      let s := (functions.getD i []).foldl (init := s) fun s f =>
        match rowAt x.rows (a+f.offset) with
        | none => s
        | some r =>
          let s := match f.lsda, r.found.lsda with
            -- Merged functions share a table, wherever a symbol says that another one is.
            | some (k,o), some t => if l.unseen.contains k && s.place[k]? != some (t-o) then { s with place := s.place.erase k }.put k (t-o) else s.put k (t-o)
            | _, _ => s
          match f.personality.bind fun r => l.pieces.of l.job.resolved (l.job.resolved.home r), r.found.personality.bind x.behind with
          | some (k,o), some t => s.put k (t-o)
          | _, _ => s
      Search.run l x functions n s

/-- Whether an address may be that of a piece, by the bytes that no relocation changes. -/
def suits (x : Seen) (i a : Nat) : Bool :=
  let p := l.pieces.all[i]!
  decide (Placed x.view.sections.toList p a) && if p.data.size == 0 then (x.around a).any (·.zero) else match x.view.position a p.size with
    | none => false
    | some at_ =>
      let free := p.fixups.toList.flatMap (fun q => (q.offset-2,q.kind.width+2) :: []) ++ (((l.hints[i]?).getD []).flatMap (·.2)).map (·,4)
      Patch.wipe (x.bytes.extract at_ (at_+p.size)) free == Patch.wipe p.data free

/-- Whether the fields of a piece at that address agree with the places known so far. -/
def Search.agrees (l : Link) (x : Seen) (s : Search) (i a : Nat) : Bool :=
  (Search.follow l x {} i a).place.toList.all fun (j,b) =>
    let q := l.pieces.all[j]!
    if constant q then decide (Placed x.view.sections.toList q b) else (s.place[j]?).elim (decide (Placed x.view.sections.toList q b)) (· == b)

/-- Places for needed pieces that no reference leads to: beside their neighbours in the input, or else in gaps. -/
def Search.guess (l : Link) (x : Seen) (s : Search) : Search := Id.run do
  let mut s := s
  let asked := HashSet.ofList (l.job.asked l.pieces)
  let missing := (List.range l.pieces.all.size).filter fun i => !s.place.contains i && (l.root l.pieces.all[i]! || asked.contains i)
  if missing.isEmpty then return s
  -- Whether nothing else is there, as far as is known.
  let taken := ((l.spans { place := s.placed l }).filter (!·.constant)).mergeSort (fun s t => s.start ≤ t.start) |>.toArray
  let empty := fun (a n : Nat) =>
    let k := Read.lastBefore (taken[·]!.start) taken.size a
    n == 0 || (taken[k]?.all fun t => t.start+t.size ≤ a || a+n ≤ t.start) && taken[k+1]?.all fun t => a+n ≤ t.start || t.start+t.size ≤ a
  for i in missing ++ missing.reverse do
    if s.place.contains i then continue
    let p := l.pieces.all[i]!
    for (j,near) in [(i-1,decide (i > 0)),(i+1,true)] do
      if !near then continue
      let some q := l.pieces.all[j]? | continue
      if q.file != p.file || q.section_ != p.section_ then continue
      if let some b := s.place[j]? then
        let a := (b : Int)+p.start-q.start
        if a ≥ 0 && empty a.toNat p.size && l.suits x i a.toNat && s.agrees l x i a.toNat then s := s.put i a
        else
          let after := Layout.fit (b+q.size) p.start (max p.align 1)
          if j < i && empty after p.size && l.suits x i after && s.agrees l x i after then s := s.put i after
  let missing := missing.filter fun i => !s.place.contains i
  if missing.isEmpty then return s
  let spans := (l.spans { place := s.placed l }).mergeSort fun s t => s.start ≤ t.start
  for t in x.view.sections do
    let own := missing.filter fun i => (names l.pieces.all[i]!).contains (t.segment,t.name)
    if own.isEmpty then continue
    let within := spans.filter fun s => t.address ≤ s.start && s.start < t.address+t.size
    let mut gaps := []
    let mut at_ := t.address
    for w in within ++ [⟨t.address+t.size,0,0,false⟩] do
      if at_ < w.start then gaps := (at_,w.start) :: gaps
      at_ := max at_ (w.start+w.size)
    let mut open_ := gaps.reverse
    for i in own do
      let p := l.pieces.all[i]!
      let mut rest := []
      let mut found := false
      for (low,high) in open_ do
        if found then rest := (low,high) :: rest; continue
        let first := Layout.fit low p.start (max p.align 1)
        let step := max p.align 1
        let tries := if first+p.size ≤ high then min 4096 ((high-first-p.size)/step+1) else 0
        match (List.range tries).find? fun k => l.suits x i (first+step*k) && s.agrees l x i (first+step*k) with
        | some k =>
          s := s.put i (first+step*k : Nat)
          found := true
          rest := (first+step*k+p.size,high) :: (low,first+step*k) :: rest
        | none => rest := (low,high) :: rest
      open_ := rest.reverse
  return s

/-- Every cell by what it holds. -/
def cellsOf (x : Seen) : HashMap Words (List Nat) :=
  x.view.sections.toList.reverse.foldl (init := {}) fun m s =>
    if [6,7,0x14].contains s.type then (List.range (s.size/8)).reverse.foldl (init := m) fun m k =>
      let a := s.address+8*k
      let ws := match x.words a with
        | [] => [(0,.here ((x.number a 8).getD 0) 0),(9,default)]
        | ws => ws
      m.insert ws (a :: m.getD ws [])
    else m

/-- What each field uses, once every piece has its place. -/
def choose (x : Seen) (place : Array (Option Nat)) : Image := Id.run do
  let base := x.view.base
  let im : Image := { place }
  let cells := cellsOf x
  let mut known : HashMap (Referent × Option String) (List Nat) := {}
  let mut choices := Array.replicate l.pieces.all.size #[]
  let mut skipped := Array.replicate l.pieces.all.size []
  for i in [0:l.pieces.all.size] do
    let some a := im.at i | continue
    let p := l.pieces.all[i]!
    let some file := p.file | continue
    let mut own := #[]
    for q in p.fixups do
      let .symbol k := q.target | own := own.push {}; continue
      let some rule := Reloc.rule l.job.arch q.kind | own := own.push {}; continue
      if q.kind.minus.isSome then own := own.push {}; continue
      let r := l.job.resolved.referent file k
      -- An alias can stand for itself or for its target.
      let via := l.via file k
      let other := via.isSome && l.shared r via != l.shared r
      if rule.reach == .address then own := own.push { renamed := other && !l.shared r }; continue
      let here := a+q.offset
      let stored := (CoreLink.field p.data q.offset q.kind.width).toOption.getD 0
      let addend := Reloc.implicit l.job.arch q.kind.code rule.form stored+q.addend
      if rule.reach == .call then
        let t := (x.read rule.form here).map fun t => (t-addend).toNat
        own := own.push (if l.address im base r == t && (!l.shared r || other) then { renamed := l.shared r }
          else { stub := t, renamed := via.isSome && t.any fun t => !decide (l.Leads x im r 3 t) })
        continue
      let all ← match known[(r,via)]? with
        | some all => pure all
        | none => do
          let all := match l.job.resolved.home r with
            | .absolute v => cells.getD [(0,.here (v%2^64) 0),(9,default)] []
            | _ => (l.asks im base r 0 ++ if via.isSome then l.asks im base r 0 via else []).flatMap (cells.getD · [])
          known := known.insert (r,via) all
          pure all
      let word := (x.number here 4).getD 0
      let fits := fun (c : Nat) => match rule.form with
        | .page => word &&& 0x9f000000 == 0x90000000 && Reloc.Form.page.read word here == some (Reloc.Form.page.expects (c+addend))
        | .low => Reloc.isLoad (BitVec.ofNat 32 word) && Reloc.Form.low.read word here == some (Reloc.Form.low.expects (c+addend))
        | form => form.read word here == some (c+addend)
      let named := ((l.hints[i]?).getD []).findSome? fun h => if !h.2.contains q.offset then none else h.2.findSome? fun o => do
        let w ← x.number (a+o) 4
        let _ ← literal w
        return ((a+o : Nat)+4*extend 19 (Image.bits w 5 19)).toNat
      -- A load of a cell can have become the address itself.
      let direct := match rule.form with
        | .page => (l.address im base r).any fun t => Reloc.Form.page.read word here == some (Reloc.Form.page.expects t) &&
            word &&& 0x9f000000 == 0x90000000
        | .low => word &&& 0xffc00000 == 0x91000000
        | _ => (x.number (here-2) 1) == some 0x8d
      let c := match all.find? fits with
        | some c => some c
        | none =>
          if direct && rule.load then none
          -- With a hint, a load can name its cell itself. A hidden alias has a cell of its own only if a load needs it.
          else if via.isSome then (named.bind fun t => all.find? (· == t)).or
            (if other && l.shared r then all.find? (fun c => decide (l.Cell x im r c via)) else all.head?)
          else all.head?
      let renamed := via.isSome && match c with
        | some c => !decide (l.Cell x im r c)
        | none => l.shared r
      own := own.push (if rule.reach == .slot then { slot := c, renamed } else { thread := c, renamed })
    choices := choices.set! i own
    let hints := (l.hints[i]?).getD []
    if !hints.isEmpty then
      -- What each skipped instruction was follows from the page that the register holds.
      let pages := ((hints.filter isPages).filterMap fun h => match h.2 with | [first,o] => some (first,o) | _ => none).mergeSort
        fun g h => g.2 ≤ h.2
      let mut gone : List (Nat × Nat) := []
      for (first,o) in pages do
        if x.number (a+o) 4 != some 0xd503201f || (gone.lookup o).isSome then continue
        let old := Relr.Elf.number p.data o 4
        let w := (gone.lookup first).getD ((x.number (a+first) 4).getD 0)
        if old &&& 0x9f000000 != 0x90000000 || w &&& 0x9f000000 != 0x90000000 || w%32 != old%32 then continue
        -- The `adrp` of another group can be left out for a different reason.
        if hints.any fun g => !isPages g && g.2.contains o && (run (fixed x) (g.2.map fun o => (a+o,(x.number (a+o) 4).getD 0))).isSome then continue
        if let some page := Reloc.Form.page.read w (a+first) then
          if let .ok was := Reloc.Form.page.write (0x90000000+old%32) (a+o) page then gone := (o,was) :: gone
      skipped := skipped.set! i gone
  return { place, choices, skipped }

/-- Look for the pieces, starting from names. -/
def find (x : Seen) : Image := Id.run do
  let base := x.view.base
  let r := l.job.resolved
  let mut s : Search := {}
  let mut locals : HashMap String (List (Nat × Nat)) := {}
  for i in [0:l.pieces.all.size] do
    let p := l.pieces.all[i]!
    let some file := p.file | continue
    for k in p.symbols do
      let y := l.files[file]!.symbols[k]!
      if !y.external && !y.name.isEmpty then locals := locals.insert y.name ((i,y.value-p.address) :: locals.getD y.name [])
  let mut rows : HashMap String (List Nat) := {}
  let named := x.view.symbols.toList.filterMap (fun y => match y.place with
    | .inside _ a => some (y.name,a,y.external)
    | _ => none) ++ x.view.exports.toList.filterMap fun e => (View.value e.target).map (e.name,·,true)
  for (name,a,external) in named do
    if a == base then continue
    match l.pieces.of r (r.home (r.named name)) with
    -- A local symbol can be a hidden global one, or another of that name.
    | some (i,o) => if external || !locals.contains name then s := s.put i (a-o)
    | none => rows := rows.insert name (a :: rows.getD name [])
  for (name,as) in rows.toList do
    if let [a] := as.eraseDups then if let some [(i,o)] := locals[name]? then s := s.put i (a-o)
  if l.job.options.kind == .program then
    if let some (.main a _) := x.view.entry then
      if let (some (i,o),some a) := (l.pieces.of r (r.home (r.named l.job.options.entry)),x.follow 4 a) then s := s.put i (a-o)
  for (type,_) in [(9,0),(0xa,0)] do
    for ((p,file,q),ws) in (l.runs type).zip (called x type) do
      if let [(0,.here t _)] := ws then
        for e in ends l.files[file]! q (p.address+q.offset) ((CoreLink.field p.data q.offset 8).toOption.getD 0) do s := s.aim l file e t
  let fuel := 4*l.pieces.all.size+16
  let functions := l.pieces.functions.foldl (init := {}) fun (m : HashMap Nat (List Function)) f => m.insert f.piece (f :: m.getD f.piece [])
  s := s.run l x functions fuel
  for _ in [0:4] do
    let before := s.place.size
    s := (s.guess l x).run l x functions fuel
    if s.place.size == before then break
  return l.choose x (s.placed l)

end Link
end MachoLink.Meaning
