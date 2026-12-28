import LinkRelocatableFiles
import SystemLinkCompareDebugFields
import SystemLinkCompareDebugHeaders

/-! Check the output of `-r`: an object that means the same to a later link as its
inputs do. Section and symbol numbers, the order of records, and which sections of one
name are joined have no meaning. -/
namespace SystemLink.Debug.Partial
open LinkObjects Relr.Elf LinkEdit LinkFinish LinkRelocatable

/-- What a symbol or relocation leads to. -/
inductive Goal where
  | name (n : Name) (after : Nat)
  /-- A position in a section of the output. -/
  | at_ (section_ inside : Nat)
  /-- A string or constant of a merged section, and the distance from there. -/
  | constant (section_ : Nat) (value : ByteArray) (after : Nat)
  | absolute (value : Nat)
  /-- Unwind records, which linkers rearrange. -/
  | frames
  | nothing
  deriving DecidableEq, Hashable

def Goal.show : Goal → String
  | .name n a => s!"{text n}+{a}"
  | .at_ t p => s!"offset {p} of section {t+1}"
  | .constant _ v a => s!"\"{text v}\"+{a}"
  | .absolute v => s!"the number {v}"
  | .frames => "unwind records"
  | .nothing => "nothing"

/-- Where an input section is. -/
inductive Spot where
  | whole (x : Slot)
  | merged (out : Nat)
  | frames
  deriving Inhabited

abbrev Spots := Std.HashMap Key Spot

def codeSection (s : LinkEdit.Section) : Bool := s.flags &&& 4 != 0

/-- Instructions without effect, as assemblers and linkers use for padding. -/
partial def idle (b : ByteArray) (p stop : Nat) : Bool :=
  if p ≥ stop then true else
    let rec first (p : Nat) : Nat := if p < stop && [0x66,0x2e].contains (b.get! p).toNat then first (p+1) else p
    let q := first p
    if q ≥ stop then false
    else if [0x90,0xcc].contains (b.get! q).toNat then idle b (q+1) stop
    else if q+3 ≤ stop && b.get! q == 0x0f && b.get! (q+1) == 0x1f then
      match [(0x00,3),(0x40,4),(0x44,5),(0x80,7),(0x84,8)].find? (·.1 == (b.get! (q+2)).toNat) with
      | some (_,n) => q+n ≤ stop && (List.range (n-3)).all (fun i => b.get! (q+3+i) == 0) && idle b (q+n) stop
      | none => false
    else false

/-- What is between two inputs says nothing. -/
def spare (t : LinkEdit.Section) (p stop : Nat) : Bool :=
  t.kind == 8 || (List.range (stop-p)).all (fun i => t.data.get! (p+i) == 0) || codeSection t && idle t.data p stop

/-- The input section `s` is in its slot. -/
def Held (x : Slot) (s t : LinkEdit.Section) : Prop :=
  t.name = s.name ∧ x.base % max 1 s.align = 0 ∧ t.align % max 1 s.align = 0 ∧ x.base+s.size ≤ t.size ∧
    (if s.kind = 8 then t.kind = 8 ∨ (List.range s.size).all (fun i => t.data.get! (x.base+i) == 0) = true
      else t.kind = s.kind ∧ t.data.extract x.base (x.base+s.size) = s.data)

instance : Decidable (Held x s t) := by unfold Held; infer_instance

structure Pair where
  inputs : Array Object
  output : Object
  spots : Spots
  /-- Debug information about a dropped copy of a group can also lead to the copy that
  stays. By input, section and offset. -/
  other : Std.HashMap (Nat × Nat × Nat) Goal := {}

def Pair.section? (c : Pair) (k : Key) : Option LinkEdit.Section := (c.inputs[k.1]?).bind (·.sections[k.2]?)
def Pair.target (c : Pair) (t : Nat) : LinkEdit.Section := c.output.sections.getD t default

/-- The string or constant at a position, up to its end. -/
def constantAt (s : LinkEdit.Section) (inside : Nat) : Option ByteArray :=
  let step := max 1 s.stride
  (constantSize s (inside/step*step) step).bind fun n => part s.data inside (inside/step*step+n-inside)

private def seek (merged : Std.HashSet Nat) (o : Object) (k : Nat) (s : Symbol) (addend : Nat) : Goal :=
  let (inside,after) := if s.kind == 3 then ((s.value+addend)%2^64,0) else (s.value,addend%2^64)
  match (if merged.contains k then (o.sections[k]?).bind (constantAt · inside) else none) with
  | some v => .constant k v after
  | none => .at_ k ((inside+after)%2^64)

/-- The meaning of a symbol of the output with an addend. -/
def Pair.found (c : Pair) (merged frames : Std.HashSet Nat) (sym addend : Nat) (place : Bool := false) : Goal :=
  match c.output.symbols[sym]? with
  | none => .nothing
  | some s =>
    if sym == 0 then .nothing
    else if !s.isLocal && !place then .name s.name (addend%2^64)
    else if s.sect == LinkEdit.absolute then .absolute ((s.value+addend)%2^64)
    else if reserved s.sect then .nothing
    else if frames.contains (s.sect-1) then .frames
    else if let some (_,sig,_) := (c.target (s.sect-1)).group then .name (signature c.output sig) 0
    else seek merged c.output (s.sect-1) s addend

/-- The meaning of a symbol of an input, in terms of the output. -/
def Pair.wanted (c : Pair) (i sym addend : Nat) (place : Bool := false) : Check Goal := do
  let some o := c.inputs[i]? | unsupported "missing input"
  let some s := o.symbols[sym]? | unsupported "bad relocation symbol"
  if sym == 0 then return .nothing
  if !s.isLocal && !place then return .name s.name (addend%2^64)
  if s.sect == LinkEdit.absolute then
    -- The definition was in a dropped copy of a group.
    return if s.name.isEmpty then .nothing else .absolute ((s.value+addend)%2^64)
  if reserved s.sect then return .nothing
  if let some (_,sig,_) := (o.sections[s.sect-1]?).bind (·.group) then return .name (signature o sig) 0
  match c.spots[(i,s.sect-1)]? with
  | some (.whole x) => return .at_ x.out ((x.base+s.value+addend)%2^64)
  | some .frames => return .frames
  | some (.merged t) =>
    let some d := o.sections[s.sect-1]? | unsupported "bad symbol section"
    match seek (({} : Std.HashSet Nat).insert (s.sect-1)) o (s.sect-1) s addend with
    | .constant _ v after => return .constant t v after
    | _ => unsupported s!"a reference into {text d.name} that is not to a constant"
  | none => wrong "section headers" s!"missing {((o.sections[s.sect-1]?).map (text ·.name)).getD "section"}"

/-- The signature of the group that each section is in. -/
def groupsOf (o : Object) : Std.HashMap Nat Name :=
  o.sections.foldl (init := {}) fun m s => match s.group with
    | some (_,sig,ms) => ms.foldl (fun m k => m.insert k (signature o sig)) m
    | none => m

/-! ## Places -/

/-- Where each input section starts, for a linker with its own order in each output
section. Names that occur once say so. Otherwise it is where the same bytes are. -/
def arranged (os : Array Object) (out : Object) (candidates : Key → List Nat) : Std.HashMap Key Slot := Id.run do
  let once := fun (o : Object) (m : Std.HashMap Name (Option (Nat × Nat × Nat))) (i : Nat) =>
    o.symbols.foldl (init := m) fun m s =>
      if s.name.isEmpty || reserved s.sect then m
      else m.insert s.name (if m.contains s.name then none else some (i,s.sect-1,s.value))
  let theirs := once out {} 0
  let mut ours := {}
  for h : i in [:os.size] do ours := once os[i] ours i
  let mut found : Std.HashMap Key Slot := {}
  for (name,row) in ours.toList do
    let some (i,k,v) := row | continue
    let some (some (_,t,w)) := theirs[name]? | continue
    if (candidates (i,k)).contains t && v ≤ w then found := found.insertIfNew (i,k) ⟨t,w-v⟩
  let left := os.toList.zipIdx.flatMap fun (o,i) => (o.sections.toList.zipIdx.map fun (s,k) => ((i,k),s)).filter fun (key,s) =>
    !(found.contains key || s.group.isSome || special s || isFrame s)
  -- Jump tables are zeros with relocations.
  let sites : Std.HashMap (Nat × Nat) Reloc := out.sections.toList.zipIdx.foldl (init := {}) fun m (t,k) =>
    t.relocs.foldl (init := m) fun m r => if r.kind == 0 then m else m.insert (k,r.offset) r
  let alike := fun (spots : Spots) (i : Nat) (s : LinkEdit.Section) (t p : Nat) =>
    let c : Pair := {inputs := os, output := out, spots}
    s.relocs.all fun r => r.kind == 0 || match sites[(t,p+r.offset)]? with
      | none => false
      | some r' => r'.kind == r.kind && match c.wanted i r.sym r.addend with
        | .ok goal => goal == .nothing || goal == c.found {} {} r'.sym r'.addend
        | .error _ => true
  -- A placed section leads to the others that it uses.
  let follow := fun (start : Std.HashMap Key Slot) (first : List Key) => Id.run do
    let mut found := start
    let mut queue := first
    for _ in [:left.length+first.length+1] do
      let next := queue
      queue := []
      if next.isEmpty then break
      for (i,k) in next do
        let some x := found[(i,k)]? | continue
        let some o := os[i]? | continue
        for r in (o.sections.getD k default).relocs do
          let some s := o.symbols[r.sym]? | continue
          if !s.isLocal || r.sym == 0 || reserved s.sect || found.contains (i,s.sect-1) then continue
          let some r' := sites[(x.out,x.base+r.offset)]? | continue
          let .at_ t p := ({inputs := os, output := out, spots := {}} : Pair).found {} {} r'.sym r'.addend | continue
          let base := (p+2^64-(s.value+r.addend)%2^64)%2^64
          if (candidates (i,s.sect-1)).contains t then
            found := found.insert (i,s.sect-1) ⟨t,base⟩
            queue := (i,s.sect-1)::queue
    return found
  found := follow found (found.toList.map (·.1))
  -- The larger a section is, the fewer places have its bytes. Tables lead to code.
  for ((i,k),s) in left.mergeSort fun a b => if codeSection a.2 == codeSection b.2 then b.2.size ≤ a.2.size else codeSection a.2 do
    if found.contains (i,k) then continue
    let spots : Spots := found.fold (init := {}) fun m key x => m.insert key (.whole x)
    let mut taken : Std.HashMap Nat (List (Nat × Nat)) := {}
    for ((i,k),x) in found.toList do
      let size := ((os[i]?).bind (·.sections[k]?)).elim 0 (·.size)
      if size > 0 then taken := taken.insert x.out ((x.base,x.base+size)::taken.getD x.out [])
    let step := max 1 s.align
    for t in candidates (i,k) do
      let d := out.sections.getD t default
      let rows := (taken.getD t []).mergeSort fun a b => a.1 ≤ b.1
      let holes := ((0,0)::rows).zip (rows.map (·.1) ++ [d.size])
      let spot := holes.findSome? fun ((_,first),stop) =>
        let first := (first+step-1)/step*step
        if first+s.size > stop then none else
          (List.range (if d.kind == 8 then 1 else (stop-s.size-first)/step+1)).findSome? fun n =>
            if decide (Held ⟨t,first+n*step⟩ s d) && alike spots i s t (first+n*step) then some (first+n*step) else none
      let some p := spot | continue
      found := found.insert (i,k) ⟨t,p⟩
      found := follow found [(i,k)]
      break
  return found

/-- Each output section is its inputs in order, with nothing but padding between them.
With `free`, they can have any order. Linkers can also merge equal strings and constants. -/
def places (os : Array Object) (out : Object) (free : Bool) : Check (Spots × Std.HashSet Nat) := do
  let part := "section contents"
  let mut spots : Spots := {}
  let mut merged : Std.HashSet Nat := {}
  let mut ends : Array Nat := out.sections.map fun _ => 0
  let mut used : Std.HashMap Nat (List LinkEdit.Section) := {}
  let mut byName : Std.HashMap (Name × Option Name) (List Nat) := {}
  let outer := groupsOf out
  for (t,k) in out.sections.toList.zipIdx.reverse do
    if t.group.isSome || special t then continue
    let key := (t.name,outer[k]?)
    byName := byName.insert key (k::byName.getD key [])
  -- Decide first which outputs are merged: they are not their inputs in a row.
  let mut whole : Std.HashMap (Name × Option Name) (ByteArray × List LinkEdit.Section) := {}
  for o in os do
    let inner := groupsOf o
    for (s,k) in o.sections.toList.zipIdx do
      if s.flags &&& 0x10 == 0 || s.size == 0 || special s then continue
      let key := (s.name,inner[k]?)
      let (b,ss) := whole.getD key (.empty,[])
      whole := whole.insert key (pad b (max 1 s.align) ++ s.data,s::ss)
  let mut pooled : Std.HashMap (Name × Option Name) Nat := {}
  for (key,b,ss) in whole.toList do
    let ks := (byName.getD key []).filter fun k => (out.sections.getD k default).flags &&& 0x10 != 0
    let [k] := ks | continue
    let t := out.sections.getD k default
    if t.data == b then continue
    let pieces := fun (s : LinkEdit.Section) => Id.run do
      let mut found : Array Name := #[]
      let mut p := 0
      for _ in [:s.size] do
        if p ≥ s.size then break
        match constantSize s p (max 1 s.stride) with
        | none => return none
        | some m =>
          found := found.push (s.data.extract p (p+m))
          p := p+max m 1
      return some found
    let some have_ := pieces t | wrong part s!"unterminated string in {text t.name}"
    let mut want : Std.HashSet Name := {}
    for s in ss do
      let some ps := pieces s | unsupported s!"unterminated string in {text s.name}"
      must (t.align % max 1 s.align == 0 && t.stride == s.stride && t.flags &&& 0x30 == s.flags &&& 0x30) part s!"{text t.name} has another alignment or type"
      want := want.insertMany ps
    let known := Std.HashSet.ofArray have_
    -- An aligned string has zeros in front of it, which are empty strings.
    must (have_.all fun n => want.contains n || n.data.all (· == 0)) part s!"{text t.name} has a constant of no input"
    must (want.all known.contains) part s!"{text t.name} lacks a constant of the inputs"
    merged := merged.insert k
    pooled := pooled.insert key k
  let mut work : List (Key × Name × Option Name) := []
  for h : i in [:os.size] do
    let inner := groupsOf os[i]
    for (s,k) in os[i].sections.toList.zipIdx do
      if !(s.group.isSome || special s) then work := ((i,k),s.name,inner[k]?)::work
  work := work.reverse
  let mut fixed : Std.HashMap Key Slot := {}
  if free then
    let keys := Std.HashMap.ofList work
    fixed := arranged os out fun k => ((keys[k]?).bind fun key => if pooled.contains key then none else byName[key]?).getD []
    let start := fixed
    work := work.mergeSort fun a b => ((start[a.1]?).map (·.base)).getD 0 ≤ ((start[b.1]?).map (·.base)).getD 0
  for ((i,k),key) in work do
    if let some s := (os[i]?).bind (·.sections[k]?) then
      if isFrame s then
        spots := spots.insert (i,k) .frames
        continue
      if s.flags &&& 0x10 != 0 then if let some t := pooled[key]? then
        spots := spots.insert (i,k) (.merged t)
        continue
      let a := max 1 s.align
      let options := if free then (fixed[(i,k)]?).toList else (byName.getD key []).map fun t => (Slot.mk t (((ends.getD t 0)+a-1)/a*a))
      match options.find? fun x => decide (Held x s (out.sections.getD x.out default)) with
      | some x =>
        let t := out.sections.getD x.out default
        if s.size == 0 && free then
          spots := spots.insert (i,k) (.whole x)
          used := used.insert x.out (s::used.getD x.out [])
          continue
        must (ends.getD x.out 0 ≤ x.base && spare t (ends.getD x.out 0) x.base) part s!"the padding in {text s.name} is not empty"
        ends := ends.set! x.out (x.base+s.size)
        used := used.insert x.out (s::used.getD x.out [])
        spots := spots.insert (i,k) (.whole x)
      | none =>
        if s.size == 0 && s.relocs.isEmpty && options.isEmpty then continue
        must (!options.isEmpty) part s!"missing {text s.name}"
        wrong part s!"changed bytes in {text s.name}, or another alignment"
  let tables := os.toList.flatMap fun o => o.sections.toList.filter isFrame
  for (t,k) in out.sections.toList.zipIdx do
    if isFrame t then
      must (tables.any fun s => s.kind == t.kind && s.flags == t.flags && s.stride == t.stride) part "the unwind section has another type or other flags"
    if t.group.isSome || special t || isFrame t || merged.contains k then continue
    let ss := used.getD k []
    if ss.isEmpty then
      -- LLD gives common storage a section. The symbols say what is in it.
      if t.name == ascii "COMMON" && t.kind == 8 && t.flags == 3 && t.relocs.isEmpty then continue
      must (t.size == 0 && t.relocs.isEmpty) part s!"{text t.name} comes from no input"
      continue
    must (ends.getD k 0 == t.size) part s!"{text t.name} has {t.size-ends.getD k 0} bytes of no input"
    let flags := ss.foldl (fun n s => n ||| s.flags) 0
    must (t.flags &&& (2^64-1-0x30) == flags &&& (2^64-1-0x30) && t.flags &&& 0x30 &&& flags == t.flags &&& 0x30) part s!"{text t.name} has other flags"
    must (t.align == ss.foldl (fun n s => max n (max 1 s.align)) 1) part s!"{text t.name} has another alignment"
    must (ss.any (·.kind == t.kind)) part s!"{text t.name} has another type"
    must (if t.flags &&& 0x10 == 0 then t.stride == 0 || ss.any (·.stride == t.stride) else ss.all (·.stride == t.stride))
      part s!"{text t.name} has entries of another size"
  return (spots,merged)

/-! ## Relocations -/

/-- A record of an input and the one of the output with the same meaning. -/
structure Record where
  place : Nat × Nat
  kind : Nat
  goal : Goal

/-- Compare all records outside unwind tables. -/
def Pair.records (c : Pair) (merged frames : Std.HashSet Nat) : Check Nat := do
  let part := "relocations"
  let mut seen : Std.HashMap (Nat × Nat) (List Reloc) := {}
  let mut total := 0
  for (t,k) in c.output.sections.toList.zipIdx do
    if frames.contains k then continue
    for r in t.relocs do
      if r.kind == 0 then continue
      total := total+1
      seen := seen.insert (k,r.offset) (r::seen.getD (k,r.offset) [])
  let mut count := 0
  for h : i in [:c.inputs.size] do
    for (s,k) in c.inputs[i].sections.toList.zipIdx do
      if s.relocs.isEmpty || isFrame s then continue
      let some (.whole x) := c.spots[(i,k)]? | unsupported s!"relocations in {text s.name}"
      for r in s.relocs do
        if r.kind == 0 then continue
        let where_ := s!"offset {x.base+r.offset} of {text s.name}"
        let goal ← c.wanted i r.sym r.addend
        let rows := seen.getD (x.out,x.base+r.offset) []
        if goal == .nothing then
          -- Something that is gone has no record, or one without a target.
          let kept := c.other[(i,k,r.offset)]?
          must (rows.all fun r' => c.found merged frames r'.sym 0 == .nothing || kept == some (c.found merged frames r'.sym r'.addend)) part s!"{where_} leads to something that was dropped"
          count := count+rows.length
          seen := seen.erase (x.out,x.base+r.offset)
          continue
        let some r' := rows.find? fun r' => r'.kind == r.kind && c.found merged frames r'.sym r'.addend == goal
          | match rows with
            | [] => wrong part s!"missing at {where_}"
            | r'::_ =>
              must (r'.kind == r.kind) part s!"another type at {where_}"
              wrong part s!"{where_} leads to {(c.found merged frames r'.sym r'.addend).show}, not to {goal.show}"
        seen := seen.insert (x.out,x.base+r.offset) (rows.erase r')
        count := count+1
  must (count == total) part s!"{total-count} of no input"
  return count

/-! ## Unwind records -/

/-- A function's record with that of its common part. Offsets count from the
start of each, so that the order has no meaning. -/
abbrev Unwind := ByteArray × List (Nat × Nat × Goal) × ByteArray × List (Nat × Nat × Goal)

/-- All functions of an unwind section. Records about functions that are gone lead to nothing. -/
def unwinding (s : LinkEdit.Section) (goal : Reloc → Check Goal) : Check (List Unwind) := do
  let rows ← given (LinkEdit.frames s.data)
  let mut out := []
  let near := fun (f : Frame) => (s.relocs.toList.filter fun r => r.kind != 0 && f.start ≤ r.offset && r.offset < f.start+f.size).mapM fun r => do
    return (r.offset-f.start,r.kind,← goal r)
  let sort := fun (l : List (Nat × Nat × Goal)) => l.mergeSort fun a b => a.1 ≤ b.1
  let mut shared : Std.HashMap Nat (ByteArray × List (Nat × Nat × Goal)) := {}
  -- GNU ld fills a record up with `DW_CFA_nop`, which is zero, and changes its length.
  let body := fun (f : Frame) =>
    let stop := (List.range f.size).foldl (fun n i => if s.data.get! (f.start+i) != 0 then i+1 else n) 0
    setWord (s.data.extract f.start (f.start+max 8 stop)) 0 0
  for f in rows do
    if f.cie.isNone then shared := shared.insert f.start (body f,sort (← near f))
  for f in rows do
    let some cie := f.cie | continue
    let some (b,l) := shared[cie]? | wrong "unwind records" "one without its common part"
    let l' ← near f
    -- The code address comes first.
    if !(l'.any fun (p,_,g) => p == 8 && g != .nothing) then continue
    out := (b,l,setWord (body f) 4 0,sort l')::out
  return out

def Pair.unwind (c : Pair) (merged frames : Std.HashSet Nat) : Check Nat := do
  let part := "unwind records"
  let mut found : Std.HashMap Unwind Nat := {}
  for (t,k) in c.output.sections.toList.zipIdx do
    if !isFrame t then continue
    let rows ← (unwinding t fun r => .ok (c.found merged frames r.sym r.addend)).mapError fun
      | .unsupported s => .wrong part s
      | e => e
    for u in rows do found := found.insert u (found.getD u 0+1)
    let _ := k
  let mut count := 0
  for h : i in [:c.inputs.size] do
    for s in c.inputs[i].sections do
      if !isFrame s then continue
      for u in ← unwinding s fun r => c.wanted i r.sym r.addend do
        let n := found.getD u 0
        must (n > 0) part s!"missing or changed for {((u.2.2.2.head?).map (·.2.2.show)).getD "a function"}"
        found := if n == 1 then found.erase u else found.insert u (n-1)
        count := count+1
  if let (u,_)::_ := found.toList then wrong part s!"extra for {((u.2.2.2.head?).map (·.2.2.show)).getD "a function"}"
  return count

/-! ## Symbols -/

/-- The last part of a path, or the member of an archive. -/
def plain (path : String) : String :=
  let path := ((path.splitOn "(").getLastD path).replace ")" ""
  (path.splitOn "/").getLastD path

private structure Local where
  name : Name
  info : Nat
  other : Nat
  size : Nat
  goal : Goal
  deriving BEq, Hashable

/-- `before` are the inputs with the copies of groups that were dropped. -/
def Pair.symbols (c : Pair) (names : Array String) (before : Array Object) (merged frames : Std.HashSet Nat) (linker : Linker) (discard : Discard) : Check Nat := do
  let part := "symbol table"
  let mut globals : Std.HashMap Name Symbol := {}
  let mut pooled : Std.HashMap Name (List Goal) := {}
  let mut locals : Std.HashMap Local Nat := {}
  let mut files : Std.HashSet Name := {}
  -- Names that the inputs still need, and those that only dropped copies had.
  let mut asked : Std.HashSet Name := {}
  -- LLD keeps the local signature of a dropped group, as the number zero.
  let mut dropped : Std.HashMap (Name × Nat) Nat := {}
  let mut kinds : Std.HashMap Name (List Nat) := {}
  for o in before do
    for s in o.symbols do
      if !s.isLocal && s.kind != 0 then kinds := kinds.insert s.name (s.kind::kinds.getD s.name [])
      if s.isLocal && !reserved s.sect && ((o.sections[s.sect-1]?).bind (·.group)).isSome then
        dropped := dropped.insert (s.name,s.info) (dropped.getD (s.name,s.info) 0+1)
    for s in o.symbols do if !s.isLocal && s.sect == 0 then asked := asked.insert s.name
  for h : i in [:c.inputs.size] do
    let o := c.inputs[i]
    for s in o.sections do
      for r in s.relocs do
        if let some t := o.symbols[r.sym]? then if !t.isLocal then asked := asked.insert t.name
    -- GNU ld names an input without a file name after its path.
    if o.symbols.all (·.kind != 4) then files := files.insert (ascii (plain (names.getD i "")))
    for (s,n) in o.symbols.toList.zipIdx do
      if s.kind == 4 then files := files.insert s.name
      if n == 0 || s.kind == 3 || s.kind == 4 || s.isLocal && s.name.isEmpty then continue
      if s.isLocal then
        let row : Local := ⟨s.name,s.info,s.other,s.size,← c.wanted i n 0⟩
        locals := locals.insert row (locals.getD row 0+1)
        continue
      if let some (.merged _) := if reserved s.sect then none else c.spots[(i,s.sect-1)]? then
        -- The name moves with its constant.
        let goal ← c.wanted i n 0 true
        pooled := pooled.insert s.name (goal::pooled.getD s.name [])
      let s ← if reserved s.sect then pure s else match c.spots[(i,s.sect-1)]? with
        | some (.whole x) => pure {s with sect := x.out+1, value := x.base+s.value}
        | some (.merged t) => pure {s with sect := t+1, value := 0}
        | _ => unsupported s!"the global name {text s.name} in an unwind section"
      match globals[s.name]? with
      | none => globals := globals.insert s.name s
      | some t => globals := globals.insert s.name (← given (LinkRelocatable.merge "an input" t s))
  let mut count := 0
  let mut starts : Std.HashSet Nat := {}
  let mut storage : List (Nat × Nat × Nat) := []
  for (s,n) in c.output.symbols.toList.zipIdx do
    let name := text s.name
    if n == 0 then
      must (decide (s = ⟨.empty,0,0,0,0,0⟩)) part "invalid first row"
      continue
    if s.kind == 3 then
      must (s.isLocal && s.value == 0 && s.size == 0 && s.other == 0 && !reserved s.sect && !starts.contains s.sect &&
        (s.name.isEmpty || s.name == (c.target (s.sect-1)).name)) part s!"invalid section symbol {n}"
      starts := starts.insert s.sect
      continue
    if s.kind == 4 then
      must (s.isLocal && s.sect == LinkEdit.absolute && s.value == 0 && s.size == 0 && s.other == 0 && (files.contains s.name || s.name.isEmpty))
        part s!"no input has the file name `{name}'"
      continue
    if s.isLocal then
      if s.name.isEmpty && c.found merged frames n 0 == .nothing then continue
      let row : Local := ⟨s.name,s.info,s.other,s.size,c.found merged frames n 0⟩
      let m := locals.getD row 0
      if m == 0 && linker != .gnu && s.sect == LinkEdit.absolute && s.value == 0 && s.size == 0 && dropped.getD (s.name,s.info) 0 > 0 then
        dropped := dropped.insert (s.name,s.info) (dropped.getD (s.name,s.info) 0-1)
        continue
      must (m > 0) part s!"the local name `{name}' differs from the inputs"
      locals := if m == 1 then locals.erase row else locals.insert row (m-1)
      count := count+1
      continue
    let some t := globals[s.name]? | wrong part s!"`{name}' is not a name of the inputs"
    globals := globals.erase s.name
    let lost := t.sect == 0 && !asked.contains s.name
    must (!(lost && linker == .gnu)) part s!"`{name}' is only in a dropped copy of a group"
    -- The type of something that is missing is only a hint.
    if t.sect == common && !reserved s.sect && (c.target (s.sect-1)).name == ascii "COMMON" then
      must (s.size == t.size && s.info == t.info && s.other == t.other && s.value % max 1 t.value == 0) part s!"the common storage `{name}' differs from the inputs"
      storage := (s.sect,s.value,s.size)::storage
      count := count+1
      continue
    let s ← if t.sect != 0 && merged.contains (t.sect-1) then do
        must (s.sect == t.sect && (pooled.getD s.name []).contains (c.found merged frames n 0 true)) part s!"`{name}' is at another constant"
        pure {s with value := 0}
      else pure s
    let same := if t.sect == 0 then s.sect == 0 && s.value == 0 && s.size == 0 && s.binding == t.binding &&
        s.other == t.other && (s.kind == 0 || (kinds.getD s.name []).contains s.kind)
      else decide (s = t)
    must same part s!"`{name}' differs from the inputs"
    count := count+1
  let rows := (storage.filter (·.2.2 > 0)).map fun (t,p,n) => (p+t*2^64,n)
  must (CoreLink.Layout.separate 0 (rows.mergeSort fun a b => a.1 ≤ b.1)) part "common storage shares bytes"
  must (storage.all fun (t,p,n) => p+n ≤ (c.target (t-1)).size) part "common storage outside its section"
  for (name,t) in globals.toList do
    must (t.sect == 0 && !asked.contains name && linker != .lld) part s!"missing `{text name}'"
  for (row,_) in locals.toList do
    let s : Symbol := {name := row.name, info := row.info, sect := 1}
    must (temporary s.name || !keepSymbol discard s) part s!"missing the local name `{text row.name}'"
  return count

/-! ## Groups, notes and headers -/

def Pair.groups (c : Pair) : Check Nat := do
  let part := "section groups"
  let mut wanted : Std.HashMap Name (Nat × List Nat) := {}
  for h : i in [:c.inputs.size] do
    let o := c.inputs[i]
    for s in o.sections do
      let some (word,sig,ms) := s.group | continue
      let ks ← ms.toList.mapM fun m => match c.spots[((i,m) : Key)]? with
        | some (Spot.whole x) => Except.ok x.out
        | some (Spot.merged t) => Except.ok t
        | _ => (unsupported "a group with unwind records" : Check Nat)
      wanted := wanted.insert (signature o sig) (word,ks.mergeSort)
  let mut count := 0
  for s in c.output.sections do
    let some (word,sig,ms) := s.group | continue
    let n := signature c.output sig
    must (wanted[n]? == some (word,ms.toList.mergeSort)) part s!"`{text n}' has other members, or is in no input"
    wanted := wanted.erase n
    count := count+1
  if let (n,_)::_ := wanted.toList then wrong part s!"missing `{text n}'"
  return count

/-- Notes that describe a whole file, and sections that follow another one. -/
def Pair.notes (c : Pair) (linker : Linker) (flavor : Option Flavor) : Check Unit := do
  let out := c.output
  let rows := fun (s : Option LinkEdit.Section) => match s with
    | none => .ok []
    | some s => LinkProperty.decode s.data 0 s.size
  let want ← given ((properties out.machine c.inputs).bind rows)
  let have_ ← reading "property note" (rows (out.sections.find? isProperty))
  -- LLD only knows the marks for indirect branches and shadow stacks.
  let few := want.filter (·.1 == 0xc0000002)
  let ok := match linker,flavor with
    | .lld,_ | .bald,some .lld => have_ == few
    | .bald,none => have_ == want || have_ == few
    | _,_ => have_ == want
  must ok "property note" "other properties than the inputs have"
  for s in out.sections do
    if isProperty s then must (s.kind == 7 && s.flags == 2 && s.align == 8 && s.stride == 0 && s.relocs.isEmpty) "property note" "invalid header"
    else if isStack s then
      must (s.kind == 1 && s.flags &&& (2^64-1-4) == 0 && s.size == 0 && s.align == 1 && s.stride == 0) "stack note" "invalid header"
    else must (!special s) "notes" "one that names an input"
  must ((out.sections.filter isProperty).size ≤ 1 && (out.sections.filter isStack).size ≤ 1) "notes" "two of one kind"
  let stack := fun (o : Object) => (o.sections.find? isStack).map fun s => codeSection s
  let marks := c.inputs.toList.filterMap stack
  let missing := marks.length != c.inputs.size
  let gnu : Option Bool := if marks.isEmpty then none else some (marks.any id || missing)
  let found := stack out
  let asGnu := found == gnu || linker == .gnu && missing && !marks.any id && found != some true
  let asLld := found == some false
  let ok := match linker,flavor with
    | .gnu,_ | .bald,some .gnu => asGnu
    | .lld,_ | .bald,some .lld => asLld
    | .bald,none => asGnu || asLld
  must ok "stack note" "it does not say what the inputs need"
  for (key,spot) in c.spots.toList do
    let some s := c.section? key | continue
    let x ← match spot with | .whole x => pure x | _ => continue
    let some t := s.order | continue
    let want := match c.spots[(key.1,t)]? with
      | some (.whole y) => some y.out
      | _ => none
    must ((c.target x.out).order == want) "section headers" s!"{text s.name} follows another section"

/-- A RELA table for the preceding section occupies a header slot but
does not advance the location counter in the GNU ld 2.44 -r script. -/
private def beforeNote (rows : Array Row) (i : Nat) : Option Row := do
  let prev ← rows[i-1]?
  let attached := prev.kind == 4 && prev.flags == 0x40 && prev.info == i-2 && prev.size > 0
  rows[if attached then i-2 else i-1]?

/-- The stack marker follows the read-only sections. -/
private def stackAddress (rows : Array Row) (i : Nat) (r : Row) : Bool := Id.run do
  if r.name != ascii ".note.GNU-stack" || r.kind != 1 || r.size != 0 ||
      (r.flags != 0 && r.flags != 4) || r.link != 0 || r.info != 0 || r.align != 1 || r.stride != 0 then
    return false
  let some base := beforeNote rows i | return false
  return base.kind == 1 && base.allocated && base.flags &&& 1 == 0 && r.addr == base.addr + base.size

/-- GNU ld 2.44 places .note.ABI-tag at the aligned location counter.
In the libc link the orphan .note.gnu.property starts at zero just
before it. Without that property we also see .text, sometimes with its
RELA table and an empty stack marker. Check only these placements.
Pair.notes still decodes the property and Held checks the ABI bytes. -/
private def abiTag (f : File) (i : Nat) (r : Row) : Check Unit := do
  let part := "section headers"
  must (r.kind == 7 && r.flags == 2 && r.align == 4 && r.start % 4 == 0 &&
    r.size == 32 && r.stride == 0 && r.link == 0 && r.info == 0) part "invalid .note.ABI-tag header"
  let u := fun k => number f.bytes (r.start+k) 4
  must (u 0 == 4 && u 4 == 16 && u 8 == 1 && u 12 == 0x00554e47 && u 16 == 0)
    part "expected a GNU Linux ABI tag"
  must (!f.rows.any fun t => t.kind == 4 && t.info == i) part "relocations on .note.ABI-tag"
  let error := "invalid .note.ABI-tag placement"
  let some prev := f.rows[i-1]? | wrong part error
  if prev.name == ascii ".note.gnu.property" then
    must (prev.kind == 7 && prev.flags == 2 && prev.addr == 0 && prev.align == 8 && prev.start % 8 == 0 &&
      prev.link == 0 && prev.info == 0 && prev.stride == 0 && prev.size % 8 == 0 &&
      r.addr == prev.size && r.start == prev.start+prev.size) part error
  else
    let stack := prev.name == ascii ".note.GNU-stack"
    let some base := beforeNote f.rows (if stack then i-1 else i) | wrong part error
    must (base.name == ascii ".text" && base.kind == 1 && base.flags == 6 && base.addr == 0 &&
      (!stack || prev.addr == base.size && prev.start == base.start+base.size) &&
      r.addr == CoreLink.Layout.alignUp base.size 4 &&
      r.start == CoreLink.Layout.alignUp (base.start+base.size) 4) part error

def headers (f : File) (inputs : Array Object) (linker : Linker) : Check Unit := do
  let b := f.bytes
  let part := "ELF header"
  must (number b 6 1 == 1 && [0,3].contains (number b 7 1) && number b 8 8 == 0 && number b 20 4 == 1 && number b 52 2 == 64) part "invalid field"
  must (f.kind == 1 && f.entry == 0 && number b 56 2 == 0 && number b 32 8 == 0 && [0,56].contains (number b 54 2)) part "expected an object without a program"
  must (number b 48 4 == (← given (targetFlags inputs))) part "other flags than the inputs have"
  let part := "section headers"
  let null := number b 40 8
  must ((List.range 64).all fun i => b.get! (null+i) == 0 || i ≥ 32 && f.rows.size ≥ 0xff00) part "the first one is not empty"
  let covered := (f.rows.toList.filter fun r => r.kind != 8 && r.kind != 0 && r.size > 0).map fun r => (r.start,r.size)
  must (CoreLink.Layout.separate 64 (((null,64*f.rows.size)::covered).mergeSort fun s t => s.1 ≤ t.1)) part "sections or headers share bytes of the file"
  let locals := ((← f.symbols).toList.takeWhile (·.isLocal)).length
  for (r,i) in f.rows.toList.zipIdx.drop 1 do
    let name := text r.name
    let linked := fun (kind : Nat) => (f.rows[r.link]?).any (·.kind == kind)
    if r.addr != 0 && linker == .gnu && r.name == ascii ".note.ABI-tag" then
      abiTag f i r
    else
      let address := r.addr == 0 || linker == .gnu && stackAddress f.rows i r
      must (address && r.align &&& (r.align-1) == 0) part s!"{name} has an address or an invalid alignment"
    let ok := match r.kind with
      | 2 => r.name == ascii ".symtab" && linked 3 && r.stride == 24 && r.flags == 0 && r.info == locals && r.align == 8
      | 3 => r.link == 0 && r.info == 0 && r.flags &&& (2^64-1-0x30) == 0 && r.size > 0 && f.bytes.get! r.start == 0 &&
        f.bytes.get! (r.start+r.size-1) == 0 && (r.size == 1 || f.bytes.get! (r.start+r.size-2) != 0) &&
        r.align ≤ 1 && r.stride ≤ 1 && (r.stride == 0 || r.flags &&& 0x30 != 0) && r.name == ascii (if i == Objects.sectionNames b then ".shstrtab" else ".strtab")
      | 4 => linked 2 && r.stride == 24 && r.flags &&& (2^64-1-0x240) == 0 && r.align == 8 &&
        (f.rows[r.info]?).any fun t => r.name == ascii ".rela" ++ t.name && t.flags &&& 0x200 == r.flags &&& 0x200
      | 17 => linked 2 && r.stride == 4 && r.flags == 0 && r.name == ascii ".group"
      | 18 => r.name == ascii ".symtab_shndx" && linked 2 && r.stride == 4 && r.flags == 0
      | 9 | 5 | 6 | 11 | 0 => false
      | _ => r.info == 0
    must ok part s!"invalid fields of {name}"
  must ((← f.symbols).toList.drop locals |>.all (!·.isLocal)) "symbol table" "a local name behind a global one"
  must f.unused "unused space" "it is not empty"

/-! ## The verdict -/

structure Report where
  pair : Pair
  /-- The bytes of each section without merged constants are at its place. -/
  held : ∀ x ∈ pair.spots.toList, ∀ s ∈ pair.section? x.1, match x.2 with
    | .whole y => Held y s (pair.target y.out)
    | _ => True
  records : Nat
  unwind : Nat
  symbols : Nat
  groups : Nat

instance (c : Pair) (s) (x : Spot) : Decidable (match x with
    | .whole y => Held y s (c.target y.out)
    | _ => True) := by split <;> infer_instance

/-- Where debug information about dropped copies would lead in the copies that stay. -/
def copies (before : Array Object) (chosen : Array (Object × Array (Option Nat))) (out : Object) : Std.HashMap (Nat × Nat × Nat) Goal := Id.run do
  let mut kept : Std.HashMap (Name × Name) Nat := {}
  for (k,sig) in (groupsOf out).toList do kept := kept.insert ((out.sections.getD k default).name,sig) k
  let mut found := {}
  for h : i in [:before.size] do
    let o := before[i]
    let some (_,place) := chosen[i]? | continue
    let inner := groupsOf o
    for (s,j) in o.sections.toList.zipIdx do
      let some (some k) := place[j]? | continue
      if s.allocated then continue
      for r in s.relocs do
        let some t := o.symbols[r.sym]? | continue
        if !t.isLocal || reserved t.sect || (place.getD (t.sect-1) none).isSome then continue
        let some sig := inner[t.sect-1]? | continue
        let some x := kept[((o.sections.getD (t.sect-1) default).name,sig)]? | continue
        found := found.insert (i,k,r.offset) (.at_ x ((t.value+r.addend)%2^64))
  return found

def check (f : File) (linker : Linker) (flavor : Option Flavor) (o : Options) (names : Array String) (inputs : Array Object)
    (free : Bool := false) : Check Report := do
  must (number f.bytes 18 2 == 62) "file" "expected x86-64"
  if o.strip == .all then unsupported "--strip-all with -r"
  if o.compress then unsupported "--compress-debug-sections with -r"
  -- LLD keeps debug information in an object, whatever the command says.
  let keeps := linker == .lld || linker == .bald && flavor == some .lld
  let before ← given (inputs.mapM (prepare (if keeps && o.strip == .debug then .nothing else o.strip)))
  let lost := losers before
  let chosen ← given (before.mapIdxM fun i o => o.dropWith fun j => lost.contains (i,j))
  let os := chosen.map (·.1)
  must (f.kind == 1) "ELF header" "expected an object"
  let raw ← reading "file" (LinkEdit.decode f.bytes)
  let out ← reading "debug information" (prepare .nothing raw)
  headers f os linker
  let (spots,merged) ← places os out free
  let c : Pair := ⟨os,out,spots,copies before chosen out⟩
  let frames := out.sections.toList.zipIdx.foldl (init := ({} : Std.HashSet Nat)) fun m (s,k) => if isFrame s then m.insert k else m
  let held ← mustHold (∀ x ∈ c.spots.toList, ∀ s ∈ c.section? x.1, match x.2 with
    | .whole y => Held y s (c.target y.out)
    | _ => True) "section contents" "they are not those of the inputs"
  let groups ← c.groups
  let records ← c.records merged frames
  let unwind ← c.unwind merged frames
  let symbols ← c.symbols names before merged frames linker o.discard
  c.notes linker flavor
  return ⟨c,held.down,records,unwind,symbols,groups⟩

end SystemLink.Debug.Partial
