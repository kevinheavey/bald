import LinkIdenticalModel
import LinkEditSelect

/-! Identical code folding on the selected input objects. The search proposes
which functions to fold. A separate check of its result establishes the
conditions of the abstract model, and that the edited objects are the folded
program. Without that check there is no output. -/
namespace LinkIdentical
open LinkEdit LinkObjects Relr.Elf

/-- Object and section position. -/
abbrev Key := Nat × Nat

/-- A target that folding does not touch: a symbol from another module or
without a section, or an absolute value. -/
inductive Outside where
  | symbol (n : Name) (addend : Nat)
  | value (v : Nat)
  | null
deriving DecidableEq

structure Content where
  data : ByteArray
  size : Nat
  refs : Array (Ref Key Outside)
deriving DecidableEq

def Content.map (g : Key → Key) (c : Content) : Content := {c with refs := c.refs.map (Ref.map g)}

def Content.body (c : Content) : Body Key Outside := ⟨c.data.data.toList,c.refs.toList⟩

/-- True for the target field of a call or a direct jump, whose value the
program cannot read. Other machines use only the types that stand for one.
On x86-64 the opcode is the byte before the field. A memory operand has a
ModRM byte below 0x40 there. -/
def direct (machine : Nat) (b : ByteArray) (r : Reloc) : Bool :=
  let byte := fun k => if r.offset ≥ k && r.offset ≤ b.size then (b.get! (r.offset-k)).toNat else 0
  match machine with
  | 62 => (r.kind == 2 || r.kind == 4) &&
      (byte 1 == 0xe8 || byte 1 == 0xe9 || (byte 2 == 0x0f && byte 1 / 16 == 8))
  | 183 => [279,280,282,283].contains r.kind
  | 243 => [16,17,18,19,44,45].contains r.kind
  | 258 => [64,65,66,110].contains r.kind
  | _ => false

def real (s : Symbol) : Bool := s.sect != 0 && s.sect < 0x100000000

/-- The definition that every reference to a name reaches. -/
abbrev Definitions := Std.HashMap Name (Key × Nat)

def definitions (os : Array Object) : Definitions := Id.run do
  let mut out : Std.HashMap Name (Key × Nat) := {}
  let mut strong : Std.HashSet Name := {}
  for (o,i) in os.toList.zipIdx do
    for s in o.symbols do
      if s.isLocal || !real s then continue
      if s.binding != 2 && !strong.contains s.name then
        strong := strong.insert s.name
        out := out.insert s.name ((i,s.sect-1),s.value)
      else if !out.contains s.name then out := out.insert s.name ((i,s.sect-1),s.value)
  return out

/-- `foreign` names can bind to another module at run time. -/
def place (defs : Definitions) (foreign : Name → Bool) (i : Nat) (s : Symbol) (addend : Nat) :
    Place Key Outside :=
  if s.isLocal then
    if real s then .code (i,s.sect-1) ((s.value+addend)%2^64)
    else if s.sect == absolute then .other (.value ((s.value+addend)%2^64)) else .other .null
  else if foreign s.name then .other (.symbol s.name addend)
  else match defs[s.name]? with
    | some (k,v) => .code k ((v+addend)%2^64)
    | none => .other (.symbol s.name addend)

/-- Unwind records describe code by section, and are compared separately. -/
def viewed (s : Section) : Bool := s.allocated && !isFrame s

def view (defs : Definitions) (foreign : Name → Bool) (os : Array Object) : Std.HashMap Key Content := Id.run do
  let mut out := {}
  for (o,i) in os.toList.zipIdx do
    for (s,j) in o.sections.toList.zipIdx do
      if viewed s then
        out := out.insert (i,j) ⟨s.data,s.size,s.relocs.map fun r =>
          ⟨r.offset,r.kind,direct o.machine s.data r,place defs foreign i (o.symbols.getD r.sym default) r.addend⟩⟩
  return out

/-! ## Unwind records -/

/-- The records of one function: its CIE and FDE without the CIE pointer and the
code address, and the position in the function. -/
abbrev Unwind := Array (Nat × ByteArray × ByteArray × Array (Nat × Nat × Name × Nat))

/-- Records by function, and functions whose records name an exception table. -/
def unwinds (os : Array Object) : ResultOf (Std.HashMap Key Unwind × Std.HashSet Key) := do
  let mut out : Std.HashMap Key Unwind := {}
  let mut tables := {}
  for (o,i) in os.toList.zipIdx do
    for s in o.sections do
      if !isFrame s then continue
      let rows := s.relocs.qsort fun a b => a.offset < b.offset
      let mut cies : Std.HashMap Nat (ByteArray × Array (Nat × Nat × Name × Nat) × Bool) := {}
      let mut next := 0
      for f in ← frames s.data do
        let mut own := #[]
        for _ in [next:rows.size] do
          let some r := rows[next]? | break
          if r.offset ≥ f.start+f.size then break
          own := own.push {r with offset := r.offset-f.start}
          next := next+1
        match f.cie with
        | none =>
          let named := own.map fun r => (r.offset,r.kind,(o.symbols.getD r.sym default).name,r.addend)
          cies := cies.insert f.start (s.data.extract f.start (f.start+f.size),named,named.all fun (_,_,n,_) => n.size > 0)
        | some c =>
          let some (cie,named,known) := cies[c]? | throw "unwind record before its CIE"
          for r in own do
            let t := o.symbols.getD r.sym default
            if !real t then continue
            let k := (i,t.sect-1)
            if r.offset != 8 || own.size != 1 || !known then tables := tables.insert k
            else
              let body := setWord ((s.data.extract f.start (f.start+f.size))) 4 0
              out := out.insert k ((out.getD k #[]).push ((t.value+r.addend)%2^64,body,cie,named))
  return (out,tables)

/-! ## Addresses -/

/-- Functions and data whose address is in a relocated field. -/
def referenced (v : Std.HashMap Key Content) : Std.HashSet Key :=
  v.fold (init := {}) fun acc _ c => c.refs.foldl (init := acc) fun acc r => match r.place with
    | .code g _ => if r.direct then acc else acc.insert g
    | .other _ => acc

/-- The numbers from `start` to `stop`, each in as many bytes as it needs. -/
def indices (b : ByteArray) (start stop : Nat) : Option (Array Nat) := do
  let mut out := #[]
  let mut value := 0
  let mut shift := 0
  for p in [start:stop] do
    let byte := (b.get! p).toNat
    value := value+byte%128*2^shift
    if byte < 128 then
      out := out.push value
      value := 0
      shift := 0
    else shift := shift+7
  guard (shift == 0)
  return out

/-- The compiler's list of symbols with a significant address, if the file has
a valid one. Its indices refer to the symbol table of the original file. -/
def addressTable (b : ByteArray) : Option (Array Nat) := do
  let sh := number b 40 8
  let n := Objects.sectionCount b
  let i ← (List.range n).find? fun i => number b (sh+64*i+4) 4 == 0x6fff4c03
  let p := sh+64*i
  let link := number b (p+40) 4
  guard (link != 0 && link < n && number b (sh+64*link+4) 4 == 2)
  let start := number b (p+24) 8
  let stop := start+number b (p+32) 8
  guard (stop ≤ b.size)
  indices b start stop

/-- Sections which the compiler does not declare free of address comparisons.
Without a table that is every section with a symbol. -/
def significant (os : Array Object) (tables : Array (Option (Array Nat))) (defs : Definitions) : Std.HashSet Key := Id.run do
  let mut out := {}
  for (o,i) in os.toList.zipIdx do
    let rows := match tables.getD i none with
      | some t => t.filterMap (o.symbols[·]?)
      | none => o.symbols
    for s in rows do
      if s.isLocal then
        if real s then out := out.insert (i,s.sect-1)
      else if let some (k,_) := defs[s.name]? then out := out.insert k
  return out

/-! ## Search -/

structure Request where
  /-- Also fold functions that the compiler did not declare foldable. -/
  all : Bool
  keep : List Name
  foreign : Name → Bool

def eligible (q : Request) (os : Array Object) (tables : Std.HashSet Key) : Std.HashSet Key := Id.run do
  let mut count : Std.HashMap Name Nat := {}
  for o in os do
    for s in o.symbols do
      if !s.isLocal && s.sect != 0 then count := count.insert s.name (count.getD s.name 0+1)
  let mut out := {}
  for (o,i) in os.toList.zipIdx do
    let mut fixed : Std.HashSet Nat := {}
    for s in o.symbols do
      if !real s then continue
      -- An indirect function, or a definition that can lose or be replaced.
      if s.kind == 10 || q.keep.contains s.name ||
          (!s.isLocal && (count.getD s.name 0 != 1 || q.foreign s.name)) then fixed := fixed.insert (s.sect-1)
    for s in o.sections do
      if let some t := s.order then fixed := fixed.insert t
    for (s,j) in o.sections.toList.zipIdx do
      let text := s.name == ascii ".text" || startsWith' ".text." s.name
      if text && s.kind == 1 && s.flags &&& 0x200000 == 0 && s.flags%0x200 == 6 && s.flags < 0x400 && s.size > 0 &&
          s.order.isNone && !fixed.contains j && !tables.contains (i,j) then out := out.insert (i,j)
  return out
where
  startsWith' (p : String) (n : Name) := let p := ascii p; p.size ≤ n.size && n.extract 0 p.size == p

def putWord (b : ByteArray) (v : Nat) : ByteArray := push 8 v b
def putBytes (b c : ByteArray) : ByteArray := putWord b c.size ++ c

/-- Everything except the identity of the direct targets, as one string. -/
def fingerprint (o : Object) (j : Nat) (c : Content) (u : Unwind) : ByteArray := Id.run do
  let s := o.sections.getD j default
  let mut b := putBytes (putWord (putWord .empty s.align) s.flags) c.data
  for r in c.refs do
    b := putWord (putWord (putWord b r.offset) r.kind) (if r.direct then 1 else 0)
    b := match r.place with
      | .code (i,j) off => if r.direct then putWord (putWord b 0) off else putWord (putWord (putWord (putWord b 1) i) j) off
      | .other (.symbol n a) => putWord (putBytes (putWord b 2) n) a
      | .other (.value v) => putWord (putWord b 3) v
      | .other .null => putWord b 4
  for (off,fde,cie,named) in u do
    b := putBytes (putBytes (putWord b off) fde) cie
    for (p,k,n,a) in named do b := putWord (putBytes (putWord (putWord b p) k) n) a
  return b

/-- Split classes until equal functions call equal functions. -/
def refine (v : Std.HashMap Key Content) (keys : Array Key) (first : Std.HashMap Key Nat) : Std.HashMap Key Nat := Id.run do
  let mut color := first
  let mut classes := 0
  for _ in [:keys.size+1] do
    let mut index : Std.HashMap ByteArray Nat := {}
    let mut next := {}
    for k in keys do
      let mut b := putWord .empty (color.getD k 0)
      for r in (v.getD k ⟨.empty,0,#[]⟩).refs do
        if r.direct then
          if let .code t _ := r.place then
            b := match color[t]? with
              | some c => putWord (putWord b 0) c
              | none => putWord (putWord (putWord b 1) t.1) t.2
      let c := index.getD b index.size
      index := index.insert b c
      next := next.insert k c
    color := next
    if index.size == classes then break
    classes := index.size
  return color

abbrev Folds := Std.HashMap Key Key
def Folds.rep (m : Folds) (k : Key) : Key := m.getD k k

/-- Fold each class into its function with a taken address, or into the first
one. Functions that then call different copies are left alone. -/
def search (v : Std.HashMap Key Content) (keys : Array Key) (color : Std.HashMap Key Nat) (taken : Std.HashSet Key) : Folds := Id.run do
  let mut chosen : Std.HashMap Nat Key := {}
  for k in keys do
    let c := color.getD k 0
    match chosen[c]? with
    | none => chosen := chosen.insert c k
    | some old => if taken.contains k && !taken.contains old then chosen := chosen.insert c k
  let mut m : Folds := {}
  for k in keys do
    let r := chosen.getD (color.getD k 0) k
    if r != k && !taken.contains k then m := m.insert k r
  for _ in [:keys.size] do
    let now := m
    let bad := keys.filter fun k => match now[k]? with
      | some g => (v[k]?).map (Content.map now.rep) != (v[g]?).map (Content.map now.rep)
      | none => false
    if bad.isEmpty then break
    m := bad.foldl (·.erase ·) m
  return m

/-! ## Edit -/

def aliasPrefix := "\x01icf:"
def aliasName (k : Key) : Name := ascii s!"{aliasPrefix}{k.1}:{k.2}"

/-- Remove the folded functions. Their global names become names of the copy
that stays. Local references in the same object use the corresponding symbol of
that copy, and those in other objects a hidden name for it. -/
def edit (os : Array Object) (m : Folds) : ResultOf (Array Object × Std.HashMap Key Key) := do
  -- Names to add to each object that keeps a function.
  let mut gained : Std.HashMap Nat (Array Symbol) := {}
  for (k,g) in m.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2) do
    let some o := os[k.1]? | throw "unknown object"
    for s in o.symbols do
      if !s.isLocal && s.sect == k.2+1 then
        gained := gained.insert g.1 ((gained.getD g.1 #[]).push {s with sect := g.2+1})
  let mut wanted : Std.HashMap Nat (Std.HashSet Key) := {}
  let mut out := #[]
  let mut moved := {}
  let mut parts := #[]
  for (o,i) in os.toList.zipIdx do
    let mut symbols := o.symbols
    let mut index : Std.HashMap Name Nat := {}
    for (s,n) in o.symbols.toList.zipIdx do
      if !s.isLocal then index := index.insert s.name n
    for s in gained.getD i #[] do
      match index[s.name]? with
      | some n =>
        -- Keep the stricter visibility of a previous reference.
        let old := (symbols.getD n default).other%4
        let vis := if old == 0 then s.other%4 else if s.other%4 == 0 then old else min old (s.other%4)
        symbols := symbols.set! n {s with other := s.other/4*4+vis}
      | none =>
        index := index.insert s.name symbols.size
        symbols := symbols.push s
    let mut aliases : Std.HashMap Key Nat := {}
    let mut sections := #[]
    for s in o.sections do
      if !viewed s then
        sections := sections.push s
        continue
      let mut relocs := #[]
      for r in s.relocs do
        let t := o.symbols.getD r.sym default
        match if t.isLocal && real t then m[(i,t.sect-1)]? else none with
        | none => relocs := relocs.push r
        | some g =>
          let twin := if g.1 != i then none else o.symbols.findIdx? fun s =>
            s.isLocal && s.sect == g.2+1 && s.kind == t.kind && s.value == t.value
          if let some n := twin then
            relocs := relocs.push {r with sym := n}
            continue
          let n ← match aliases[g]? with
            | some n => pure n
            | none =>
              let n := symbols.size
              aliases := aliases.insert g n
              if g.1 == i then symbols := symbols.push {name := .empty, info := 3, sect := g.2+1}
              else
                symbols := symbols.push {name := aliasName g, info := 0x12, other := 2, sect := 0}
                wanted := wanted.insert g.1 ((wanted.getD g.1 {}).insert g)
              pure n
          relocs := relocs.push {r with sym := n, addend := (t.value+r.addend)%2^64}
      sections := sections.push {s with relocs}
    parts := parts.push {o with symbols,sections}
  for (o,i) in parts.toList.zipIdx do
    let mut symbols := o.symbols
    for g in (wanted.getD i {}).toArray.qsort fun a b => a.2 < b.2 do
      symbols := symbols.push {name := aliasName g, info := 0x12, other := 2, sect := g.2+1}
    let (o,places) ← ({o with symbols} : Object).dropWith fun j => m.contains (i,j)
    for (p,j) in places.toList.zipIdx do
      if let some p := p then moved := moved.insert (i,j) (i,p)
    out := out.push o
  return (out,moved)

/-! ## Check -/

/-- The conditions of the model, over the finite tables of this link. `owner`
gives the one function of each class with a taken address. -/
def Valid (v : Std.HashMap Key Content) (taken : Std.HashSet Key) (m : Folds) (owner : Std.HashMap Key Key) : Prop :=
  (∀ p ∈ m.toList, m[p.2]? = none ∧
    (v[p.1]?).map (Content.map m.rep) = (v[p.2]?).map (Content.map m.rep)) ∧
  (∀ p ∈ v.toList, ∀ r ∈ p.2.refs.toList, r.direct = false → match r.place with
    | .code g _ => taken.contains g = true
    | .other _ => True) ∧
  (∀ f ∈ taken.toList, owner[m.rep f]? = some f)

/-- The edited objects contain the folded program: each remaining section has
its old contents, with every reference sent to the copy that stays. Every name
is still defined, at the same position of that copy. -/
def Realizes (v v' : Std.HashMap Key Content) (defs defs' : Definitions) (m : Folds) (moved : Std.HashMap Key Key) : Prop :=
  (∀ p ∈ v.toList, m[p.1]? = none →
    (moved[p.1]?).bind (v'[·]?) = some (p.2.map fun k => moved.getD (m.rep k) k)) ∧
  ∀ d ∈ defs.toList, defs'[d.1]? = (moved[m.rep d.2.1]?).map (·,d.2.2)

instance : Decidable (Valid v t m o) := by
  unfold Valid
  have (r : Ref Key Outside) : Decidable (match r.place with
    | .code g _ => t.contains g = true
    | .other _ => True) := by split <;> infer_instance
  infer_instance
instance : Decidable (Realizes v v' d d' m k) := by unfold Realizes; infer_instance

def program (v : Std.HashMap Key Content) : Program Key Outside := fun k => (v[k]?).map Content.body

theorem body_map (g : Key → Key) (c : Content) : (c.map g).body = c.body.map g := by
  simp [Content.map,Content.body,Body.map]

theorem Valid.sound {v : Std.HashMap Key Content} {taken : Std.HashSet Key} {m : Folds} {owner : Std.HashMap Key Key}
    (h : Valid v taken m owner) : Sound (program v) taken.toList m.rep := by
  obtain ⟨pairs,refs,own⟩ := h
  have fold : ∀ f g, m[f]? = some g → m[g]? = none ∧
      (v[f]?).map (Content.map m.rep) = (v[g]?).map (Content.map m.rep) := fun f g eq =>
    pairs (f,g) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr eq)
  have rep : ∀ f, m.rep f = (m[f]?).getD f := fun f => Std.HashMap.getD_eq_getD_getElem?
  refine ⟨fun f => ?_,fun f => ?_,fun f b at' r mem d g off eq => ?_,fun f mf g mg eq => ?_⟩
  · cases eq : m[f]? with
    | none => rw [rep f,eq]; rfl
    | some g =>
      have same := congrArg (Option.map Content.body) (fold f g eq).2
      rw [rep f,eq]
      simpa [program,Option.map_map,Function.comp_def,body_map] using same
  · cases eq : m[f]? with
    | none => simp [rep f,eq]
    | some g => simp [rep f,eq,rep g,(fold f g eq).1]
  · unfold program at at'
    cases here : v[f]? with
    | none => simp [here] at at'
    | some c =>
      simp only [here,Option.map_some,Option.some.injEq] at at'
      subst b
      have := refs (f,c) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr here) r mem d
      rw [eq] at this
      exact Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp this)
  · have a := own f mf
    have b := own g mg
    rw [eq] at a
    exact Option.some.inj (a.symm.trans b)

/-! ## Link -/

structure Folded where
  objects : Array Object
  /-- Removed functions with the copy that stays, in input order. -/
  pairs : Array (Key × Key)

/-- What `fold` guarantees: the folds are sound, and the new objects contain the
folded program. `Equivalent.behavior` says what that means for a run. -/
def Equivalent (os new : Array Object) (foreign : Name → Bool) : Prop :=
  ∃ (m : Folds) (taken : Std.HashSet Key) (moved : Std.HashMap Key Key),
    Sound (program (view (definitions os) foreign os)) taken.toList m.rep ∧
    Realizes (view (definitions os) foreign os) (view (definitions new) foreign new) (definitions os) (definitions new) m moved

structure Proposal where
  taken : Std.HashSet Key
  folds : Folds
  objects : Array Object
  moved : Std.HashMap Key Key
  pairs : Array (Key × Key)

/-- `os` are the selected objects without duplicate COMDAT groups. -/
def propose (q : Request) (os : Array Object) (tables : Array (Option (Array Nat))) : ResultOf Proposal := do
  let defs := definitions os
  let v := view defs q.foreign os
  let (unwind,exceptions) ← unwinds os
  let can := eligible q os exceptions
  let addressed := referenced v
  let taken := if q.all then addressed else (significant os tables defs).fold (·.insert ·) addressed
  let keys := can.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut index : Std.HashMap ByteArray Nat := {}
  let mut color := {}
  for k in keys do
    let b := fingerprint (os.getD k.1 ⟨0,0,0,#[],#[],{},false⟩) k.2 (v.getD k ⟨.empty,0,#[]⟩) (unwind.getD k #[])
    let c := index.getD b index.size
    index := index.insert b c
    color := color.insert k c
  let m := search v keys (refine v keys color) taken
  let (new,moved) ← edit os m
  return ⟨taken,m,new,moved,keys.filterMap fun k => (m[k]?).map (k,·)⟩

def Proposal.owner (p : Proposal) : Std.HashMap Key Key := .ofList (p.taken.toList.map fun f => (p.folds.rep f,f))

def Proposal.sound (p : Proposal) (foreign : Name → Bool) (os : Array Object) : Bool :=
  decide (Valid (view (definitions os) foreign os) p.taken p.folds p.owner)

def Proposal.realized (p : Proposal) (foreign : Name → Bool) (os : Array Object) : Bool :=
  let defs := definitions os
  let defs' := definitions p.objects
  decide (Realizes (view defs foreign os) (view defs' foreign p.objects) defs defs' p.folds p.moved)

def fold (q : Request) (os : Array Object) (tables : Array (Option (Array Nat))) : ResultOf Folded := do
  let p ← propose q os tables
  need (p.sound q.foreign os) "code folding is not valid for this program"
  need (p.realized q.foreign os) "code folding changed a section or a symbol"
  return ⟨p.objects,p.pairs⟩

theorem fold_equivalent {q : Request} {os : Array Object} {tables : Array (Option (Array Nat))} {out : Folded}
    (ok : fold q os tables = .ok out) : Equivalent os out.objects q.foreign := by
  unfold fold at ok
  obtain ⟨p,_,ok⟩ := LinkEdit.bind_read ok
  obtain ⟨_,valid,ok⟩ := LinkEdit.bind_read ok
  obtain ⟨_,real,ok⟩ := LinkEdit.bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at ok
  subst out
  exact ⟨p.folds,p.taken,p.moved,Valid.sound (of_decide_eq_true (LinkEdit.checked valid)),
    of_decide_eq_true (LinkEdit.checked real)⟩

/-- The behavior of a folded link, for any machine. Each layout of the folded
program has a layout of the original with the same events, the same computed
addresses and the same final state. In it, functions with a taken address have
the distinct addresses that their copies have in the output. -/
theorem Equivalent.behavior {os new : Array Object} {foreign : Name → Bool} (h : Equivalent os new foreign) :
    ∃ (m : Folds) (taken : List Key), ∀ l' : Layout Key Outside, ∃ l : Layout Key Outside,
      (∀ f ∈ taken, l.base f = l'.base (m.rep f)) ∧
      (∀ f ∈ taken, ∀ g ∈ taken, m.rep f = m.rep g → f = g) ∧
      ∀ (State Event : Type) (run' : Machine State Event) (n : Nat) (p : Point Key State),
        run run' (folded (program (view (definitions os) foreign os)) m.rep) l' (taken.map m.rep) n (p.map m.rep) =
          run run' (program (view (definitions os) foreign os)) l taken n p := by
  obtain ⟨m,taken,_,sound,_⟩ := h
  refine ⟨m,taken.toList,fun l' => ?_⟩
  obtain ⟨l,same,_⟩ := separate_layout sound l'
  exact ⟨l,same.base,sound.apart,fun _ _ run' n p => run_folded run' sound same n p⟩

end LinkIdentical
