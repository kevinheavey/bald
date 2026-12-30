import PeLinkOlder
import PeLinkConfirm

/-! **The claim's rules for symbols, slots and fields without hash maps**, for examples. The kernel can't run a hash map, since it knows nothing about the hash of a string. So each
function here gets the names as `find` and the addresses as `at_`, and is the claim's for those of a link and an image. `decide +kernel` can then run it. -/
namespace PeLink.Meaning.Mirror
open CoreLink PeLink.Link Relr

/-- A table with these names, and what it finds. -/
def table (names : List (Global Claim)) : CoreLink.Table Claim :=
  { files := #[], globals := names.toArray, index := names.zipIdx.foldr (fun p m => m.insert p.1.name p.2) ∅ }
def found (names : List (Global Claim)) (name : String) : Option (Global Claim) := ((names.zipIdx.find? (·.1.name == name)).map (·.2)).bind (names.toArray[·]?)

theorem table_find (names : List (Global Claim)) : (table names).find? = found names := by
  funext name
  unfold Table.find? table found
  dsimp only
  congr 1
  induction names.zipIdx with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    split
    · next h => rw [h]; rfl
    · next h => rw [Bool.not_eq_true] at h; rw [h]; exact ih

/-- An image with these addresses, and what it finds. -/
def image (places : List (Thing × Nat)) : Image := { place := places.foldr (fun p m => m.insert p.1 p.2) ∅ }
def addressed (places : List (Thing × Nat)) (t : Thing) : Option Nat := (places.find? (·.1 == t)).map (·.2)

theorem image_at (places : List (Thing × Nat)) : (image places).at = addressed places := by
  funext t
  unfold Image.at image addressed
  dsimp only
  induction places with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons,Std.HashMap.getElem?_insert,List.find?_cons]
    split
    · next h => rw [h]; rfl
    · next h => rw [Bool.not_eq_true] at h; rw [h]; exact ih

section
variable (l : Link) (find : String → Option (Global Claim)) (at_ : Thing → Option Nat)

def follow : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, p =>
    match l.resolved.files[p.1]? with
    | some (.object o) => do
      let s ← o.symbols[p.2]?
      if !s.isGlobal then return p
      let d ← (find s.name).bind (·.chosen)
      if (d.file,d.symbol) != p then follow fuel (d.file,d.symbol)
      else match s.weak with
        | some w => follow fuel (p.1,w.fallback)
        | none => return p
    | _ => some p

def definition (f k : Nat) : Option (Nat × Nat) := follow l find (2*l.resolved.table.globals.size+2) (f,k)
def named (name : String) : Option (Nat × Nat) := ((find name).bind (·.chosen)).bind fun d => definition l find d.file d.symbol

private def fieldTarget (s : Section) (offset : Nat) : Option Nat := (s.fixups.find? (·.offset == offset)).map (·.target)

private def inside (f k : Nat) : Option (Nat × Nat × Nat) := do
  let d ← definition l find f k
  let s ← (← l.object? d.1).symbols[d.2]?
  match s.location with
  | .inside n => some (d.1,n,s.value)
  | _ => none

private def textAt (f k skip : Nat) : Option (Nat × String) := do
  let (g,n,p) ← inside l find f k
  let d := (← l.section? g n).data
  return (Elf.number d p 2,text d (p+skip) d.size)

def slotOf (f n : Nat) : Option (String × ImportName) := do
  let some (.object o) := l.resolved.files[f]? | match l.resolved.files[f]? with
    | some (.import i) => if n = 0 then some (i.library.toLower,i.source) else none
    | _ => none
  let s ← o.sections[n]?
  if !s.name.startsWith ".idata$5" || s.size == 0 then none
  let head ← o.sections.find? fun s => s.name.startsWith ".idata$7"
  let (g,_) ← definition l find f (← fieldTarget head 0)
  let row ← (← l.object? g).sections.find? fun s => s.name.startsWith ".idata$2"
  let (_,library) ← textAt l find g (← fieldTarget row 12) 0
  match fieldTarget s 0 with
  | some k => let (hint,name) ← textAt l find f k 2; some (library.toLower,.named name hint)
  | none => some (library.toLower,.ordinal (Elf.number s.data 0 2))

def discarded (file : Nat) (o : ObjectFile) (n : Nat) : Bool :=
  match (o.sections[n]!.comdat).bind (·.leader) with
  | some k =>
    let s := o.symbols[k]!
    s.isGlobal && ((find s.name).bind (·.chosen)).any fun d => d.file != file || d.symbol != k
  | none => false

def meaning (g j : Nat) : Result Link.Referent :=
  match l.resolved.files[g]? with
  | some (.import i) =>
    .ok (.place (if j = 0 ∨ i.kind ≠ .code then .slot g 0 else .jump g) 0)
  | some (.object o) => do
    let s ← must o.symbols[j]? s!"{o.path}: no symbol {j}"
    match s.location with
    | .absolute => return .number s.value
    | .inside n =>
      if g = 0 ∧ n = 0 then return .place (.made s.name) 0
      require (!discarded find g o n) s!"{o.path}: {s.name} is in a discarded section"
      return .place (if (slotOf l find g n).isSome then .slot g n else .part g n) s.value
    | _ => throw s!"undefined symbol {s.name}"
  | none => .error "no such file"

def absent (file row : Nat) : Bool := match l.resolved.files[file]? with
  | some (.object o) => (o.symbols[row]?).any fun s => ((find s.name).bind (·.chosen)).any (·.claim matches .fallback _ true _)
  | _ => false

def unmet (file row : Nat) : Bool :=
  l.resolved.weaks == .first && match l.resolved.files[file]? with
    | some (.object o) => (o.symbols[row]?).any fun s => s.needs &&
      ((find s.name).bind (·.chosen)).any (·.claim matches .fallback _ true _)
    | _ => false

def referent (f k : Nat) : Result Link.Referent :=
  if unmet l find f k then .error "undefined symbol that other files can do without" else
  match definition l find f k with
  | some (g,j) => meaning l find g j
  | none => do
    let s ← must ((l.object? f).bind (·.symbols[k]?)) "no such symbol"
    match named l find ("__imp_" ++ s.name) with
    | some (g,j) => match ← meaning l find g j with
      | .place t 0 => return .imported t
      | _ => throw s!"{s.name} is not an import"
    | none =>
      require ((find s.name).any (·.chosen.isSome)) s!"undefined symbol {s.name}"
      return .number 0

def lists (f : Nat) (q : Fixup) : Bool :=
  l.options.machine == .i386 && match referent l find f q.target with
    | .ok (.place (.made name) _) => ["___safe_se_handler_table","___safe_se_handler_count"].contains name
    | _ => false

def reach (f k : Nat) (t : Thing) (offset : Nat) : Option Nat := if l.whole f k then (at_ t).map (·+offset) else (at_ t).map (·+offset)

def target (x : Output) (f : Nat) (q : Fixup) : Result (Reloc.Target × Option Nat) := do
  let place := fun (t : Thing) (offset : Nat) => do
    let a ← must (reach l at_ f q.target t offset) s!"{repr t} has no address"
    let inside := if at_ t = some (a-offset) then a-offset else a
    return (({ rva := a, origin := (x.origin inside).map (Int.ofNat ·), number := (x.around inside).map (·.1) } : Reloc.Target),a)
  match ← referent l find f q.target with
  | .number n => return ({ rva := (n : Int)-x.view.base, absolute := true },none)
  | .place t offset => return ((← place t offset).1,none)
  | .imported t => let (t,a) ← place t 0; return (t,some a)

def fields (x : Output) (f : Nat) (s : Section) : Result (List Field) :=
  s.fixups.toList.filterMapM fun q => do
    match ← l.rule? q with
    | none => return none
    | some rule =>
      if lists l find f q then return none
      let (target,correction) ← label s!"field at {q.offset}" (target l find at_ x f q)
      return some ⟨q.offset,rule,target,q.addend,← CoreLink.field s.data q.offset rule.field.width,correction,absent l find f q.target⟩

def completed (f n : Nat) (s : Section) : List (Nat × Nat) :=
  (match (match named l find l.threads with
    | some (g,j) => meaning l find g j
    | none => .error s!"undefined symbol {l.threads}" : Result Link.Referent) with
    | .ok (.place (.part g m) p) => if g = f ∧ m = n then [(p+4*l.options.machine.width+4,4)] else []
    | _ => []) ++
  if l.options.machine = .i386 then (s.fixups.toList.filter (lists l find f)).map fun q => (q.offset,4) else []

def pointer? (f n : Nat) : Option Thing := do
  let s ← l.section? f n
  let w := l.options.machine.width
  let [q] := s.fixups.toList | none
  if s.flags &&& 0xa0000000 != 0 || s.size != w || q.offset != 0 || q.addend != 0 || Elf.number s.data 0 w != 0 then none
  let some r := (l.rule? q).toOption.join | none
  if r.formula ≠ .address ∨ r.field.width ≠ w then none
  match referent l find f q.target with
  | .ok (.imported t) => some t
  | _ => none

end

section
variable {l : Link} {find : String → Option (Global Claim)} (h : l.resolved.table.find? = find)
include h

theorem follow_eq (n : Nat) : ∀ p : Nat × Nat, l.resolved.follow n p = follow l find n p := by
  subst h
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro p
    unfold Resolved.follow follow
    simp only [ih]
    rfl

theorem definition_eq (f k : Nat) : l.resolved.definition f k = definition l find f k := follow_eq h _ _
theorem named_eq (name : String) : l.resolved.named name = named l find name := by
  unfold Resolved.named named; subst h; simp only [definition_eq rfl]
theorem slotOf_eq (f n : Nat) : l.slotOf f n = slotOf l find f n := by
  have d : l.resolved.definition = definition l find := funext fun f => funext (definition_eq h f)
  unfold slotOf textAt inside
  rw [← d]; rfl
theorem meaning_eq (g j : Nat) : l.meaning g j = meaning l find g j := by
  have d : l.slotOf = slotOf l find := funext fun f => funext (slotOf_eq h f)
  unfold meaning
  rw [← d]; subst h; rfl
theorem referent_eq (f k : Nat) : l.referent f k = referent l find f k := by
  have a : l.meaning = meaning l find := funext fun f => funext (meaning_eq h f)
  have b : l.resolved.definition = definition l find := funext fun f => funext (definition_eq h f)
  have c : l.resolved.named = named l find := funext (named_eq h)
  unfold referent
  rw [← a,← b,← c]; subst h; rfl
theorem lists_eq (f : Nat) (q : Fixup) : l.lists f q = lists l find f q := by unfold lists; rw [← referent_eq h]; rfl
theorem completed_eq (f n : Nat) (s : Section) : l.completed f n s = completed l find f n s := by
  have a : l.meaning = meaning l find := funext fun f => funext (meaning_eq h f)
  have b : l.lists f = lists l find f := funext (lists_eq h f)
  unfold completed
  rw [← a,← b,← named_eq h]; rfl
theorem pointer_eq (f n : Nat) : l.pointer? f n = pointer? l find f n := by
  have a : l.referent = referent l find := funext fun f => funext (referent_eq h f)
  unfold pointer?
  rw [← a]; rfl

variable {im : Image} {at_ : Thing → Option Nat} (k : im.at = at_) (fresh : im.routes = {})
include k fresh

omit h in
theorem reach_eq (f j : Nat) (t : Thing) (offset : Nat) : l.reach im f j t offset = reach l at_ f j t offset := by
  unfold Link.reach reach Image.reach
  rw [k,fresh]
  cases t <;> simp
theorem target_eq (x : Output) (f : Nat) (q : Fixup) : l.target x im f q = target l find at_ x f q := by
  have a : l.referent = referent l find := funext fun f => funext (referent_eq h f)
  have b : l.reach im = reach l at_ := funext fun f => funext fun j => funext fun t => funext (reach_eq k fresh f j t)
  unfold target
  rw [← a,← b,← k]; rfl
theorem fields_eq (x : Output) (f : Nat) (s : Section) : l.fields x im f s = fields l find at_ x f s := by
  have a : l.target x im = target l find at_ x := funext fun f => funext (target_eq h k fresh x f)
  have b : l.lists = lists l find := funext fun f => funext (lists_eq h f)
  unfold fields
  rw [← a,← b]; subst h; rfl
end

#print axioms fields_eq
#print axioms completed_eq
#print axioms pointer_eq
end PeLink.Meaning.Mirror
