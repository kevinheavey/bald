import LinkPicWriter

/-! Static x86-64 GOT lowering. A key identifies a selected symbol, not
its address: two aliases can be distinct, while references to the same
global across files share storage. Local keys include the file slot. -/
namespace LinkReference.Pic
open LinkLayout LinkPlan LinkObjects LinkResolve Relr.Elf

abbrev Key := Option Nat

/-- Relax only definitions whose input section is known, even when a
script can later attach an assignment to an output. This keeps the
GOT size stable while the script resolves its own assignments. -/
def relaxable (j : Job) (k : Key) : Bool :=
  (k.bind (lookup j.source.input)).any fun d => d.kind != 6 && !j.absoluteIds.contains d.sectionId

def moving (j : Job) (k : Key) : Bool :=
  relaxable j k || (k.bind (lookup j.source.input)).any fun d =>
    d.sectionId == 0 && j.options.definitions.any fun a =>
      a.owner.isSome && some a.defn.key == k

def symbolValue (j : Job) (l : Layout) (k : Key) :=
  ((k.bind (lookup j.source.input)).map (target l)).getD 0

/-- The word in a slot. A thread-local variable has no address in the
image, so its slot holds the distance from the thread pointer. -/
def slotValue (j : Job) (l : Layout) (k : Key) :=
  match k.bind (lookup j.source.input), j.threadPointer with
  | some d, some tp => if d.kind == 6 then (((target l d : Int) - tp) % modulus).toNat else target l d
  | _, _ => symbolValue j l k

def pointer (j : Job) (l : Layout) (got : Base) (keys : List Key) (k : Key) : Field :=
  let off := 8 * keys.idxOf k
  ⟨.abs64,got.file + off,got.address + off,slotValue j l k,0⟩

def indirect (l : Layout) (got : Base) (keys : List Key) (a : Site) : Field :=
  let b := atId l a.owner
  let off := 8 * keys.idxOf a.key
  let addr := match a.kind with
    | .signed32 | .abs64 => off
    | _ => got.address + off
  ⟨a.kind,b.file + a.offset,b.address + a.offset,addr,a.addend⟩

def difference (value base : Nat) := (((value : Int) - base) % modulus).toNat

def viaBase (got : Base) (code : Nat) (f : Field) :=
  if gotBaseRef code then { f with target := got.address }
  else if fromGot code then { f with target := difference f.target got.address }
  else f

/-- Read the instruction bytes from the literal sites. An adjacent
relocation may not supply an opcode, prefix or ModRM byte. -/
def literalAt (p : Part) (off : Nat) : Option Nat :=
  (p.block.sites.find? (fun a => a.kind == .literal && a.offset == off)).map (·.addend.toNat)

/-- An extra prefix may change the address space or operand width.
In particular, LEA and direct branches ignore an FS or GS base.
At an ambiguous instruction boundary, keep the indirect form. -/
def extraPrefix (p : Part) (start : Nat) :=
  start != 0 && (literalAt p (start-1)).any fun b =>
    (0x40 ≤ b && b ≤ 0x4f) ||
      [0x26,0x2e,0x36,0x3e,0x64,0x65,0x66,0x67,0xf0,0xf2,0xf3].contains b

structure Edit where
  offset : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- REX.W movq disp32(%rip),%reg becomes leaq; an indirect call
or jump becomes a six-byte direct branch with a 0x67 prefix.
All three instructions keep the original next RIP. -/
def relaxAt (p : Part) (a : Site) (code : Nat) : List Edit :=
  let n := a.offset
  if partPermissions p != 5 || a.addend != -4 then []
  else if code == 42 && n ≥ 3 && !extraPrefix p (n-3) &&
      (literalAt p (n-3)).any (fun b => b == 0x48 || b == 0x4c) &&
      literalAt p (n-2) == some 0x8b &&
      (literalAt p (n-1)).any (fun b => b &&& 0xc7 == 5) then
    [⟨n-2,0x8d⟩]
  else if code == 41 && n ≥ 2 && !extraPrefix p (n-2) &&
      literalAt p (n-2) == some 0xff then
    match literalAt p (n-1) with
    | some 0x15 => [⟨n-2,0x67⟩,⟨n-1,0xe8⟩]
    | some 0x25 => [⟨n-2,0x67⟩,⟨n-1,0xe9⟩]
    | _ => []
  else []

structure Use where
  site : Site
  edits : List Edit

def uses (j : Job) (relax : Bool) (p : Part) : List Use :=
  p.block.sites.filterMap fun a => do
    let code ← p.got.lookup a.offset
    guard (!slotless code)
    let edits := if relax && relaxable j a.key then relaxAt p a code else []
    return ⟨a,edits⟩

/-- Select by the original site, including its key and addend. -/
def keeps (us : List Use) (a : Site) :=
  us.any (fun u => decide (u.site = a) && u.edits.isEmpty)

theorem keeps_iff (us : List Use) (a : Site) : keeps us a ↔ Use.mk a [] ∈ us := by
  simp only [keeps,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff]
  constructor
  · rintro ⟨⟨s,es⟩,mem,rfl,rfl⟩
    exact mem
  · exact fun mem => ⟨⟨a,[]⟩,mem,rfl,rfl⟩

def keysOf (us : List Use) : List Key :=
  ((us.filter (·.edits.isEmpty)).map (·.site.key)).eraseDups

def gotKeys (j : Job) (relax : Bool) :=
  keysOf (j.parts.flatMap (uses j relax))

/-- A base-only link still needs an addressable GOT. Use one
reserved zero word when no symbol needs an entry. -/
def anchor (j : Job) (keys : List Key) : List Key :=
  if keys.isEmpty && j.parts.any (fun p => p.got.any (fun r => needsBase r.2))
  then [none] else []

/-- All edits are in-place substitutions. No symbol, relocation place
or branch to a later instruction moves as a consequence of relaxation. -/
def lowerSite (j : Job) (l : Layout) (got : Base) (keys : List Key)
    (p : Part) (us : List Use) (a : Site) : Field :=
  if keeps us a then
    indirect l got keys a
  else
    let f := place l (lookup j.source.input) a
    let edit := if a.kind == .literal then
      (us.flatMap Use.edits).find? (fun e => e.offset == a.offset) else none
    match edit with
    | none => viaBase got ((p.got.lookup a.offset).getD 0) f
    | some e => { f with addend := e.value }

def fields (j : Job) (l : Layout) (got : Base) (relax : Bool) : List Field :=
  let keys := gotKeys j relax
  let body := j.parts.flatMap fun p =>
    p.block.sites.map (lowerSite j l got keys p (uses j relax p))
  body ++ (keys ++ anchor j keys).map (pointer j l got keys)

/-- Include the original blocks as well as live parts. Compaction can
remove a frame section entirely. A stale reference to its ID must not
start pointing to a newly allocated GOT or dynamic table. -/
def freshId (j : Job) :=
  let last := j.source.blocks.foldl (fun n b => max n b.id) 0
  ((j.parts.map (·.block.id)) ++ j.absoluteIds).foldl max last + 1

def synthetic (j : Job) (id : Nat) (name : String) (size flags align : Nat) : Part :=
  ⟨⟨j.options.command,id,[],false,false,[],none⟩,size,flags,false,LinkReserved.ascii name,align,[],0,[],false,none⟩

def withGot (j : Job) (relax : Bool) : Job :=
  let keys := gotKeys j relax
  let count := keys.length + (anchor j keys).length
  if count == 0 then j else
    let got := synthetic j (freshId j) ".got" (8*count) 3 8
    let label : Objects.Symbol := ⟨LinkReserved.ascii "_GLOBAL_OFFSET_TABLE_",0,1,0,0,0⟩
    { j with parts := { got with labels := [label] } :: j.parts }

def staticPlan (j : Job) (relax : Bool) : ResultOf Plan := do
  let out := withGot j relax
  need (decide (Supported out) && covered j.source (layout out)) "invalid GOT placement"
  let l := layout out
  return ⟨directory out,fields j l (atId l (freshId j)) relax,target l j.start⟩

end LinkReference.Pic
