import LinkSectionAudit
import LinkReferenceStartup

/-! A split .init or .fini routine has a single entry. Recover the
fall-through pieces in input order and check every intervening byte.
Only the full audit can use the section directory as an anchor. -/
namespace LinkObjects.StartupAudit
open LinkReference LinkReference.Packing Relr.Elf Relr.Elf.Objects Relr.Mapping Hints

/-- One-byte NOPs from the reference writer, and the longer encodings
used by GNU ld and Bald for alignment on x86-64. -/
def nops : List (List Nat) :=
  [[0x90], [0x66,0x90], [0x0f,0x1f,0], [0x0f,0x1f,0x40,0], [0x0f,0x1f,0x44,0,0],
   [0x66,0x0f,0x1f,0x44,0,0], [0x0f,0x1f,0x80,0,0,0,0], [0x0f,0x1f,0x84,0,0,0,0,0],
   [0x66,0x0f,0x1f,0x84,0,0,0,0,0], [0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]]

def decode : Nat → List Nat → Bool
  | 0, xs => xs.isEmpty
  | n+1, xs =>
    if xs.isEmpty then true else
    match nops.find? (·.isPrefixOf xs) with
    | none => false
    | some word => decode n (xs.drop word.length)

theorem complete_words {n : Nat} {xs : List Nat} (ok : decode n xs) :
    ∃ words : List (List Nat), (∀ w ∈ words, w ∈ nops) ∧ words.flatten = xs := by
  induction n generalizing xs with
  | zero =>
    have h : xs = [] := List.isEmpty_iff.mp ok
    exact ⟨[],by simp,h.symm⟩
  | succ n ih =>
    rw [decode] at ok
    split at ok
    · rename_i h
      exact ⟨[],by simp,(List.isEmpty_iff.mp h).symm⟩
    split at ok
    · contradiction
    rename_i w h
    obtain ⟨ws,all,e⟩ := ih ok
    refine ⟨w :: ws,List.forall_mem_cons.mpr ⟨List.mem_of_find?_eq_some h,all⟩,?_⟩
    rw [List.flatten_cons,e]
    have pre := List.find?_some h
    obtain ⟨ys,rfl⟩ := List.isPrefixOf_iff_prefix.mp pre
    simp

def groups (j : Job) : List (List Part) :=
  if j.options.script.isSome then [] else
  let code := j.parts.filter fun p => startup p.name p.flags
  if code.isEmpty then [] else
    [".init",".fini"].filterMap fun n =>
      let parts := code.filter fun p => p.name == n.toList.map Char.toNat
      if parts.isEmpty then none else some parts

private def gaps (b : ByteArray) (ps : List Segment) (xs : List Piece) :=
  (xs.zip xs.tail).all fun (a,t) =>
    let n := t.addr - a.stop
    n == 0 || !Startup.fallThrough a t || (n < page && (mapRange ps b.size a.stop n).any fun off =>
      decode n (Relr.Store.read (bytes b) off n))

/-- Replay the actual output groups from the script. An output can
rename a routine or contain other code before and after it. -/
private def scripted (j : Job) (b : ByteArray) (ps : List Segment) := Id.run do
  let some src := j.options.script | return true
  if !j.parts.any (fun p => startup p.name p.flags) then return true
  let some plan := ScriptLayout.replay src j (ScriptLayout.tableSize b) | return false
  return plan.groups.all fun g => gaps b ps (place (g.requested.getD 0) g.parts g.padding)

private def addresses (xs : List Piece) : Addresses := xs.map fun p => (p.part.block.id,p.addr)

/-- For a named image require a unique matching executable section.
Symbol values are still checked against the inferred positions. -/
def hints (j : Job) (b : ByteArray) (out : FileInfo) (ps : List Segment) : ResultOf Addresses := do
  need (scripted j b ps) "invalid scripted startup padding"
  let gs := groups j
  if gs.isEmpty then return []
  let table := SectionAudit.index b out
  let mut result := []
  for parts in gs do
    let first :: _ := parts | continue
    let [(_,s)] := SectionAudit.matching table first.name | throw "missing or split startup section"
    let off := number b 40 8 + 64*s.index
    let base := number b (off+16) 8
    let align := max 1 (number b (off+48) 8)
    let pieces := place base parts []
    need (s.kind == 1 && s.flags &&& outputMask == 6 && maxAlignment % align == 0 &&
      base % align == 0 && parts.all (fun p => align % max 1 p.alignment == 0) &&
      base + s.size == finish base parts [] && (s.size == 0 || mapRange ps b.size base s.size == some s.start) &&
      gaps b ps pieces) "invalid startup section or padding"
    result := addresses pieces ++ result
  return result

private def recover (known : Addresses) (parts : List Part) : Option (List Piece) := do
  let first :: _ := parts | none
  let base ← known.lookup first.block.id
  return place base parts []

/-- One routine may be the only caller of the other. Once its first
address is known, follow references from all its anonymous fragments.
Never replace a previously recovered address. -/
def extend (j : Job) (b : ByteArray) (ps : List Segment) (follow : Addresses → Addresses)
    (initial : Addresses) : Option Addresses := do
  guard (scripted j b ps)
  let gs := groups j
  let mut known := initial
  for _ in [0:gs.length] do
    let extra := (gs.filterMap (recover known)).flatMap addresses
    let more := extra.filter fun (id,_) => (known.lookup id).isNone
    if more.isEmpty then break
    known := follow (more ++ known)
  for parts in gs do
    let xs ← recover known parts
    guard (xs.all (fun p => known.lookup p.part.block.id == some p.addr) && gaps b ps xs)
  return known

end LinkObjects.StartupAudit
