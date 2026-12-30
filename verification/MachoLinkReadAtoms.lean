import MachoLinkReadObject

/-! Dividing sections into atoms. Symbols divide a section if the file says
so with MH_SUBSECTIONS_VIA_SYMBOLS. The type of a section can also give it
separate records, such as strings, which symbols then only name. -/
namespace MachoLink
open CoreLink Read

namespace Read

/-- Pieces from `p` to `size` as starts and sizes, with a new one at each cut
in between. Cuts must be in ascending order, and may be repeated. -/
def pieces (size p : Nat) : List Nat → List (Nat × Nat)
  | [] => [(p,size-p)]
  | c::cs => if p < c ∧ c < size then (p,c-p) :: pieces size c cs else pieces size p cs

private def piecesLoop (size p : Nat) (done : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => ((p,size-p) :: done).reverse
  | c::cs => if p < c ∧ c < size then piecesLoop size c ((p,c-p) :: done) cs else piecesLoop size p done cs

/-- Sections can have more pieces than the stack has room for. -/
private def piecesFast (size p : Nat) (cs : List Nat) := piecesLoop size p [] cs

private theorem piecesLoop_eq (cs : List Nat) : piecesLoop size p done cs = done.reverse++pieces size p cs := by
  induction cs generalizing p done with
  | nil => simp [piecesLoop,pieces]
  | cons c cs ih => simp only [piecesLoop,pieces]; split <;> simp [ih]

@[csimp] private theorem pieces_fast : pieces = piecesFast := by
  funext size p cs
  simp [piecesFast,piecesLoop_eq]

/-- The pieces follow each other from `p` to `size`, so every byte is in
exactly one. -/
def Tiles (size : Nat) : Nat → List (Nat × Nat) → Prop
  | p, [] => p = size
  | p, x::xs => x.1 = p ∧ Tiles size (p+x.2) xs

theorem pieces_tile (cs : List Nat) (h : p ≤ size) : Tiles size p (pieces size p cs) := by
  induction cs generalizing p with
  | nil => exact ⟨rfl,show p+(size-p) = size by omega⟩
  | cons c cs ih =>
    simp only [pieces]
    split
    · next hc =>
      refine ⟨rfl,?_⟩
      show Tiles size (p+(c-p)) _
      rw [show p+(c-p) = c by omega]
      exact ih (by omega)
    · exact ih h

/-- No cut inside the section is lost. -/
theorem pieces_cut (sorted : cs.Pairwise (· ≤ ·)) (hc : c ∈ cs) (low : p < c) (high : c < size) :
    ∃ x ∈ pieces size p cs, x.1 = c := by
  have first : ∀ (cs : List Nat) (p : Nat), ∃ x ∈ pieces size p cs, x.1 = p := by
    intro cs
    induction cs with
    | nil => intro p; exact ⟨_,List.mem_singleton.2 rfl,rfl⟩
    | cons d ds ih =>
      intro p
      simp only [pieces]
      split
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · exact ih p
  induction cs generalizing p with
  | nil => simp at hc
  | cons d ds ih =>
    rw [List.pairwise_cons] at sorted
    simp only [pieces]
    rcases List.mem_cons.1 hc with rfl | hm
    · rw [ite_eq_left ⟨low,high⟩]
      obtain ⟨x,hx,h⟩ := first ds c
      exact ⟨x,List.mem_cons_of_mem _ hx,h⟩
    · have := sorted.1 c hm
      split
      · by_cases e : d = c
        · subst e
          obtain ⟨x,hx,h⟩ := first ds d
          exact ⟨x,List.mem_cons_of_mem _ hx,h⟩
        · obtain ⟨x,hx,h⟩ := ih sorted.2 hm (show d < c by omega)
          exact ⟨x,List.mem_cons_of_mem _ hx,h⟩
      · exact ih sorted.2 hm low

/-- Bytes of each record, for sections made of records of one size. -/
def recordSize (s : Section) : Option Nat :=
  match s.flags % 256 with
  | 0x3 => some 4
  | 0x4 | 0x5 => some 8
  | 0xe => some 16
  | _ =>
    if s.segment == "__DATA" && s.name == "__cfstring" then some 32
    else if s.segment == "__LD" && s.name == "__compact_unwind" then some 32
    else none

def isFrames (s : Section) : Bool := s.segment == "__TEXT" && s.name == "__eh_frame"

/-- Only zeros from `p` on. -/
def blank (b : ByteArray) (p : Nat) : Bool := (List.range (b.size-p)).all fun i => b.get! (p+i) == 0

/-- Where unwind records start. A length of zero is no record, and others can follow it. Zeros at the end are one piece. -/
def frameCuts (b : ByteArray) : Result (List Nat) := do
  let mut p := 0
  let mut cuts := []
  for _ in [:b.size/4+1] do
    if p == b.size then break
    cuts := p :: cuts
    let short ← field b p 4
    if short == 0 then
      if blank b p then break
      p := p+4
      continue
    let next ← if short == 0xffffffff then pure (p+12+(← field b (p+4) 8)) else pure (p+4+short)
    require (next ≤ b.size) s!"truncated unwind record at {p}"
    p := next
  return cuts.reverse

/-- Where a section must be divided, if its type says so. -/
def recordCuts (s : Section) : Result (Option (List Nat)) := do
  if zeroFilled s.flags then return none
  if s.flags % 256 == 2 then
    require (s.size == 0 || s.data.get! (s.size-1) == 0) "unterminated string"
    return some ((List.range s.size).filterMap fun i => if s.data.get! i == 0 then some (i+1) else none)
  if let some n := recordSize s then
    require (s.size % n == 0) s!"size {s.size} is not a multiple of {n}"
    return some ((List.range (s.size/n)).map (n*·))
  if isFrames s then return some (← frameCuts s.data)
  return none

/-- N_ALT_ENTRY: a name inside an atom that starts elsewhere. -/
def Symbol.divides (y : Symbol) : Bool := y.desc &&& 0x200 == 0

/-- Position of the last of `n` ascending starts that is not after `p`. -/
def lastBefore (start : Nat → Nat) (n p : Nat) : Nat := Id.run do
  let mut low := 0
  let mut high := n
  for _ in [:n.log2+1] do
    if low+1 < high then
      let middle := (low+high)/2
      if start middle ≤ p then low := middle else high := middle
  return low

/-- Share out the symbols of a section among its pieces. -/
def shareSymbols (f : ObjectFile) (s : Section) (starts rows : Array Nat) : Array (Array Nat) :=
  rows.foldl (init := .replicate starts.size #[]) fun out i =>
    out.modify (lastBefore (starts[·]!) starts.size (f.symbols[i]!.value-s.address)) (·.push i)

/-- Share out the fixups, whose offsets then count from their piece. -/
def shareFixups (s : Section) (parts : Array (Nat × Nat)) : Result (Array (Array Fixup)) :=
  s.fixups.foldlM (init := .replicate parts.size #[]) fun out x => do
    let k := lastBefore (parts[·]!.1) parts.size x.offset
    let (start,size) := parts[k]!
    require (start ≤ x.offset && x.offset+x.kind.width ≤ start+size)
      s!"relocated field at {x.offset} crosses atoms"
    return out.modify k (·.push { x with offset := x.offset-start })

def cutsOf (f : ObjectFile) (s : Section) (rows : Array Nat) : Result (List Nat) := do
  if let some cuts ← recordCuts s then return cuts
  if !f.atoms then return []
  let dividing := rows.filter fun i => Symbol.divides f.symbols[i]!
  return (dividing.map fun i => f.symbols[i]!.value-s.address).toList.mergeSort

/-- The atoms of section `index`, whose symbols are at `rows`. -/
def divide (f : ObjectFile) (index : Nat) (s : Section) (rows : Array Nat) : Result (Array Atom) := do
  let parts := (pieces s.size 0 (← cutsOf f s rows)).toArray
  let symbols := shareSymbols f s (parts.map (·.1)) rows
  let fixups ← shareFixups s parts
  return parts.mapIdx fun k part => ⟨index,part.1,part.2,symbols[k]!,fixups[k]!⟩

/-- The atoms cover their section without gaps or overlaps. -/
theorem divide_tiles (h : divide f index s rows = .ok atoms) :
    Tiles s.size 0 (atoms.toList.map fun a => (a.start,a.size)) := by
  simp only [divide,bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · injection h with h
      subst h
      have same : ∀ (xs : List (Nat × Nat)) (g : Nat → Nat × Nat → Atom),
          (∀ k x, ((g k x).start,(g k x).size) = x) →
          (xs.mapIdx g).map (fun a => (a.start,a.size)) = xs := by
        intro xs g hg
        apply List.ext_getElem <;> simp [hg]
      rw [Array.toList_mapIdx,same _ _ (fun _ _ => rfl)]
      exact pieces_tile _ (Nat.zero_le _)

/-- The atom that an offset leads to, among those of one section. The end of
a section belongs to its last atom. -/
def atomAt (atoms : Array Atom) (offset : Nat) : Option Nat :=
  let k := lastBefore (atoms[·]!.start) atoms.size offset
  match atoms[k]? with
  | some a => if a.start ≤ offset ∧ offset ≤ a.start+a.size then some k else none
  | none => none

theorem atomAt_contains (h : atomAt atoms offset = some k) :
    ∃ a, atoms[k]? = some a ∧ a.start ≤ offset ∧ offset ≤ a.start+a.size := by
  simp only [atomAt] at h
  split at h
  · next a ha =>
    split at h
    · next inside =>
      injection h with h
      subst h
      exact ⟨a,ha,inside⟩
    · contradiction
  · contradiction

end Read

/-- The atoms of each section, in the order of the sections. -/
def ObjectFile.divide (f : ObjectFile) : Result (Array (Array Atom)) := label f.path do
  let mut rows := Array.replicate f.sections.size #[]
  for h : i in [:f.symbols.size] do
    if let .inside k := (f.symbols[i]'h.upper).location then rows := rows.modify k (·.push i)
  f.sections.mapIdxM fun i s => label s!"{s.segment},{s.name}" (Read.divide f i s rows[i]!)

end MachoLink
