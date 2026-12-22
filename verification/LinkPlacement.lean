import LinkInvocation

/-! Recover an independent static placement from the Rust cache and the
replacement state for its generation. No output symbol table is used. -/
namespace LinkObjects.Placement
open LinkPlan Relr.Elf Relr.Mapping

private def round8 (n : Nat) := ((n+7)/8)*8

structure Copy where
  sec : Nat
  size : Nat
  file : Nat
  deriving Repr

-- Linux CacheEntryRecord and x86-64 PatchBlobHeader. Section flags
-- determine the number of stored sizes, hashes and proof windows.
private def copies (incremental : Bool) (b : ByteArray) : ResultOf (List Copy) := do
  let n := number b 0 4
  let count := number b 4 4
  need (112+n ≤ b.size && bytes b 24 &&& 1 == incremental.toNat && bytes b 25 == 2)
    "invalid static placement header"
  let flags := Relr.Store.read (bytes b) 112 n
  let sizes := (flags.filter fun f => f &&& 56 == 0 || f &&& 56 == 8).length
  let hashes := (flags.filter fun f => f &&& 56 == 0).length
  let windows := (flags.filter fun f => f &&& 4 != 0).length
  -- Only the incremental layout stores the per-section relocation
  -- snapshot offsets and lengths. The ordinary cache compares bodies.
  let snapshots := if incremental then 2*round8 (4*n) else 0
  let sym := 112 + round8 n + round8 (4*sizes) + 8*(hashes+windows) +
    snapshots + round8 (4*number b 28 4)
  let start := sym + 8*(number b 32 4 + number b 44 4) + 16*number b 68 4
  need (start+16*count ≤ b.size) "truncated placement jobs"
  let mut jobs := []
  for i in [:count] do
    let p := start+16*i
    let sec := number b p 4
    let size := number b (p+4) 4
    let file := number b (p+8) 8
    need (sec > 0 && sec < n && (size == 0) == (file == 2^64-1)) "invalid copy job"
    if size != 0 then jobs := Copy.mk sec size file :: jobs
  return jobs.reverse

private def names (v : Invocation) (cmd : LinkConfig.Command) : ResultOf (List String) := do
  let some path := cmd.archive | return cmd.regular
  let b ← v.file path
  let (_,ms) ← Ar.read b cmd.regular.length
  let keys ← ms.mapM fun m => do
    let name ← m.label
    return s!"{path}({name})"
  return cmd.regular ++ keys

private def original (b : ByteArray) (cmd : LinkConfig.Command) (keys : List String) (size : Nat) :
    ResultOf (List (Nat × List Copy)) := do
  let start := 248+1026*8
  let n := number b 16 8
  need ((b.extract 0 8).data == "BALDHCF\x00".toUTF8.data && number b 8 4 == 152 &&
    start+n*152 ≤ b.size && number b 24 8 == b.size && number b 120 8 == size &&
    number b 216 16 + number b 232 16 == 2^128-1) "invalid placement cache"
  let mut rows := []
  for i in [:n] do
    let p := start+152*i
    let off := number b p 8
    let len := number b (p+8) 4
    let data := number b (p+136) 8
    let stop := data + number b (p+144) 8
    need (off+len ≤ b.size && stop ≤ b.size) "invalid placement entry"
    let some name := String.fromUTF8? (b.extract off (off+len)) | throw "bad cache key"
    if some name == cmd.archive then
      need (stop == data+16) "invalid archive placement marker"
      continue
    let some idx := keys.findIdx? (· == name) | throw "unknown placement key"
    rows := (idx, ← copies cmd.incremental (b.extract data stop)) :: rows
  return rows.reverse

-- State::encoded is a length-prefixed stream of 64-bit words and names.
private abbrev Read := StateT Nat (Except String)

private def take (b : ByteArray) (n : Nat) : Read Nat := do
  let p ← get
  if p+n > b.size then throw "truncated replacement state"
  set (p+n)
  return p

private def word (b : ByteArray) : Read Nat := do
  return number b (← take b 8) 8

private def text (b : ByteArray) : Read String := do
  let len ← word b
  let p ← take b len
  let some name := String.fromUTF8? (b.extract p (p+len)) | throw "bad replacement name"
  return name

private def many {α : Type} (b : ByteArray) (f : Read α) : Read (List α) := do
  let num ← word b
  if num > (b.size - (← get))/8 then throw "invalid replacement count"
  let mut values := []
  for _ in [:num] do values := (← f) :: values
  return values.reverse

structure Definition where
  name : String
  entry : Nat
  room : Nat
  flags : Nat
  body : Nat
  deriving Repr

structure Replacement where
  idx : Nat
  ranges : List (Nat × Nat × Nat)
  defs : List Definition
  placed : List (Nat × Nat)
  deriving Repr

private def replaced (b : ByteArray) (keys : List String) : Read Replacement := do
  let path ← text b
  let some idx := keys.findIdx? (· == path) | throw "unknown replacement key"
  let _ ← word b -- object hash
  let ranges ← many b (do return (← word b, ← word b, ← word b))
  if (← word b) != 0 then throw "unexpected replacement TLS"
  let _ ← many b (text b)
  let defs ← many b (do return Definition.mk (← text b) (← word b) (← word b) (← word b) (← word b))
  for _ in [:4] do let _ ← many b (text b)
  let calls ← word b
  let _ ← take b (24*(calls-1))
  let _ ← word b -- owner
  if (← word b) != 0 || (← word b) != 2^64-1 then throw "unexpected debug or partial replacement"
  let _ ← take b 16 -- TLS shape and uses
  if (← word b) != 0 then throw "unexpected TLS reads"
  let _ ← word b -- quiet signature
  let placed ← many b (do return (← word b, ← word b))
  let _ ← word b -- note hash
  return ⟨idx,ranges,defs,placed⟩

private def state (b : ByteArray) (keys : List String) : Read (List Replacement) := do
  -- Magic, generation, output size, thirteen areas, five symbol words,
  -- empty abbreviations, bounds-unused and shared-ownership flags.
  let _ ← take b 512
  if (← word b) != 0 then throw "unexpected replacement imports"
  let _ ← many b (do let _ ← text b; take b 40)
  let rows ← many b (replaced b keys)
  if (← word b) != 0 || (← get)+4 != b.size then throw "unexpected replacement trailer"
  return rows

/-- A stale file may survive a full link. Match the generation and
output size before interpreting any of its replacement rows. -/
def current (cache b : ByteArray) : Bool :=
  b.size ≥ 32 && (b.extract 8 24).data == (cache.extract 44 60).data &&
    number b 24 8 == number cache 120 8

private def absent (cache : ByteArray) : ResultOf (List Replacement) := do
  need (number cache 216 16 == 0) "missing committed replacement state"
  return []

private def committed (cache b : ByteArray) (keys : List String) : ResultOf (List Replacement) := do
  -- Capture checks the full XXH3 identity. Independently relate its four
  -- words to the side file's checksum. Rust maps the zero hash to one.
  let id := number cache 216 16
  let check := number b (b.size - 4) 4
  let folded := (id ^^^ (id >>> 32) ^^^ (id >>> 64) ^^^ (id >>> 96)) % 2^32
  need (id != 0 && (check == folded || (id == 1 && check == 0))) "replacement revision mismatch"
  return (← (state b keys).run 0).1

private def replacements (cache b : ByteArray) (keys : List String) : ResultOf (List Replacement) :=
  if b.size = 0 then absent cache
  else if b.size ≥ 32 ∧ (b.extract 0 8).data == "BALDERPS".toUTF8.data then
    if current cache b then committed cache b keys else absent cache
  else .error "invalid replacement state"

structure Piece where
  base : Base
  size : Nat
  deriving DecidableEq, Repr

/-- A physical alias has to agree in both coordinate systems and extent.
The caller decides which sections are eligible for read-only sharing. -/
def Piece.same (x y : Piece) :=
  x.base.address = y.base.address ∧ x.base.file = y.base.file ∧ x.size = y.size

def Piece.apart (x y : Piece) :=
  (x.base.file + x.size ≤ y.base.file ∨ y.base.file + y.size ≤ x.base.file) ∧
  (x.base.address + x.size ≤ y.base.address ∨ y.base.address + y.size ≤ x.base.address)

def Safe (share : Piece → Bool) (ps : List Piece) :=
  ∀ x ∈ ps, 0 < x.size ∧ x.base.address + x.size ≤ 2^64 ∧
    ∀ y ∈ ps, x = y ∨ x.apart y ∨ (share x ∧ share y ∧ x.same y)

instance (share : Piece → Bool) (ps : List Piece) : Decidable (Safe share ps) := by
  unfold Safe Piece.apart Piece.same
  infer_instance

def Piece.contains (x : Piece) (p : Nat) (coord : Base → Nat) :=
  coord x.base ≤ p ∧ p < coord x.base + x.size

variable {ps : List Piece} {share : Piece → Bool} {x y : Piece}

theorem Safe.overlap (ok : Safe share ps) (hx : x ∈ ps) (hy : y ∈ ps) {p : Nat}
    (hit : (x.contains p Base.file ∧ y.contains p Base.file) ∨
           (x.contains p Base.address ∧ y.contains p Base.address)) :
    x = y ∨ (share x ∧ share y ∧ x.same y) := by
  rcases (ok x hx).2.2 y hy with e | disjoint | alias
  · exact .inl e
  · unfold Piece.contains at hit
    unfold Piece.apart at disjoint
    omega
  · exact .inr alias

/-- Any queue of subrange writes confined to other physical owners
preserves every byte of a retained section, even if it has many names. -/
theorem Safe.preserved (ok : Safe share ps) (hx : x ∈ ps)
    (b : Relr.Store.File) (ws : List Relr.Store.Write)
    (owners : ∀ w ∈ ws, ∃ z ∈ ps, ¬ x.same z ∧ z.base.file ≤ w.offset ∧
      w.offset + w.bytes.length ≤ z.base.file + z.size) :
    Relr.Store.read (Relr.Store.queue b ws) x.base.file x.size =
      Relr.Store.read b x.base.file x.size := by
  apply Relr.Store.read_frame
  intro w hw
  obtain ⟨z,hz,different,lo,hi⟩ := owners w hw
  rcases (ok x hx).2.2 z hz with rfl | apart | alias
  · exact False.elim (different ⟨rfl,rfl,rfl⟩)
  · have := apart.1
    omega
  · exact False.elim (different alias.2.2)

/-- Recover the address from a physical copy job without using a symbol.
Round-trip the entire interval through the program header mapping. -/
private def copied (ps : List Segment) (size idx : Nat) (r : Copy) : ResultOf Piece := do
  let some s := ps.find? (fun s =>
    s.kind == 1 && s.offset ≤ r.file && r.file+r.size ≤ s.offset+s.filesz)
    | throw "unmapped copy job"
  let addr := s.vaddr + (r.file-s.offset)
  need (mapRange ps size addr r.size == some r.file) "invalid copy mapping"
  return ⟨⟨r.sec + LinkIndex.stride * idx,addr,r.file⟩,r.size⟩

private def moved (ps : List Segment) (b : ByteArray) (r : Replacement) : ResultOf (List Piece) := do
  let jumps := r.defs.filter fun d => d.entry != d.body
  let extra := jumps.map fun d => (d.entry,d.room,1)
  need (r.ranges.drop r.placed.length == extra && r.placed.length ≤ r.ranges.length)
    "invalid retained jump range"
  let mut pieces := []
  for (sec,addr) in r.placed, (base,len,exec) in r.ranges do
    need (0 < sec && sec < 65536 && base == addr) "inconsistent replacement section"
    if len == 0 then continue
    let some off := mapRange ps b.size addr len | throw "unmapped replacement"
    let some idx := ps.findIdx? (hit addr) | throw "missing replacement load"
    need (exec == number b (number b 32 8 + idx*56 + 4) 4 % 2) "replacement permissions"
    pieces := Piece.mk ⟨sec + LinkIndex.stride * r.idx,addr,off⟩ len :: pieces
  return pieces.reverse

structure Metadata where
  pieces : List Piece
  replaced : List Replacement
  deriving Repr

def decode (v : Invocation) (b cache side : ByteArray) : ResultOf Metadata := do
  let cmd ← LinkConfig.parse v.args
  let keys ← names v cmd
  let rows ← original cache cmd keys b.size
  let changes ← replacements cache side keys
  let ids := rows.map Prod.fst
  let overrides := changes.map Replacement.idx
  need (decide (keys.Nodup ∧ ids.Nodup ∧ overrides.Nodup ∧ ∀ i ∈ overrides, i ∈ ids))
    "ambiguous placement owner"
  let start := number b 32 8
  let n := number b 56 2
  need (start ≥ 64 && number b 54 2 == 56 && start+n*56 ≤ b.size) "placement PHDR extent"
  let ps := (List.range n).map (fun i => header b 8 (start+i*56))
  need (layoutOk ps b.size) "invalid placement segments"
  let mut pieces := []
  for (idx,jobs) in rows do
    if let some r := changes.find? (fun r => r.idx == idx) then
      pieces := (← moved ps b r) ++ pieces
    else
      pieces := (← jobs.mapM (copied ps b.size idx)) ++ pieces
  return ⟨pieces,changes⟩

/-- Put decoded coordinates in the static audit's reverse part order.
An absolute assignment consumes no copied storage. -/
def layout (j : Job) (m : Metadata) : Layout :=
  let bases := m.pieces.map Piece.base
  let initial := j.absoluteBases
  j.parts.foldl (fun l p => atId bases p.block.id :: l) initial

def definitions (b : ByteArray) (j : Job) (l : Layout) (r : Replacement) : Bool :=
  r.defs.all fun d => Id.run do
    let k := key (d.name.toList.map Char.toNat)
    let some win := oracle j.source.input k | return false
    if win.sectionId / LinkIndex.stride != r.idx || target l win != d.body then return false
    if k != Forward.name then return d.entry == d.body
    -- A public entry may move independently of its symbol table body.
    let some ptr := (Forward.usesOf j).find? (fun a =>
      a.key == some k && a.kind == .abs64 && a.addend == 0) | return false
    return number b (Forward.directField j l ptr).file 8 == d.entry

def Matches (j : Job) (l : Layout) (m : Metadata) : Prop :=
  (layout j m = l ∧ Safe (fun _ => false) m.pieces) ∧ (m.pieces.map (fun p => p.base.id)).Nodup ∧
  m.pieces.Perm (j.parts.map (fun p => Piece.mk (atId l p.block.id) p.size)) ∧
  ∀ p ∈ j.parts, (atId l p.block.id).id = p.block.id ∧ atId l p.block.id ∈ l

instance (j : Job) (l : Layout) (m : Metadata) : Decidable (Matches j l m) := by
  unfold Matches
  infer_instance

def audit (v : Invocation) (j : Job) (l : Layout) (b cache side : ByteArray) : ResultOf Layout := do
  let m ← decode v b cache side
  if Matches j l m then
    if m.replaced.all (definitions b j l) then return layout j m
    else throw "stale replacement symbol"
  else throw "placement mismatch"

def Certified (v : Invocation) (j : Job) (l : Layout) (b cache side : ByteArray) : Prop :=
  ∃ m, decode v b cache side = .ok m ∧ Matches j l m ∧
    ∀ r ∈ m.replaced, definitions b j l r

theorem audit_sound {v j l b cache side proposal}
    (h : audit v j l b cache side = .ok proposal) :
    proposal = l ∧ Certified v j proposal b cache side := by
  unfold audit at h
  cases d : decode v b cache side with
  | error e => simp [d,Bind.bind,Except.bind] at h
  | ok m =>
    simp only [d,Bind.bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i ok
      split at h
      · rename_i defs
        injection h with e
        rw [← e,ok.1.1]
        exact ⟨rfl,m,d,ok,List.all_eq_true.mp defs⟩
      · contradiction
    · contradiction

/-- No two effective owners can cover the same file or virtual byte.
The result applies to the decoded records after replacement overrides. -/
theorem Certified.unique {v j l b cache side} (ok : Certified v j l b cache side)
    {m} (d : decode v b cache side = .ok m) (hx : x ∈ m.pieces) (hy : y ∈ m.pieces)
    {p : Nat} (hit : (x.contains p Base.file ∧ y.contains p Base.file) ∨
      (x.contains p Base.address ∧ y.contains p Base.address)) : x = y := by
  obtain ⟨m',e,h,_⟩ := ok
  rw [d] at e
  cases e
  simpa using h.1.2.overlap hx hy hit

/-- Every live part has its exact coordinates and size in the effective
records. Conversely every decoded nonempty copy or replacement contributes
a live part. The permutation in Matches preserves multiplicities. -/
theorem Certified.exact {v j l b cache side} (ok : Certified v j l b cache side) :
    ∃ m, decode v b cache side = .ok m ∧
      ∀ piece, piece ∈ m.pieces ↔ piece.base ∈ l ∧
        ∃ p ∈ j.parts, piece.base.id = p.block.id ∧ piece.size = p.size ∧
          piece.base = atId l p.block.id := by
  obtain ⟨m,d,h,_⟩ := ok
  refine ⟨m,d,fun piece => ?_⟩
  rw [h.2.2.1.mem_iff,List.mem_map]
  constructor
  · rintro ⟨p,mem,rfl⟩
    obtain ⟨id,placed⟩ := h.2.2.2 p mem
    exact ⟨placed,p,mem,id,rfl,rfl⟩
  · rintro ⟨_,p,mem,_,size,base⟩
    exact ⟨p,mem,by rw [← size,← base]⟩

/-- For any changed inputs, omissions and stale binding rows, using
the decoded cache placement gives the same proposal decision and
state as the independently recovered ELF placement. -/
theorem proposal_exact {v j l b cache side proposal}
    (h : audit v j l b cache side = .ok proposal)
    (st : State) (r : Revision) :
    step st {r with proposed := proposal} = step st {r with proposed := l} := by
  rw [(audit_sound h).1]

/-- A structurally recognizable side file outside the current generation
or output size has exactly the effect of an absent side file. None of
its counts, names or coordinates can influence the proposal. -/
theorem stale_ignored (v : Invocation) (j : Job) (l : Layout) (b cache side : ByteArray)
    (size : 32 ≤ side.size)
    (magic : (side.extract 0 8).data == "BALDERPS".toUTF8.data)
    (stale : current cache side = false) :
    audit v j l b cache side = audit v j l b cache ByteArray.empty := by
  have ignored : replacements cache side = replacements cache ByteArray.empty := by
    funext keys
    have nonempty : side.size ≠ 0 := by omega
    have empty : ByteArray.empty.size = 0 := rfl
    simp only [replacements, ite_eq_right nonempty, ite_eq_left empty, ite_eq_left (And.intro size magic), stale, Bool.false_eq_true, ite_false]
  unfold audit decode
  rw [ignored]

end LinkObjects.Placement
