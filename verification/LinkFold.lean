import LinkPlacement

/-! Identical code folding. Keep every logical site in the observation list.
Coalesce physical writes only on exact agreement of the entire relocated field.
A shared executable range must have identical boundaries in both coordinates. -/
namespace LinkObjects.Fold
open LinkPlan LinkResolve LinkLayout Placement Relr.Elf Relr.Elf.Objects Relr.Mapping

def pieces (j : Job) (l : Layout) : List Piece :=
  j.parts.map fun p => ⟨atId l p.block.id, p.size⟩

def eligible (j : Job) (x : Piece) : Bool :=
  j.parts.any fun p => p.block.id == x.base.id && p.flags == 6

def canonical : List Field → List Field
  | [] => []
  | f :: fs =>
    let rest := canonical fs
    if f ∈ rest then rest else f :: rest

@[simp] theorem mem_canonical {f : Field} {fs : List Field} :
    f ∈ canonical fs ↔ f ∈ fs := by
  induction fs with
  | nil => simp [canonical]
  | cons a as ih =>
    simp only [canonical, List.mem_cons]
    split
    · rename_i h
      exact ⟨fun m => .inr (ih.mp m), fun m => m.elim (fun e => e.symm ▸ h) ih.mpr⟩
    · simp [ih]

/-- If a function label is absent, locate it through a zero-addend ABS64
reference in a separately labelled table. Require the function to be a
whole section. All references including the table and calls are audited. -/
private def locate (b : ByteArray) (j : Job) (p : Part) (f : FileInfo) : ResultOf Nat := do
  let [sym] := p.labels | return ← baseOf j p f
  if f.symbols.any (fun s => s.name == sym.name) then return ← baseOf j p f
  need (sym.binding == 1 && sym.value == 0 && sym.size == p.size && p.flags == 6 &&
    labelMatches j p sym) "missing non-function placement"
  let [table] := j.parts.filter (fun t => t.labels.any fun s =>
    s.name == "addresses".toList.map Char.toNat) | throw "missing address table"
  let addr ← baseOf j table f
  let ps := (List.range (number b 56 2)).map (fun i => header b 8 (number b 32 8 + i*56))
  let some off := mapRange ps b.size addr table.size | throw "unmapped pointer table"
  let some a := table.block.sites.find? (fun a =>
    a.key == some (key sym.name) && a.kind == .abs64 && a.addend == 0)
    | throw "missing external address witness"
  let targetAddress := number b (off+a.offset) 8
  need (j.parts.any fun q =>
    q.block.id != p.block.id && q.flags == 6 && q.size == p.size &&
      (baseOf j q f).toOption == some targetAddress) "absent name lacks a named representative"
  return targetAddress

def claims (j : Job) (l : Layout) := plan j.source l (oracle j.source.input)

def Accepted (j : Job) (o : Output) :=
  covered j.source o.layout = true ∧ Safe (eligible j) (pieces j o.layout) ∧
    Valid o.image ∧ o.image.fields = canonical (claims j o.layout)

def audit (j : Job) (b : ByteArray) : ResultOf Output := do
  let l ← placementsWith (locate b) j b
  let img : Image := ⟨b.size, canonical (claims j l), bytes b⟩
  if covered j.source l = true ∧ Safe (eligible j) (pieces j l) ∧ Valid img then
    return ⟨l,img⟩
  else throw "invalid folded geometry or bytes"

variable {j : Job} {b : ByteArray} {o : Output}

theorem audited (ok : audit j b = .ok o) :
    o.image.bytes = bytes b ∧ o.image.size = b.size ∧ Accepted j o := by
  unfold audit at ok
  cases pl : placementsWith (locate b) j b with
  | error e => simp [pl, Except.bind, Bind.bind] at ok
  | ok l =>
    simp only [pl, Bind.bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · rename_i h
      injection ok with e
      subst o
      exact ⟨rfl,rfl,h.1,h.2.1,h.2.2,rfl⟩
    · contradiction

theorem Accepted.field (h : Accepted j o) {a : Site}
    (m : a ∈ sites j.source (oracle j.source.input)) :
    place o.layout (oracle j.source.input) a ∈ o.image.fields := by
  rw [h.2.2.2,mem_canonical]
  exact List.mem_map_of_mem m

def logical (j : Job) (o : Output) := (claims j o.layout).map (observe o.image)

theorem Accepted.current (h : Accepted j o) : logical j o = expected j.source := by
  unfold logical claims LinkPlan.plan expected
  rw [List.map_map]
  exact List.map_congr_left fun _ m => observe_ok h.2.2.1 (h.field m)

theorem equivalent {fresh : ByteArray} {ref : Output}
    (warm : audit j b = .ok o) (cold : audit j fresh = .ok ref) :
    logical j o = logical j ref :=
  (audited warm).2.2.current.trans (audited cold).2.2.current.symm

/-- The machine call and an absolute pointer agree on the current winner,
including when only the pointer supplies its address. -/
theorem Accepted.references (h : Accepted j o) {a p : Site} {d : Defn}
    (ma : a ∈ sites j.source (oracle j.source.input))
    (mp : p ∈ sites j.source (oracle j.source.input))
    (ka : a.kind = .pc32 ∨ a.kind = .plt32) (aa : a.addend = -4)
    (kp : p.kind = .abs64) (ap : p.addend = 0)
    (wa : a.key.bind (oracle j.source.input) = some d)
    (wp : p.key.bind (oracle j.source.input) = some d) :
    destination o.image (place o.layout (oracle j.source.input) a) = target o.layout d ∧
    Relr.value (Relr.Store.read o.image.bytes
      (place o.layout (oracle j.source.input) p).file 8) = target o.layout d := by
  rw [call_ok h.2.2.1 (h.field ma) ka aa, pointer_ok h.2.2.1 (h.field mp) kp ap]
  rcases ka with pc | pc <;> simp [place, wa, wp, targetFor, Kind.isSize, pc, kp]

def aliases (ps : List Piece) (x : Piece) : Bool :=
  ps.any fun y => y.base.id != x.base.id && decide (y.base.address = x.base.address)

def shared (j : Job) (o : Output) :=
  let ps := pieces j o.layout
  ps.filter (aliases ps)

/- The shortest possible payload has 40 header bytes and an eight-byte
name count. Only the medium and long paths of unseeded XXH3-128 can
occur. Constants and stripe offsets follow twox-hash 2.1.4. -/
namespace Blob

private def secret : ByteArray := ⟨#[
    0xb8, 0xfe, 0x6c, 0x39, 0x23, 0xa4, 0x4b, 0xbe, 0x7c, 0x01, 0x81, 0x2c, 0xf7, 0x21, 0xad, 0x1c,
    0xde, 0xd4, 0x6d, 0xe9, 0x83, 0x90, 0x97, 0xdb, 0x72, 0x40, 0xa4, 0xa4, 0xb7, 0xb3, 0x67, 0x1f,
    0xcb, 0x79, 0xe6, 0x4e, 0xcc, 0xc0, 0xe5, 0x78, 0x82, 0x5a, 0xd0, 0x7d, 0xcc, 0xff, 0x72, 0x21,
    0xb8, 0x08, 0x46, 0x74, 0xf7, 0x43, 0x24, 0x8e, 0xe0, 0x35, 0x90, 0xe6, 0x81, 0x3a, 0x26, 0x4c,
    0x3c, 0x28, 0x52, 0xbb, 0x91, 0xc3, 0x00, 0xcb, 0x88, 0xd0, 0x65, 0x8b, 0x1b, 0x53, 0x2e, 0xa3,
    0x71, 0x64, 0x48, 0x97, 0xa2, 0x0d, 0xf9, 0x4e, 0x38, 0x19, 0xef, 0x46, 0xa9, 0xde, 0xac, 0xd8,
    0xa8, 0xfa, 0x76, 0x3f, 0xe3, 0x9c, 0x34, 0x3f, 0xf9, 0xdc, 0xbb, 0xc7, 0xc7, 0x0b, 0x4f, 0x1d,
    0x8a, 0x51, 0xe0, 0x4b, 0xcd, 0xb4, 0x59, 0x31, 0xc8, 0x9f, 0x7e, 0xc9, 0xd9, 0x78, 0x73, 0x64,
    0xea, 0xc5, 0xac, 0x83, 0x34, 0xd3, 0xeb, 0xc3, 0xc5, 0x81, 0xa0, 0xff, 0xfa, 0x13, 0x63, 0xeb,
    0x17, 0x0d, 0xdd, 0x51, 0xb7, 0xf0, 0xda, 0x49, 0xd3, 0x16, 0x55, 0x26, 0x29, 0xd4, 0x68, 0x9e,
    0x2b, 0x16, 0xbe, 0x58, 0x7d, 0x47, 0xa1, 0xfc, 0x8f, 0xf8, 0xb8, 0xd1, 0x7a, 0xd0, 0x31, 0xce,
    0x45, 0xcb, 0x3a, 0x8f, 0x95, 0x16, 0x04, 0x28, 0xaf, 0xd7, 0xfb, 0xca, 0xbb, 0x4b, 0x40, 0x7e
  ]⟩

private def p1 : UInt64 := 0x9e3779b185ebca87
private def p2 : UInt64 := 0xc2b2ae3d27d4eb4f
private def p4 : UInt64 := 0x85ebca77c2b2ae63

private def word (b : ByteArray) (i : Nat) := (number b i 8).toUInt64

private def avalanche (x : UInt64) :=
  let y := (x ^^^ (x >>> 37)) * 0x165667919e3779f9
  y ^^^ (y >>> 32)

-- Multiply before narrowing, then XOR the two halves.
private def mix (a b : UInt64) (k : Nat) :=
  let product := (a ^^^ word secret k).toNat * (b ^^^ word secret (k+8)).toNat
  product.toUInt64 ^^^ (product >>> 64).toUInt64

private abbrev Pair := UInt64 × UInt64

private def roundPair (b : ByteArray) (v : Pair) (i j k : Nat) : Pair :=
  let a := word b i
  let c := word b (i+8)
  let d := word b j
  let e := word b (j+8)
  ((v.1 + mix a c k) ^^^ (d + e), (v.2 + mix d e (k+16)) ^^^ (a + c))

private def medium (b : ByteArray) : Pair := Id.run do
  let n := b.size
  let mut v : Pair := (n.toUInt64 * p1, 0)
  if n ≤ 128 then
    for i in (List.range ((n+31)/32)).reverse do
      v := roundPair b v (16*i) (n-16*(i+1)) (32*i)
  else
    for i in [:4] do
      v := roundPair b v (32*i) (32*i+16) (32*i)
    v := (avalanche v.1, avalanche v.2)
    for i in [4:n/32] do
      v := roundPair b v (32*i) (32*i+16) (3+32*(i-4))
    v := roundPair b v (n-16) (n-32) 103
  return (avalanche (v.1 + v.2), 0 - avalanche (v.1*p1 + v.2*p4 + n.toUInt64*p2))

private def stripe (b : ByteArray) (v : Array UInt64) (pos k : Nat) :=
  v.mapIdx fun i a =>
    let x := word b (pos+8*i) ^^^ word secret (k+8*i)
    a + word b (pos+8*(i ^^^ 1)) + (x &&& (0xffffffff : UInt64)) * (x >>> 32)

private def mergeLanes (v : Array UInt64) (k : Nat) (start : UInt64) :=
  avalanche ((List.range 4).foldl (fun a i =>
    a + mix v[2*i]! v[2*i+1]! (k+16*i)) start)

private def long (b : ByteArray) : Pair := Id.run do
  let mut v : Array UInt64 := #[0xc2b2ae3d, p1, p2, 0x165667b19e3779f9,
    p4, 0x85ebca77, 0x27d4eb2f165667c5, 0x9e3779b1]
  -- Reserve the final stripe even on exact block boundaries.
  for i in [:(b.size-1)/64] do
    v := stripe b v (64*i) (8*(i%16))
    if i%16 == 15 then
      v := v.mapIdx fun j (a : UInt64) => (a ^^^ (a >>> 47) ^^^ word secret (128+8*j)) * (0x9e3779b1 : UInt64)
  v := stripe b v (b.size-64) 121
  return (mergeLanes v 11 (b.size.toUInt64*p1), mergeLanes v 117 (~~~(b.size.toUInt64*p2)))

/-- bald_input_cache_check::blob_check on a structurally sized fold payload. -/
def check (payload : ByteArray) : UInt32 :=
  let (lo,hi) := if payload.size ≤ 240 then medium payload else long payload
  (lo ^^^ (lo >>> 32) ^^^ hi ^^^ (hi >>> 32)).toUInt32

end Blob

def payload (side : ByteArray) := side.extract 0 (side.size-4)

def checkedTrailer (side : ByteArray) : Prop :=
  52 ≤ side.size ∧ number side (side.size-4) 4 = (Blob.check (payload side)).toNat

instance (side : ByteArray) : Decidable (checkedTrailer side) := by
  unfold checkedTrailer
  infer_instance

def shape (cache body : ByteArray) : Bool :=
  let names := 40 + number body 24 8 * 16 + number body 32 8 * 4
  cache.size ≥ 248 && (cache.extract 0 8).data == "BALDHCG\x00".toUTF8.data &&
    (body.extract 0 8).data == "BALDFOLD".toUTF8.data &&
    (body.extract 8 24).data == (cache.extract 44 60).data &&
    names + 8 ≤ body.size && names + 8 + 48 * number body names 8 == body.size

def extents (body : ByteArray) :=
  (List.range (number body 24 8)).map fun i =>
    (number body (40+16*i) 8, number body (48+16*i) 8)

/-- The fold file belongs to the full link. The nonempty held intervals
must be exactly the shared storage inferred from that link. Zero length
markers do not describe any live contribution. -/
def held (cache side : ByteArray) : ResultOf (List (Nat × Nat)) :=
  if checkedTrailer side ∧ shape cache (payload side) then
    .ok ((extents (payload side)).filter fun r => r.2 != 0)
  else .error "invalid fold record, checksum or generation"

/-- Both replay paths consume the very same checked payload, including
the zero-length markers in the index but excluding them from inventory. -/
theorem held_iff {cache side ranges} :
    held cache side = .ok ranges ↔
      checkedTrailer side ∧ shape cache (payload side) = true ∧
      (extents (payload side)).filter (fun r => r.2 != 0) = ranges := by
  unfold held
  split
  · rename_i ok
    simp [ok.1, ok.2]
  · rename_i bad
    simp [← and_assoc, bad]

def Inventory (initial : Job) (first : Output) (ranges : List (Nat × Nat)) :=
  ranges.Nodup ∧ ∀ r, r ∈ ranges ↔ ∃ x ∈ shared initial first, r = (x.base.file,x.size)

def inventory (initial : Job) (first : Output) (ranges : List (Nat × Nat)) :=
  let expected := (shared initial first).map (fun x => (x.base.file,x.size))
  decide (ranges.Nodup ∧ (∀ r ∈ ranges, r ∈ expected) ∧ (∀ r ∈ expected, r ∈ ranges))

theorem inventory_exact {initial first ranges} (h : inventory initial first ranges) :
    Inventory initial first ranges := by
  have ok := of_decide_eq_true h
  refine ⟨ok.1,fun r => ⟨fun m => ?_,fun m => ?_⟩⟩
  · obtain ⟨x,hx,e⟩ := List.mem_map.mp (ok.2.1 r m)
    exact ⟨x,hx,e.symm⟩
  · obtain ⟨x,hx,rfl⟩ := m
    exact ok.2.2 _ (List.mem_map_of_mem hx)

/-- A representative can lose an alias on a later link. Its extent must
still have a live executable owner and its original contents. -/
def Retained (initial : Job) (first : Output) (now : Job) (out : Output) :=
  ∀ x ∈ shared initial first,
    (∃ y ∈ pieces now out.layout, eligible now y = true ∧ x.same y) ∧
    Relr.Store.read out.image.bytes x.base.file x.size =
      Relr.Store.read first.image.bytes x.base.file x.size

instance (initial first now out) : Decidable (Retained initial first now out) := by
  unfold Retained Piece.same
  infer_instance

/-- Any current owner either occupies the full protected extent or stays
clear of both projections. In particular, changing even one byte requires
leaving the entire extent, including the file projection. -/
theorem retained_or_disjoint {initial first ranges} (inv : Inventory initial first ranges)
    (ret : Retained initial first j o) (ok : Accepted j o)
    {r} (mem : r ∈ ranges) {z} (hz : z ∈ pieces j o.layout) :
    ∃ x ∈ shared initial first, r = (x.base.file,x.size) ∧
      (x.apart z ∨ (x.same z ∧ eligible j z ∧
        Relr.Store.read o.image.bytes z.base.file z.size =
          Relr.Store.read first.image.bytes r.1 r.2)) := by
  obtain ⟨x,hx,rfl⟩ := (inv.2 r).mp mem
  obtain ⟨⟨y,hy,ey,same⟩,eq⟩ := ret x hx
  refine ⟨x,hx,rfl,?_⟩
  have move : x.apart z ↔ y.apart z := by
    unfold Piece.apart
    rw [same.1,same.2.1,same.2.2]
  have agree : x.same z → eligible j z → Relr.Store.read o.image.bytes z.base.file z.size =
      Relr.Store.read first.image.bytes x.base.file x.size := by
    intro s _
    rw [← s.2.1,← s.2.2,eq]
  rcases (ok.2.1 y hy).2.2 z hz with rfl | sep | alias
  · exact .inr ⟨same,ey,agree same ey⟩
  · exact .inl (move.mpr sep)
  · have s : x.same z := ⟨same.1.trans alias.2.2.1, same.2.1.trans alias.2.2.2.1,
      same.2.2.trans alias.2.2.2.2⟩
    exact .inr ⟨s,alias.2.1,agree s alias.2.1⟩

end LinkObjects.Fold
