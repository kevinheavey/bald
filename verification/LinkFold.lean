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

/-- The fold file belongs to the full link. The nonempty held intervals
must be exactly the shared storage inferred from that link. Zero length
markers do not describe any live contribution. -/
def held (cache side : ByteArray) : ResultOf (List (Nat × Nat)) := do
  let count := number side 24 8
  let names := 40 + count*16 + number side 32 8 * 4
  need (cache.size ≥ 248 && (cache.extract 0 8).data == "BALDHCF\x00".toUTF8.data &&
    (side.extract 0 8).data == "BALDFOLD".toUTF8.data &&
    (side.extract 8 24).data == (cache.extract 44 60).data &&
    names + 8 ≤ side.size && names + 8 + 48 * number side names 8 == side.size)
    "invalid fold record or generation"
  let ranges := (List.range count).map (fun i => (number side (40+16*i) 8, number side (48+16*i) 8))
  return ranges.filter fun r => r.2 != 0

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
