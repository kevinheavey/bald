import DriverFieldRange

/-! Reach in a final reference layout. The write is the reference field
operation replayed in the LinkRoutes store model, without a Rust claim. -/
namespace LinkReference.Equivalence.DriverPlacedReach
open SystemLink CoreLink.Patch DriverSignedDisp DriverPatchRead DriverFieldRange

/-- Both atom indices refer to live plan entries. The definition must be
inside its section (one-past symbols need a different upper bound).
The whole caller is file backed. The provider may include zero fill. -/
structure Placed (x : Image) (i j : Nat) (r : Reloc) (s : Site)
    (src dst : Segment) : Prop extends Direct x i r s where
  rip : r.addend = -4
  caller : i < x.plan.atoms.size
  provider : j < x.plan.atoms.size
  live : r ∈ x.plan.atoms[i]!.data.relocs
  selected : x.plan.place (key x i r) =
    .inside x.plan.atoms[j]!.file x.plan.atoms[j]!.data.index s.sym
  destination : x.layout.atoms[j]? = some s.dst
  inside : s.sym < x.plan.atoms[j]!.data.size
  sourceLoad : src ∈ x.layout.segments ∧ src.kind = 1
  targetLoad : dst ∈ x.layout.segments ∧ dst.kind = 1
  mapped : src.addr ≤ s.src ∧
    s.src + x.plan.atoms[i]!.data.size ≤ src.addr + src.filesz ∧ src.filesz ≤ src.memsz
  translation : s.fileBase + src.addr = src.offset + s.src
  contained : dst.addr ≤ s.dst ∧ s.dst + x.plan.atoms[j]!.data.size ≤ dst.addr + dst.memsz

variable {x : Image} {i j : Nat} {r : Reloc} {s : Site} {a b : Segment}

/-- No adjacency requirement. Charge all intervening LOADs and holes.
Reserve the caller's prefix through the instruction end. Even the last
byte of the later LOAD then fits the positive signed limit. -/
theorem Placed.forward (h : Placed x i j r s a b)
    (order : a.addr + a.memsz ≤ b.addr)
    (span : b.addr + b.memsz ≤ a.addr + 2^31 + r.offset + 4) : s.Fits r := by
  rw [distances s h.rip]
  have := h.mapped
  have := h.contained
  have := h.inside
  have := h.room
  omega

/-- In reverse the end of the field can coincide with the upper
boundary. Credit unused bytes at the end of the caller and the
definition's section-relative offset. -/
theorem Placed.backward (h : Placed x i j r s b a)
    (order : a.addr + a.memsz ≤ b.addr)
    (span : b.addr + b.memsz ≤ a.addr + 2^31 + s.sym +
      (x.plan.atoms[i]!.data.size - (r.offset + 4))) : s.Fits r := by
  rw [distances s h.rip]
  have := h.mapped
  have := h.contained
  have := h.inside
  have := h.room
  omega

/-- A fixed budget works under re-placement, including changes to
either atom, either segment and the intervening padding. -/
theorem Placed.budget (h : Placed x i j r s a b) {code gap data : Nat}
    (order : a.addr + a.memsz ≤ b.addr)
    (left : a.memsz ≤ code) (padding : b.addr ≤ a.addr + a.memsz + gap)
    (right : b.memsz ≤ data) (small : code + gap + data ≤ 2^31 + r.offset + 4) :
    s.Fits r :=
  h.forward order (by omega)

/-- A second placement may consume any of the spare capacity, even
moving the field earlier. No stability of file offsets is needed. -/
theorem growth (h : Placed x i j r s a b) {extra : Nat}
    (order : a.addr + a.memsz ≤ b.addr)
    (reserve : b.addr + b.memsz + extra ≤ a.addr + 2^31 + r.offset + 4)
    {y : Image} {k l : Nat} {t : Site} {q : Reloc} {c d : Segment}
    (next : Placed y k l q t c d) (ordered : c.addr + c.memsz ≤ d.addr)
    (increase : d.addr + d.memsz - c.addr + r.offset ≤
      b.addr + b.memsz - a.addr + extra + q.offset) :
    s.Fits r ∧ t.Fits q :=
  ⟨h.forward order (by omega),next.forward ordered (by omega)⟩

/-- A buffer covering the source LOAD suffices. Compare the actual
field coordinates with the bytes, and recover the selected symbol. -/
def Written (x : Image) (i : Nat) (r : Reloc) (s : Site) (buf : ByteArray) : Prop :=
  let f := x.fieldOf i r pc
  let p := x.layout.offsets[f.atom]! + f.reloc.offset
  let out := replay x i r buf
  f.addr = s.place r ∧ p = s.pos r ∧ f.value = s.delta r ∧
  f.rule.holds f.value = true ∧
  put buf p (payload x.machine f.rule buf p f.value) = .ok out ∧
  out.extract p (p+4) = Machine.x86.store 4 (word 4 (s.delta r)) ∧
  signed out p = s.delta r ∧ (f.addr : Int) + 4 + signed out p = x.symbol (key x i r)

theorem Placed.write (h : Placed x i j r s a b) (fit : s.Fits r)
    (buf : ByteArray) (full : a.offset + a.filesz ≤ buf.size) :
    Written x i r s buf := by
  have room : s.fileBase + x.plan.atoms[i]!.data.size ≤ buf.size := by
    have := h.mapped
    have := h.translation
    omega
  obtain ⟨_,addr,pos,symbol,_⟩ := coordinates h.toDirect
  obtain ⟨val,ok,done,bytes,read⟩ := writeback h.toDirect fit buf room
  obtain ⟨decoded,_⟩ := read [] (by simp)
  refine ⟨addr,pos,val,ok,done,bytes,decoded,?_⟩
  rw [symbol,addr,pos]
  exact (effective h.toDirect h.rip buf room).mp fit

#print axioms Placed.forward
#print axioms Placed.backward
#print axioms Placed.budget
#print axioms growth
#print axioms Placed.write
end LinkReference.Equivalence.DriverPlacedReach
