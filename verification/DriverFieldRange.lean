import DriverSignedDispImage
import DriverPatchRead

/-! A single ordinary R_X86_64_PC32 in the reference image and its replay
in the LinkRoutes store model. No assertion about Rust execution. -/
namespace LinkReference.Equivalence.DriverFieldRange
open SystemLink CoreLink.Patch DriverSignedDisp DriverPatchRead LinkRoutes

structure Site where
  src : Nat
  fileBase : Nat
  dst : Nat
  sym : Nat

def Site.place (s : Site) (r : Reloc) := s.src + r.offset
def Site.pos (s : Site) (r : Reloc) := s.fileBase + r.offset
def Site.target (s : Site) := s.dst + s.sym
def Site.delta (s : Site) (r : Reloc) : Int :=
  (s.target : Int) + r.addend - s.place r

/-- An interval on the input addend, before machine reduction. -/
def Site.Fits (s : Site) (r : Reloc) : Prop :=
  let gap := (s.place r : Int) - s.target
  gap - 2147483648 ≤ r.addend ∧ r.addend ≤ gap + 2147483647

/-- For the usual -4 addend only two unsigned comparisons are needed.
The backward limit includes the extra unit of negative reach. -/
theorem distances (s : Site) {r : Reloc} (rip : r.addend = -4) :
    s.Fits r ↔ s.src + r.offset + 4 ≤ s.dst + s.sym + 2147483648 ∧
      s.dst + s.sym ≤ s.src + r.offset + 4 + 2147483647 := by
  unfold Site.Fits Site.place Site.target
  rw [rip]
  omega

theorem range (s : Site) (r : Reloc) :
    s.Fits r ↔ -2^31 ≤ s.delta r ∧ s.delta r < 2^31 := by
  unfold Site.Fits Site.delta
  omega

/-- Input and placement facts only. Row membership is separate so that
the same placement can also be tested with a changed RELA addend. -/
structure Direct (x : Image) (i : Nat) (r : Reloc) (s : Site) : Prop where
  arch : x.machine = .x86
  kind : r.code = 2
  ordinary : r.base = none
  direct : x.resolverAt[key x i r]? = none
  fixed : x.plan.dynamic (key x i r) = false
  binding : ∃ file sec, x.plan.place (key x i r) = .inside file sec s.sym ∧
    x.layout.located[(file,sec)]? = some s.dst
  source : x.layout.atoms[i]? = some s.src
  offset : x.layout.offsets[i]? = some s.fileBase
  room : r.offset + 4 ≤ x.plan.atoms[i]!.data.size
  address : s.target < 2^64

variable {x : Image} {i : Nat} {r : Reloc} {s : Site}

theorem coordinates (h : Direct x i r s) :
    let f := x.fieldOf i r pc
    x.machine.rule r.code = some f.rule ∧ f.addr = s.place r ∧
    x.layout.offsets[f.atom]! + f.reloc.offset = s.pos r ∧
    x.symbol (key x i r) = s.target ∧ f.value = reduce .signed (s.delta r) 8 := by
  obtain ⟨file,sec,bound,located⟩ := h.binding
  have symbol : x.symbol (key x i r) = s.target := by
    unfold Image.symbol
    rw [h.direct]
    simp only [h.fixed,Bool.not_false,ite_true,Image.defined,bound,located,Option.getD_some,h.arch]
    exact Nat.mod_eq_of_lt h.address
  have base : x.layout.atoms[i]! = s.src := by simp [getElem!_def,h.source]
  have off : x.layout.offsets[i]! = s.fileBase := by simp [getElem!_def,h.offset]
  have val := value i h.arch h.ordinary
  rw [symbol,base] at val
  exact ⟨by rw [h.arch,h.kind]; exact lookup,congrArg (· + r.offset) base,
    congrArg (· + r.offset) off,symbol,val⟩

/-- Exact even for very large addends. A passing check on a wrapped value
alone cannot certify that the mathematical displacement was preserved. -/
theorem lossless (h : Direct x i r s) :
    let f := x.fieldOf i r pc
    s.Fits r ↔ f.value = s.delta r ∧ f.rule.holds f.value = true := by
  have val := (coordinates h).2.2.2.2
  change s.Fits r ↔ _ ∧ pc.holds _ = true
  rw [range,val]
  constructor
  · intro fits
    obtain ⟨eq,ok,_⟩ := encode fits ByteArray.empty 0
    exact ⟨eq,ok⟩
  · rintro ⟨eq,ok⟩
    rw [eq] at ok
    change (decide (-(4294967296 : Int) ≤ 2*(s.delta r+0) ∧
      2*(s.delta r+0) < 4294967296) && s.delta r % 1 == 0) = true at ok
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
    omega

/-- Within signed 64-bit reach a failed criterion rejects the field. -/
theorem guard (h : Direct x i r s) (wide : -2^63 ≤ s.delta r ∧ s.delta r < 2^63) :
    pc.holds (x.fieldOf i r pc).value = true ↔ s.Fits r := by
  rw [(coordinates h).2.2.2.2,(checked wide).2,range]

/-- The put in Image.body and the byte-store replay agree on the entire
buffer. Read the signed field at its file offset and use its virtual P
to recover S, allowing arbitrary old bytes and unrelated later stores. -/
theorem writeback (h : Direct x i r s) (fit : s.Fits r) (b : ByteArray)
    (full : s.fileBase + x.plan.atoms[i]!.data.size ≤ b.size) :
    let f := x.fieldOf i r pc
    let p := x.layout.offsets[f.atom]! + f.reloc.offset
    let bytes := payload x.machine f.rule b p f.value
    let after := write b (DriverWriters.emit p bytes.data.toList)
    f.value = s.delta r ∧ f.rule.holds f.value = true ∧
    put b p bytes = .ok after ∧
    after.extract p (p+4) = Machine.x86.store 4 (word 4 (s.delta r)) ∧
    ∀ later : Stores, (∀ w ∈ later, w.1 < p ∨ p+4 ≤ w.1) →
      let d := signed (write after later) p
      d = s.delta r ∧ (f.addr : Int) + d - r.addend = s.target := by
  obtain ⟨_,addr,pos,_,_⟩ := coordinates h
  obtain ⟨val,ok⟩ := (lossless h).mp fit
  intro f p bytes after
  have room : p+4 ≤ b.size := by
    change x.layout.offsets[f.atom]! + f.reloc.offset + 4 ≤ _
    rw [pos]
    unfold Site.pos
    have := h.room
    omega
  have same : bytes = DriverCopyGaps.payload b p (s.delta r) := by
    unfold bytes
    rw [h.arch,val]
    rfl
  have len : bytes.size = 4 := by rw [same,DriverCopyGaps.width]
  have putOk : put b p bytes = .ok (bytes.copySlice 0 b p bytes.size) :=
    ite_eq_left (by rw [len]; exact room)
  have done : put b p bytes = .ok after := by
    unfold after
    rw [DriverWriters.put putOk]
    exact putOk
  have read := (put_exact done).2.2.1
  rw [len,same] at read
  refine ⟨val,ok,done,read.trans (congrArg (Machine.x86.store 4)
    (insert b p (s.delta r))),?_⟩
  intro later away d
  have decoded := publish b p (s.delta r) later room ((range s r).mp fit) away
  rw [← same,write_append] at decoded
  have eq : d = s.delta r := decoded
  refine ⟨eq,?_⟩
  rw [eq,addr]
  unfold Site.delta
  omega

def replay (x : Image) (i : Nat) (r : Reloc) (b : ByteArray) : ByteArray :=
  let f := x.fieldOf i r pc
  let p := x.layout.offsets[f.atom]! + f.reloc.offset
  write b (DriverWriters.emit p (payload x.machine f.rule b p f.value).data.toList)

theorem replay_read (h : Direct x i r s) (fit : s.Fits r) (b : ByteArray)
    (full : s.fileBase + x.plan.atoms[i]!.data.size ≤ b.size) :
    let out := replay x i r b
    out.extract (s.pos r) (s.pos r + 4) = Machine.x86.store 4 (word 4 (s.delta r)) ∧
    signed out (s.pos r) = s.delta r := by
  obtain ⟨_,_,_,bytes,read⟩ := writeback h fit b full
  intro out
  rw [← (coordinates h).2.2.1]
  exact ⟨bytes,(read [] (by simp)).1⟩

/-- Necessity holds for *any* candidate output, even if the 64-bit
reduction could alias an invalid displacement to a passing one. -/
theorem necessary (s : Site) (r : Reloc) (out : ByteArray)
    (correct : (s.place r : Int) + signed out (s.pos r) - r.addend = s.target) :
    s.Fits r := by
  have bounds : -2^31 ≤ signed out (s.pos r) ∧ signed out (s.pos r) < 2^31 := by
    unfold signed signExtend
    omega
  rw [range]
  unfold Site.delta
  omega

/-- For RIP-relative -4, the input/layout test is equivalent to reaching
the selected definition from the end of the field on replay. -/
theorem effective (h : Direct x i r s) (rip : r.addend = -4) (b : ByteArray)
    (full : s.fileBase + x.plan.atoms[i]!.data.size ≤ b.size) :
    s.Fits r ↔ (s.place r : Int) + 4 + signed (replay x i r b) (s.pos r) = s.target := by
  constructor
  · intro fit
    rw [(replay_read h fit b full).2,Site.delta,rip]
    omega
  · intro eq
    apply necessary s r (replay x i r b)
    rw [rip]
    omega

#print axioms necessary
#print axioms effective
#print axioms distances
#print axioms lossless
#print axioms guard
#print axioms writeback
end LinkReference.Equivalence.DriverFieldRange
