import DynParityProof
import DynWriter
import DynWireMir

/-! The production REL/RELA sink, with an independent reader at the point
where the portable loader obtains a physical request. -/
namespace Relr.Dynamic.Wire
open Store Abi Portable

theorem abi (a : Arch) (d : DynDir) :
    let l := layout a
    target l.machine l.t.width l.t.be l.flags = some l.t ∧
    Parity.codes ⟨l.machine,l.t,d⟩ = some l.codes ∧
    stride l.t = l.step := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

def Shape (t : Target) := t.width = 4 ∨ t.width = 8 ∧ t.rel = false

theorem shape (a : Arch) : Shape (layout a).t := by
  cases a <;> unfold Shape <;> decide

/-- Bounds enforced statically by the Rust fields. -/
def Typed (r : Record) :=
  r.site < 2^64 ∧ r.info < 2^64 ∧ -(2^63) ≤ r.addend ∧ r.addend < 2^63

/-- Additional dynamic narrowing conditions. REL stores the addend at
the target, accepting even values outside the RELA32 interval. -/
def Fits (t : Target) (r : Record) :=
  t.width = 4 → r.site < 2^32 ∧ r.info / 2^32 < 2^24 ∧ r.info % 2^32 < 2^8 ∧
    (t.rel = false → -(2^31) ≤ r.addend ∧ r.addend < 2^32)

theorem acceptance (t : Target) (r : Record) :
    Mir.issue t r = none ↔ Fits t r := by
  unfold Mir.issue Fits Mir.sym Mir.kind
  cases h : t.rel <;> simp <;>
    (repeat' first | split | simp_all | omega)

private theorem pack (s k n : Nat) (h : k < 2^n) :
    (s <<< n ||| k) = s * 2^n + k := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm s, ← Nat.two_pow_add_eq_or_of_lt h]

theorem jump (a : Arch) (p s : Nat) (x : Int) :
    let r := Mir.jumpSlot a p s x
    r.site = p ∧ r.addend = x ∧ r.info / 2^32 = s ∧ r.info % 2^32 = (layout a).t.jump := by
  have small : (layout a).t.jump < 2^32 := by cases a <;> decide
  simp only [Mir.jumpSlot,pack _ _ _ small]
  exact ⟨trivial,trivial,by omega,by omega⟩

def radix (t : Target) := if t.width == 4 then 256 else 2^32

def packed (t : Target) (r : Record) := r.info / 2^32 * radix t + r.info % 2^32

def bits (t : Target) (r : Record) := (r.addend % (256^t.width : Int)).toNat

def fields (t : Target) (r : Record) :=
  r.site :: packed t r :: (if t.rel then [] else [bits t r])

theorem encoding {t : Target} (ok : Shape t) (r : Record) (fit : Fits t r) :
    Mir.words t r = fields t r := by
  rcases ok with h|⟨h,b⟩
  · have k := (fit h).2.2.1
    unfold Mir.words fields packed radix bits Mir.sym Mir.kind
    rw [pack _ _ _ k]
    cases hr : t.rel <;> simp only [h] <;> rfl
  · have eq : r.info / 2^32 * 2^32 + r.info % 2^32 = r.info := by omega
    simp [Mir.words,fields,packed,radix,bits,h,b,eq]

theorem unpack {t : Target} {r : Record} (fit : Fits t r) :
    packed t r / radix t = r.info / 2^32 ∧ packed t r % radix t = r.info % 2^32 := by
  unfold packed radix
  split
  · rename_i small
    have := fit (eq_of_beq small)
    omega
  · omega

theorem bounded {t : Target} (ok : Shape t) {r : Record} (ty : Typed r) (fit : Fits t r) :
    ∀ v ∈ fields t r, v < limit t := by
  have hb : bits t r < limit t := by
    unfold bits limit
    have pos : (0:Int) < 256^t.width := by rcases ok with h|⟨h,_⟩ <;> rw [h] <;> decide
    have h := Int.emod_lt_of_pos r.addend pos
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.natCast_pow]
    exact h
  intro v hv
  unfold fields at hv
  rcases List.mem_cons.mp hv with e|rest
  · subst v
    rcases ok with h|⟨h,_⟩
    · rw [limit,h]; exact (fit h).1
    · rw [limit,h]; exact ty.1
  rcases List.mem_cons.mp rest with e|rest
  · subst v
    unfold packed radix limit
    rcases ok with h|⟨h,_⟩
    · have := fit h
      simp only [h,beq_self_eq_true,ite_true]
      omega
    · have := ty.2.1
      simp [h]
      omega
  split at rest
  · contradiction
  · exact List.mem_singleton.mp rest ▸ hb

def data (a : Arch) (rs : List Record) :=
  rs.flatMap fun r => serialize (layout a).t.width (layout a).t.be (fields (layout a).t r)

def stores (a : Arch) (p : Nat) : List Record → List Writer.Copy
  | [] => []
  | r::rs =>
    let l := layout a
    ⟨p,p+l.step,serialize l.t.width l.t.be (Mir.words l.t r)⟩ :: stores a (p+l.step) rs

private theorem length (a : Arch) (r : Record) :
    (serialize (layout a).t.width (layout a).t.be (fields (layout a).t r)).length =
      (layout a).step := by
  rw [byteSize]
  cases a <;> rfl

theorem exactStores (a : Arch) (p : Nat) (rs : List Record)
    (fit : ∀ r ∈ rs, Fits (layout a).t r) :
    Writer.Exact p (stores a p rs) (data a rs) (p + (layout a).step*rs.length) := by
  induction rs generalizing p with
  | nil => simp [stores,data]; exact .nil _
  | cons r rs ih =>
    rw [stores]
    rw [encoding (shape a) r (fit r (by simp)),List.length_cons,Nat.mul_succ,
      show p + ((layout a).step * rs.length + (layout a).step) =
        p+(layout a).step+(layout a).step*rs.length by omega]
    exact .step (by rw [length]) (ih _ (fun x hx => fit x (List.mem_cons_of_mem _ hx)))

/-- First fault for a valid input cursor. The source assumes a 64-bit
host. Slice and arithmetic assertions are separate from Elf32RangeError. -/
def fault (a : Arch) (p capacity : Nat) (r : Record) : Option Issue :=
  let l := layout a
  if p > capacity then some .capacity
  else match Mir.issue l.t r with
    | some e => some e
    | none =>
      if p+l.step ≥ 2^64 then some .cursor
      else if p+l.step > capacity then some .capacity
      else none

theorem writable (a : Arch) (p capacity : Nat) (r : Record) :
    fault a p capacity r = none ↔ Fits (layout a).t r ∧
      p+(layout a).step < 2^64 ∧ p+(layout a).step ≤ capacity := by
  rw [← acceptance]
  unfold fault
  dsimp only
  split
  · simp; omega
  split <;> simp_all <;> try omega
  split <;> simp_all <;> omega

structure Output where
  ops : List Writer.Copy
  next : Nat
  error : Option Issue

def run (a : Arch) (capacity p : Nat) : List Record → Output
  | [] => ⟨[],p,none⟩
  | r::rs =>
    match fault a p capacity r with
    | some err => ⟨[],p,some err⟩
    | none =>
      let l := layout a
      let next := run a capacity (p+l.step) rs
      ⟨⟨p,p+l.step,serialize l.t.width l.t.be (Mir.words l.t r)⟩ :: next.ops,next.next,next.error⟩

/-- Any first error leaves exactly the fully written prefix. The same
equation with an empty suffix proves the success case. -/
theorem stream (a : Arch) (capacity p : Nat) (xs ys : List Record)
    (fit : ∀ r ∈ xs, Fits (layout a).t r)
    (room : p+(layout a).step*xs.length ≤ capacity) (host : capacity < 2^64) :
    let next := run a capacity (p+(layout a).step*xs.length) ys
    run a capacity p (xs++ys) = ⟨stores a p xs ++ next.ops,next.next,next.error⟩ := by
  induction xs generalizing p with
  | nil => simp [stores]
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ] at room ⊢
    have pass := (writable a p capacity x).mpr ⟨fit x (by simp),by omega,by omega⟩
    have tail := ih (p+(layout a).step) (fun r hr => fit r (List.mem_cons_of_mem _ hr)) (by omega)
    rw [List.cons_append,run,pass,stores]
    simp only [tail,List.cons_append]
    rw [show p + ((layout a).step * xs.length + (layout a).step) =
        p+(layout a).step+(layout a).step*xs.length by omega]

theorem rejected (a : Arch) (capacity p : Nat) (xs ys : List Record) (r : Record) (e : Issue)
    (fit : ∀ r ∈ xs, Fits (layout a).t r)
    (room : p+(layout a).step*xs.length ≤ capacity) (host : capacity < 2^64)
    (bad : fault a (p+(layout a).step*xs.length) capacity r = some e) :
    run a capacity p (xs++r::ys) = ⟨stores a p xs,p+(layout a).step*xs.length,some e⟩ := by
  rw [stream a capacity p xs _ fit room host]
  simp [run,bad]

private theorem cut {f : File} {p : Nat} {xs ys : List Nat}
    (h : read f p (xs++ys).length = xs++ys) :
    read f p xs.length = xs ∧ read f (p+xs.length) ys.length = ys := by
  have split : read f p (xs.length+ys.length) =
      read f p xs.length ++ read f (p+xs.length) ys.length := by
    simp [Store.read,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
  rw [List.length_append,split] at h
  have left := congrArg (List.take xs.length) h
  have right := congrArg (List.drop xs.length) h
  rw [List.take_left' (read_length ..),List.take_left] at left
  rw [List.drop_left' (read_length ..),List.drop_left] at right
  exact ⟨left,right⟩

theorem ordinal {a : Arch} {p : Nat} {f : File} {rs : List Record}
    (h : read f p (data a rs).length = data a rs)
    {i : Nat} {r : Record} (hi : rs[i]? = some r) :
    let t := (layout a).t
    read f (p+i*(layout a).step) (layout a).step = serialize t.width t.be (fields t r) := by
  induction rs generalizing p i with
  | nil => simp at hi
  | cons x xs ih =>
    let t := (layout a).t
    let b := serialize t.width t.be (fields t x)
    obtain ⟨left,right⟩ := cut (xs := b) (ys := data a xs) h
    have len : b.length = (layout a).step := length a x
    rw [len] at left right
    cases i with
    | zero => simp only [List.getElem?_cons_zero] at hi; cases hi; simpa using left
    | succ i =>
      rw [Nat.succ_mul,show p + (i*(layout a).step + (layout a).step) =
        p+(layout a).step+i*(layout a).step by omega]
      exact ih right (by simpa using hi)

private theorem scalar {f : File} (t : Target) {p v : Nat}
    (eq : read f p t.width = order t.be (octets t.width v))
    (fit : v < limit t) : word t f p = v := by
  have h := Parity.decoded_word t v
  rw [Parity.encode,Nat.mod_eq_of_lt fit] at h
  rw [Abi.word,eq,h]

private theorem nth {t : Target} {f : File} {p i v : Nat} {xs : List Nat}
    (set : read f p (serialize t.width t.be xs).length = serialize t.width t.be xs)
    (fit : ∀ x ∈ xs, x < limit t) (atIndex : xs[i]? = some v) :
    word t f (p+i*t.width) = v := by
  induction xs generalizing i p with
  | nil => simp at atIndex
  | cons x xs ih =>
    rw [serialize] at set
    obtain ⟨left,right⟩ := cut set
    simp only [word_size] at left right
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at atIndex
      cases atIndex
      simpa using scalar t left (fit v (by simp))
    | succ i =>
      rw [Nat.succ_mul,show p+(i*t.width+t.width) = p+t.width+i*t.width by omega]
      exact ih right (fun _ h => fit _ (List.mem_cons_of_mem _ h)) (by simpa using atIndex)

def Decoded (t : Target) (r : Record) (d : Parity.Request) :=
  d.index = r.info / 2^32 ∧ d.row.raw = r.info % 2^32 ∧ d.row.site = r.site ∧
  d.row.explicitAddend = if t.rel then 0 else bits t r

/-- This uses Parity.decode and Portable.wire, including the ELF32
8-bit relocation type and the complete unsigned ELF64 addend pattern. -/
theorem publication (a : Arch) (o : Image) (tab : Span) (plt : Bool)
    (rs : List Record) (fit : ∀ r ∈ rs, Typed r ∧ Fits (layout a).t r)
    (arch : o.hdr.arch = (layout a).t)
    (file : read (Elf.bytes o.src.bytes) tab.base (data a rs).length = data a rs)
    (i : Nat) (r : Record) (hi : rs[i]? = some r) :
    Decoded (layout a).t r (Parity.decode o plt tab i) := by
  let t := (layout a).t
  let p := tab.base+i*(layout a).step
  obtain ⟨valid,small⟩ := fit r (List.mem_iff_getElem?.mpr ⟨i,hi⟩)
  have row : read (Elf.bytes o.src.bytes) p (serialize t.width t.be (fields t r)).length =
      serialize t.width t.be (fields t r) := by
    rw [length a r]
    exact ordinal file hi
  have get := @nth t (Elf.bytes o.src.bytes) p
  have head : uint o.src.bytes t.be p t.width = r.site := by
    have h := @get 0 r.site _ row (bounded (shape a) valid small) rfl
    simpa [Abi.word,uint] using h
  have info : uint o.src.bytes t.be (p+t.width) t.width = packed t r := by
    have h := @get 1 (packed t r) _ row (bounded (shape a) valid small) (by simp [fields])
    simpa [Abi.word,uint] using h
  have plus : t.rel = false →
      uint o.src.bytes t.be (p+2*t.width) t.width = bits t r := by
    intro no
    exact @get 2 (bits t r) _ row (bounded (shape a) valid small) (by simp [fields,no])
  have strideEq : stride (layout a).t = (layout a).step := (abi a o.hdr.dir).2.2
  simp only [Decoded,Parity.decode,Portable.wire,arch,strideEq]
  change uint o.src.bytes t.be (p+t.width) t.width / radix t = _ ∧
    uint o.src.bytes t.be (p+t.width) t.width % radix t = _ ∧
    uint o.src.bytes t.be p t.width = _ ∧
    (if t.rel then 0 else uint o.src.bytes t.be (p+2*t.width) t.width) =
      if t.rel then 0 else bits t r
  rw [info,head]
  refine ⟨(unpack small).1,(unpack small).2,rfl,?_⟩
  cases hr : t.rel
  · exact plus hr
  · rfl

theorem records (a : Arch) (o : Image) (tab : Span) (plt : Bool)
    (rs : List Record) (fit : ∀ r ∈ rs, Typed r ∧ Fits (layout a).t r)
    (arch : o.hdr.arch = (layout a).t)
    (initial : File) (later : List Write)
    (separate : ∀ w ∈ later, w.offset+w.bytes.length ≤ tab.base ∨
      tab.base+(data a rs).length ≤ w.offset)
    (same : read (Elf.bytes o.src.bytes) tab.base (data a rs).length =
      read (queue initial (Writer.stores (stores a tab.base rs) ++ later))
        tab.base (data a rs).length) :
    ∀ i r, rs[i]? = some r → Decoded (layout a).t r (Parity.decode o plt tab i) := by
  apply publication a o tab plt rs fit arch
  exact same.trans (Writer.reopen (exactStores a _ _ (fun r h => (fit r h).2))
    initial later separate)

theorem complete (a : Arch) (capacity p : Nat) (rs : List Record)
    (fit : ∀ r ∈ rs, Fits (layout a).t r)
    (room : p+(layout a).step*rs.length ≤ capacity) (host : capacity < 2^64) :
    run a capacity p rs = ⟨stores a p rs,p+(layout a).step*rs.length,none⟩ := by
  simpa [run] using stream a capacity p rs [] fit room host

/-- All physical records occur in order, without extra requests at the
end, when the ELF table size and mapped file range match publication. -/
theorem table (a : Arch) (o : Image) (tab : Span) (plt : Bool)
    (rs : List Record) (fit : ∀ r ∈ rs, Typed r ∧ Fits (layout a).t r)
    (arch : o.hdr.arch = (layout a).t)
    (file : read (Elf.bytes o.src.bytes) tab.base (data a rs).length = data a rs)
    (physical : span o.src o.hdr plt = .ok tab)
    (size : tab.size = rs.length * (layout a).step)
    (qs : List Parity.Request) (accept : Parity.requests o plt = .ok qs) :
    qs.length = rs.length ∧ ∀ i r, rs[i]? = some r →
      ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = plt ∧ Decoded (layout a).t r q := by
  unfold Parity.requests at accept
  obtain ⟨_,got,accept⟩ := Dir.bound accept
  cases Except.ok.inj (physical.symm.trans got)
  obtain ⟨_,_,accept⟩ := Dir.bound accept
  cases accept
  have pos : 0 < (layout a).step := by cases a <;> decide
  have count : tab.size / stride o.hdr.arch = rs.length := by
    rw [size,arch,(abi a o.hdr.dir).2.2,Nat.mul_div_cancel _ pos]
  simp only [count,List.length_map,List.length_range,true_and]
  intro i r hi
  have lt : i < rs.length := by
    by_cases h : i < rs.length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at hi; contradiction
  exact ⟨Parity.decode o plt tab i,by rw [List.getElem?_map,List.getElem?_range lt]; rfl,
    rfl,rfl,publication a o tab plt rs fit arch file i r hi⟩

/-- The second word is the i386 descriptor argument. A zero PC32
addend must still overwrite a statically applied displacement. -/
theorem delayed (a : Arch) (p : Nat) (r : Record) :
    Mir.delayed a r (some p) =
      if (layout a).t.rel && (r.addend != 0 || a == .X86 && r.info % 2^32 == 2) then
        some (if a == .X86 && r.info % 2^32 == 41 then p+4 else p,
          (r.addend % 2^32).toNat)
      else none := by
  unfold Mir.delayed Mir.kind
  split <;> simp
  split <;> simp

def patch (a : Arch) (capacity : Nat) (m : File) (atByte value : Nat) :=
  if atByte+4 ≤ capacity then applyWrite m ⟨atByte,order (layout a).t.be (octets 4 value)⟩
  else m

theorem implicit (a : Arch) (capacity : Nat) (m : File) (r : Record) (p q v : Nat)
    (emitted : Mir.delayed a r (some p) = some (q,v)) :
    (q+4 ≤ capacity →
      value (order (layout a).t.be (read (patch a capacity m q v) q 4)) =
        (r.addend % 2^32).toNat) ∧
    (capacity < q+4 → patch a capacity m q v = m) := by
  rw [delayed] at emitted
  split at emitted <;> try contradiction
  cases emitted
  constructor
  · intro room
    rw [patch,ite_eq_left room]
    apply read_word
    have pos : (0:Int) < 2^32 := by decide
    have small := Int.emod_lt_of_pos r.addend pos
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact small
  · intro short
    exact ite_eq_right (by omega)

end Relr.Dynamic.Wire
