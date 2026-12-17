import RelrResidual
import RelrMapped
import RelrSections
import RelrIdentity

/-! Reopen both tables after each whole-table replacement. Look up the
current RELA span in the dynamic directory, including after a failed
edit. The reservation is the destination of the next publication. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Edit Reader Replay

namespace Mixed

structure Snapshot where
  packed : Replay.Snapshot
  area : Area

structure Source where
  offset : Nat
  size : Nat
  fields : Residual.Fields

private def source (len : Nat) (pos : Option Nat) (a z : Std.U64 × Std.U64)
    (n : Option (Std.U64 × Std.U64)) : Option Source := do
  let p ← pos
  if p + z.2.val ≤ len then
    some ⟨p, z.2.val, a.1.val + 8, z.1.val + 8, n.map fun x => x.1.val + 8⟩
  else none

/-- First matching dynamic tags, then the first load segment mapping DT_RELA. -/
def expected (img : Image) : Option Source := do
  let d ← img.parsed.dynamic
  let a ← entry d 7#u64
  let z ← entry d 8#u64
  let elf := img.parsed.elf
  source elf.data.val.length (fileOffset elf a.2) a z (entry d 0x6ffffff9#u64)

def lookup (img : Image) : Result (Option Source) := do
  match img.parsed.dynamic with
  | none => ok none
  | some d =>
    let addr ← d.get 7#u64
    let size ← d.get 8#u64
    let count ← d.get 0x6ffffff9#u64
    match addr, size with
    | some a, some z =>
      let pos ← img.parsed.elf.offset_of a.2
      ok (source img.parsed.elf.data.val.length (pos.map UScalar.val) a z count)
    | _, _ => ok none

theorem lookupEq (img : Image) (fits : FileOffsets img.parsed.elf) :
    lookup img = ok (expected img) := by
  unfold lookup expected
  cases img.parsed.dynamic with
  | none => rfl
  | some d =>
    simp only [dynamicGet, bind_ok, Option.bind_eq_bind, Option.bind_some]
    cases entry d 7#u64 with
    | none => rfl
    | some a =>
      cases entry d 8#u64 with
      | none => rfl
      | some z =>
        obtain ⟨_, get, eq⟩ := returned (offsetOf _ a.2 fits)
        simp [get, eq]

#print axioms lookupEq


def readRow (s : Bytes) (p : Nat) : Rela :=
  { offset := scalar (field s p 8)
    kind := scalar (field s (p+8) 4)
    sym := scalar (field s (p+12) 4)
    addend := ⟨BitVec.ofNat 64 (field s (p+16) 8)⟩ }

private theorem infoLayout (r : Rela) :
    octets 8 (infoBits r) = octets 4 r.kind.val ++ octets 4 r.sym.val := by
  have bound : r.kind.val < 2^32 := r.kind.bv.isLt
  rw [infoBits, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt bound]
  simp [octets, Nat.div_div_eq_div_mul]
  omega

/-- Reading the 24 bytes produced by the extracted encoder recovers the
record, including high symbol bits and negative addends. -/
theorem readEncoded (s : Bytes) (p : Nat) (r : Rela) (a : Std.Array Std.U8 24#usize)
    (encoded : r.encode = ok a) (stored : (s.val.drop p).take 24 = a.val) :
    readRow s p = r := by
  have e := encodeRow r
  rw [encoded, WP.spec_ok] at e
  rw [← stored, wire, infoLayout] at e
  have part (i n : Nat) (hi : i + n ≤ 24) :
      field s (p+i) n = value (((octets 8 r.offset.val ++
        (octets 4 r.kind.val ++ octets 4 r.sym.val) ++ octets 8 r.addend.bv.toNat).drop i).take n) := by
    rw [← e]
    simp [field, ← List.map_drop, ← List.map_take, List.drop_take, List.drop_drop,
      List.take_take, show n ≤ 24 - i by omega]
  have off : field s p 8 = r.offset.val := by
    have h := part 0 8 (by decide)
    have fit : r.offset.val < 2^64 := r.offset.bv.isLt
    simp [octets, value] at h
    omega
  have k : field s (p+8) 4 = r.kind.val := by
    have h := part 8 4 (by decide)
    have fit : r.kind.val < 2^32 := r.kind.bv.isLt
    simp [octets, value] at h
    omega
  have sym : field s (p+12) 4 = r.sym.val := by
    have h := part 12 4 (by decide)
    have fit : r.sym.val < 2^32 := r.sym.bv.isLt
    simp [octets, value] at h
    omega
  have signed : field s (p+16) 8 = r.addend.bv.toNat := by
    have h := part 16 8 (by decide)
    have fit : r.addend.bv.toNat < 2^64 := r.addend.bv.isLt
    simp [octets, value] at h
    omega
  simp [readRow, off, k, sym, signed, asScalar]

#print axioms readEncoded

def records (src : Source) (b : Snapshot) (e : Request) (new : List Rela) : List Rela :=
  let old := (List.range (src.size / 24)).map fun i =>
    readRow b.packed.input (src.offset + i * 24)
  old.filter (fun x => !e.gone x.offset) ++ new

abbrev Attempt := Report × Residual.Output

def predictOne (b : Snapshot) (e : Request) : Attempt :=
  let r := Replay.predictOne b.packed e
  (r, match r.1 with
  | .Err _ => none
  | .Ok (new, _) => (expected (imageFromBytes b.packed.input)).bind fun src =>
      Residual.predict b.area src.fields (records src b e new) e.kind)

noncomputable def applyRows (src : Source) (b : Snapshot) (e : Request) (r : Report) : Result Attempt := do
  match r.1 with
  | .Err _ => ok (r, none)
  | .Ok (new, _) =>
    let xs := records src b e new
    if h : xs.length ≤ Std.Usize.max then
      let out ← Residual.produce b.area src.fields (Slice.from xs h) e.kind
      ok (r, out)
    else fail .panic

def advance (b : Snapshot) (r : Attempt) : Snapshot :=
  match r.2 with
  | none => b
  | some (area, q) => ⟨⟨save b.packed.input (r.1.2.2 ++ q), r.1.2.1⟩, area⟩

def store (b : Snapshot) (r : Attempt) : Result Snapshot := do
  match r.2 with
  | none => ok b
  | some (area, q) =>
    let file ← Mapped.execute b.packed.input (writes (r.1.2.2 ++ q))
    ok ⟨⟨file, r.1.2.1⟩, area⟩

noncomputable def run : Snapshot → List Request → Result (List Attempt × Snapshot)
  | b, [] => ok ([], b)
  | b, e :: es => do
    let accepted ← identify b.packed.input
    let sections ← Sections.headers b.packed.input
    if accepted.isSome && sections then
      let opened ← reopen b.packed.input
      match opened with
      | none => fail .panic
      | some img =>
        let table ← lookup img
        match table with
        | none => fail .panic
        | some src =>
          let out ← decode.rewrite e.gn img b.packed.layout e.g e.rows e.kind e.asked e.prior
          let r ← applyRows src b e (report out)
          let next ← store b r
          let (later, last) ← run next es
          ok (r :: later, last)
    else fail .panic

def forecast : Snapshot → List Request → List Attempt × Snapshot
  | b, [] => ([], b)
  | b, e :: es =>
    let r := predictOne b e
    let later := forecast (advance b r) es
    (r :: later.1, later.2)

def Fits (src : Source) (b : Snapshot) (e : Request) : Prop :=
  ∀ new ext, (Replay.predictOne b.packed e).1 = .Ok (new, ext) →
    (records src b e new).length * 24 ≤ Std.Usize.max ∧ (records src b e new).length * 24 < 2^64

def Admissible : Snapshot → List Request → Prop
  | _, [] => True
  | b, e :: es =>
    let s := b.packed.input
    let r := predictOne b e
    Sections.extent s (field s 40 8) (field s 60 2) ∧
    ∃ src, expected (imageFromBytes s) = some src ∧
    AreaRoom b.packed.layout ∧
    (∀ slots xs, ReaderSpec.table s.val.length (file s) = .found slots xs →
      EditRoom slots xs.length e.rows.val.length e.prior.bytes.val.length) ∧
    Fits src b e ∧
    (∀ a q, r.2 = some (a, q) → Allowed s (r.1.2.2 ++ q)) ∧
    Admissible (advance b r) es

def Ready (b : Snapshot) : Prop := Replay.Ready b.packed ∧ identityOK b.packed.input

private theorem rows (b : Snapshot) (e : Request) (src : Source)
    (found : expected (imageFromBytes b.packed.input) = some src) (fit : Fits src b e) :
    applyRows src b e (Replay.predictOne b.packed e) = ok (predictOne b e) := by
  unfold applyRows predictOne
  cases h : (Replay.predictOne b.packed e).1 with
  | Err => simp [h]
  | Ok pair =>
    obtain ⟨new, ext⟩ := pair
    obtain ⟨room, small⟩ := fit new ext h
    have cap : (records src b e new).length ≤ Std.Usize.max := by omega
    have run := residualWrites b.area src.fields (Slice.from (records src b e new) cap) e.kind (by simpa using small)
    simp [h, found, cap, run]

private theorem storeEq (b : Snapshot) (r : Attempt) (h : Ready b)
    (bounds : ∀ a q, r.2 = some (a, q) → Allowed b.packed.input (r.1.2.2 ++ q)) :
    store b r = ok (advance b r) := by
  have small := h.1.1.small
  unfold store advance
  cases eq : r.2 with
  | none => rfl
  | some pair =>
    obtain ⟨a, q⟩ := pair
    simp [mappedStore b.packed.input (r.1.2.2 ++ q) (by omega)
      (fun w hw => (bounds a q eq w hw).1)]

private theorem nextReady (b : Snapshot) (r : Attempt) (h : Ready b)
    (bounds : ∀ a q, r.2 = some (a, q) → Allowed b.packed.input (r.1.2.2 ++ q)) :
    Ready (advance b r) := by
  unfold advance
  split
  · exact h
  · rename_i a q yes
    have ok := bounds a q yes
    exact ⟨⟨preserved _ _ h.1.1 ok, by simpa using h.1.2⟩, identitySaved _ _ ok h.2⟩

theorem replay (b : Snapshot) (es : List Request) (start : Ready b)
    (admitEdits : Admissible b es) :
    run b es = ok (forecast b es) ∧ Ready (forecast b es).2 := by
  induction es generalizing b with
  | nil => exact ⟨rfl, start⟩
  | cons e es ih =>
    obtain ⟨sectionFit, src, found, areas, room, fit, bounds, rest⟩ := admitEdits
    obtain ⟨_, sections, agree⟩ := returned (sectionBounds _ start.1.1.header)
    cases agree.mpr sectionFit
    obtain ⟨_, identity, eq⟩ := returned (elfIdentity b.packed.input)
    cases eq.mpr start.2
    obtain ⟨_, opened, image, rfl, edit⟩ := returned
      (rewriteFile e.gn e.g e.gone e.correct b.packed.input start.1.1 start.1.2 b.packed.layout
        areas e.rows e.kind e.asked e.prior room)
    obtain ⟨out, executed, eq⟩ := returned edit
    change report out = Replay.predictOne b.packed e at eq
    obtain ⟨later, final⟩ := ih _ (nextReady b _ start bounds) rest
    refine ⟨?_, final⟩
    have ready := checkpointReady _ start.1.1 start.1.2
    have cold := coldRead _ ready.small ready.ph ready.dyn
    rw [opened, WP.spec_ok, Option.some.injEq] at cold
    have tags : lookup image = ok (some src) := by rw [cold, lookupEq _ ready.fits, found]
    simp [run, identity, sections, opened, tags, executed, eq, rows b e src found fit,
      storeEq b _ start bounds, later, forecast]
    cases forecast (advance b (predictOne b e)) es; rfl

end Mixed

#print axioms Mixed.replay
end Relr.Extracted
