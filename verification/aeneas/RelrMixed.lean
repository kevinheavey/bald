import RelrSparseWrite
import RelrRetell
import RelrIdentity

/-! Reopen both tables after each replacement. Look up the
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
  tagged : Std.U64 × Std.U64
  count : Option Std.U64

private def source (len : Nat) (pos : Option Nat) (a z : Std.U64 × Std.U64)
    (n : Option (Std.U64 × Std.U64)) : Option Source := do
  let p ← pos
  if p + z.2.val ≤ len then
    some ⟨p, z.2.val, ⟨a.1.val + 8, z.1.val + 8, n.map fun x => x.1.val + 8⟩,
      (a.2, z.2), n.map Prod.snd⟩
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

structure Bound extends Replay.Request where
  plan : Changes.Plan

def readRows (s : Bytes) (p size : Nat) : List Rela :=
  (List.range (size / 24)).map fun i => readRow s (p + i * 24)

def kept (src : Source) (b : Snapshot) (e : Bound) :=
  (readRows b.packed.input src.offset src.size).filter (Changes.keep e.plan e.gone)

def lazyRows (plt : Directory.Plt) : Changes.LazyTable :=
  plt.map fun (base, data) => (base, readRows data 0 data.val.length)

private theorem sliceRow (s data : Bytes) (base size pos : Nat)
    (part : data.val = (s.val.drop base).take size) (fits : pos + 24 ≤ size) :
    readRow data pos = readRow s (base + pos) := by
  have fields (i n : Nat) (h : i + n ≤ 24) :
      field data (pos+i) n = field s (base+pos+i) n := by
    simp [field,part,List.drop_take,List.drop_drop,List.take_take,Nat.add_assoc,
      show n ≤ size - (pos+i) by omega]
  have first := fields 0 8 (by decide)
  simp only [Nat.add_zero] at first
  rw [readRow,readRow,first,fields 8 4 (by decide),fields 12 4 (by decide),fields 16 8 (by decide)]

/-- The PLT slice and the original file give identical records at the
absolute offsets used by the addend writer. A bad span yields no rows. -/
theorem pltRows (s : Bytes) (r : Directory.Row) :
    lazyRows (Directory.pltData s (some r)) = some (r.offset.val,
      if r.kind = 8#u32 ∨ s.val.length < r.offset.val + r.size.val then []
      else readRows s r.offset.val r.size.val) := by
  by_cases nobits : r.kind = 8#u32
  · simp [lazyRows,Directory.pltData,Directory.contents,nobits,Reader.window,readRows]
  by_cases fits : r.offset.val + r.size.val ≤ s.val.length
  · have len : r.size.val ≤ s.val.length - r.offset.val := by omega
    simp [lazyRows,Directory.pltData,Directory.contents,nobits,Reader.window,fits,
      Nat.not_lt.mpr fits,readRows,len]
    intro i hi
    exact sliceRow s _ r.offset.val r.size.val (i*24) (by simp) (by omega)
  · simp [lazyRows,Directory.pltData,Directory.contents,nobits,Reader.window,fits,
      Nat.lt_of_not_ge fits,readRows]

#print axioms pltRows

theorem pltRoom (s : Bytes) (row : Option Directory.Row) (small : s.val.length < 2^64) :
    Changes.TableRoom (lazyRows (Directory.pltData s row)) := by
  intro base rows found
  cases row with
  | none => contradiction
  | some r =>
    rw [pltRows] at found
    have off : r.offset.val < 2^64 := r.offset.bv.isLt
    have bound := s.property
    split at found <;> cases found <;> simp [readRows] <;> omega

#print axioms pltRoom

def prepared (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) :=
  Changes.prepare e.plan (lazyRows e.plan.plt) (kept src b e) new

def before (q : Queue) (out : Residual.Output) :=
  out.map fun (a, writes) => (a, q ++ writes)

def whole (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Residual.Output := do
  let (xs, q) ← prepared src b e new
  before q (Residual.predict b.area src.fields xs e.kind)

noncomputable def replaceRows (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) :
    Result Residual.Output := do
  let withdrawn ← Changes.withdrawn e.plan
  let symbols ← Changes.Dynsym.readFilter e.plan.dynsym
  let keepers ← Changes.select (Changes.rowTest e.plan symbols withdrawn e.gone)
    (readRows b.packed.input src.offset src.size)
  let rows ← Changes.rebuild e.plan (lazyRows e.plan.plt) keepers new
  match rows with
  | none => ok none
  | some (xs, q) =>
    if h : xs.length ≤ Std.Usize.max then
      let out ← Residual.produce b.area src.fields (Slice.from xs h) e.kind
      ok (before q out)
    else fail .panic

structure Candidate where
  old : List Rela
  coming : List Rela
  tail : List Rela

/-- Require a count field before staging, so the default used to
project its address in the success branch is unreachable. -/
def candidate (src : Source) (b : Snapshot) (e : Bound) (new : List Rela)
    (limits : Option (Nat × Nat)) : Option Candidate := do
  let (count, n) ← limits
  let _ ← src.fields.count
  let all := (List.range count).map fun i => readRow b.packed.input (b.area.offset.val + i * 24)
  let others := (all.drop n).filter fun r => !e.gone r.offset
  some ⟨all.take n, new.filter (Residual.first e.kind),
    others ++ new.filter (fun r => !Residual.first e.kind r)⟩

def eligible (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) :=
  if e.plan.plain then candidate src b e new (InPlace.allowed b.packed.input b.area src.tagged src.count) else none

def attempt (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Residual.Output :=
  (eligible src b e new).bind fun x =>
    InPlace.predict b.area src.fields.size (src.fields.count.getD 0) (fun r => e.gone r.offset) x.old x.coming x.tail

noncomputable def trySparse (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) :
    Result InPlace.Staged := do
  let limits ← extent b.packed.input b.area src.tagged src.count
  match candidate src b e new (InPlace.projectExtent limits) with
  | none => ok (none, [])
  | some x => InPlace.stage b.area (fun r => e.gone r.offset) x.old x.coming x.tail

def Room (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) : Prop :=
  (∀ x, eligible src b e new = some x →
    let bytes := (x.old.length + x.coming.length + x.tail.length) * 24
    bytes ≤ Std.Usize.max ∧ b.area.offset.val + bytes < 2^64) ∧
  (attempt src b e new = none →
    Changes.SlotRoom (e.plan.own.getD []) (kept src b e) ∧
    (∀ xs q, prepared src b e new = some (xs, q) →
      xs.length * 24 ≤ Std.Usize.max ∧ xs.length * 24 < 2^64))

/-- The sparse writer can fill the queue before it checks capacity. -/
def Space (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) (prior : Queue) : Prop :=
  prior.length ≤ Std.Usize.max ∧ ∀ x, eligible src b e new = some x →
    prior.length + (InPlace.planned b.area (fun r => e.gone r.offset) x.old x.coming x.tail).2.length
      ≤ Std.Usize.max

noncomputable def dispatch (src : Source) (b : Snapshot) (e : Bound) (new : List Rela)
    (prior : Queue) : Result (Queue × Residual.Output) := do
  let (out, q) ← Changes.routeRows e.plan.index.isSome e.plan.template prior
    (fun _ => trySparse src b e new)
  match out with
  | none => ok (q, none)
  | some next =>
    let delta := q.drop prior.length
    ok (q.take prior.length, InPlace.publish src.fields.size (src.fields.count.getD 0) (some next, delta))

theorem routeEq (src : Source) (b : Snapshot) (e : Bound) (new : List Rela) (prior : Queue)
    (h : Room src b e new) (space : Space src b e new prior) :
    dispatch src b e new prior = ok (prior, attempt src b e new) := by
  unfold dispatch attempt
  by_cases gate : e.plan.plain = true
  · have plain : e.plan.index.isSome = false ∧ e.plan.template = false := by
      simpa [Changes.Plan.plain] using gate
    rw [plain.1, plain.2]
    obtain ⟨_, run, eq⟩ := returned (sparseAdmission b.packed.input b.area src.tagged src.count)
    have trial : trySparse src b e new = (match eligible src b e new with
        | none => ok (none, [])
        | some x => InPlace.stage b.area (fun r => e.gone r.offset) x.old x.coming x.tail) := by
      simp only [trySparse, eligible, gate, ite_true, run, bind_ok, eq]
    cases hx : eligible src b e new with
    | none =>
      rw [hx] at trial
      rw [Changes.checkpoint prior _ none [] trial (by simpa using space.1)]
      simp
    | some x =>
      obtain ⟨room, small⟩ := h.1 x hx
      rw [hx] at trial
      let plan := InPlace.planned b.area (fun r => e.gone r.offset) x.old x.coming x.tail
      have stage := sparseStage b.area (fun r => e.gone r.offset) x.old x.coming x.tail room small
      have out := sparseWrites b.area src.fields.size (src.fields.count.getD 0)
        (fun r => e.gone r.offset) x.old x.coming x.tail room small
      rw [InPlace.probe, stage, bind_ok] at out
      rw [Changes.checkpoint prior _ plan.1 plan.2 (trial.trans stage) (space.2 x hx)]
      simp only [Option.bind_some]
      rw [ok.injEq] at out
      rw [← out]
      unfold plan
      cases ho : (InPlace.planned b.area (fun r => e.gone r.offset) x.old x.coming x.tail).1 <;>
        simp [InPlace.publish, ho]
  · have skip : e.plan.index.isSome || e.plan.template := by
      cases hi : e.plan.index <;> simp [Changes.Plan.plain, hi] at gate ⊢
      exact gate
    rw [Changes.bypass _ _ _ _ space.1 skip]
    simp [eligible, gate]

#print axioms routeEq

private theorem wholeEq (src : Source) (b : Snapshot) (e : Bound) (new : List Rela)
    (cap : Changes.TableRoom (lazyRows e.plan.plt))
    (h : Room src b e new) (no : attempt src b e new = none) :
    replaceRows src b e new = ok (whole src b e new) := by
  obtain ⟨slots, fits⟩ := h.2 no
  have filterEq : Changes.select
      (Changes.rowTest e.plan (Changes.Dynsym.forFilter e.plan.dynsym) e.plan.withdrawn e.gone)
      (readRows b.packed.input src.offset src.size) =
      ok (kept src b e) := Changes.selectEq _ _ (Changes.rowTestEq _ _) _
  simp only [replaceRows, Changes.withdrawnEq, Changes.Dynsym.filterEq, whole, filterEq,
    Changes.rebuildEq _ _ _ _ slots cap, bind_ok]
  cases hx : prepared src b e new with
  | none => unfold prepared at hx; simp [hx]
  | some pair =>
    obtain ⟨xs, q⟩ := pair
    obtain ⟨room, small⟩ := fits xs q hx
    have cap : xs.length ≤ Std.Usize.max := by omega
    have run := residualWrites b.area src.fields (Slice.from xs cap) e.kind (by simpa using small)
    unfold prepared at hx
    simp [hx, cap, run]

abbrev Attempt := Report × Residual.Output

def predictOne (b : Snapshot) (e : Bound) : Attempt :=
  let r := Replay.predictOne b.packed e.toRequest
  (r, match r.1 with
  | .Err _ => none
  | .Ok (new, _) => (expected (imageFromBytes b.packed.input)).bind fun src =>
      (attempt src b e new).orElse fun _ => whole src b e new)

noncomputable def applyRows (src : Source) (b : Snapshot) (e : Bound) (r : Report) : Result Attempt := do
  match r.1 with
  | .Err _ => ok (r, none)
  | .Ok (new, _) =>
    let (prior, probe) ← dispatch src b e new r.2.2
    let restored := (r.1, r.2.1, prior)
    match probe with
    | some done => ok (restored, some done)
    | none =>
      let out ← replaceRows src b e new
      ok (restored, out)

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

/-- The caller supplies patch data. Bind it to the section directory in
the current snapshot, including after a previous queue changed the file. -/
structure Update extends Replay.Request where
  settings : Changes.Settings
  exports : Option Changes.Candidates.Patch

def Update.bind (u : Update) (parts : Option Directory.Parts) : Option Bound :=
  (parts.bind (Changes.resolve u.settings u.exports)).map fun plan => ⟨u.toRequest,plan⟩

private theorem boundPlt (s : Bytes) (u : Update) (e : Bound)
    (small : s.val.length < 2^64) (bound : u.bind (Directory.expected s) = some e) :
    Changes.TableRoom (lazyRows e.plan.plt) := by
  cases dir : Directory.spec s with
  | none => simp [Update.bind,Directory.expected,dir] at bound
  | some t =>
    have room : Changes.TableRoom (lazyRows (Directory.parts s t).plt) :=
      pltRoom s _ small
    simp only [Update.bind,Directory.expected,dir,Option.map_some,Option.bind_some,
      Option.map_eq_some_iff] at bound
    obtain ⟨plan,h,rfl⟩ := bound
    cases patch : u.exports <;> simp [Changes.resolve,patch] at h
    · subst plan
      exact room
    · obtain ⟨_,_,rfl⟩ := h
      exact room

noncomputable def run : Snapshot → List Update → Result (List Attempt × Snapshot)
  | b, [] => ok ([], b)
  | b, u :: es => do
    let accepted ← identify b.packed.input
    let sections ← Sections.headers b.packed.input
    if accepted.isSome && sections then
      let parts ← Directory.locate b.packed.input
      match u.bind parts with
      | none => fail .panic
      | some e =>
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

def forecast : Snapshot → List Update → List Attempt × Snapshot
  | b, [] => ([], b)
  | b, u :: es =>
    match u.bind (Directory.expected b.packed.input) with
    | none => ([], b)
    | some e =>
      let r := predictOne b e
      let later := forecast (advance b r) es
      (r :: later.1, later.2)

def Fits (src : Source) (b : Snapshot) (e : Bound) : Prop :=
  ∀ new ext, (Replay.predictOne b.packed e.toRequest).1 = .Ok (new, ext) →
    Room src b e new ∧ Space src b e new (Replay.predictOne b.packed e.toRequest).2.2

def Admissible : Snapshot → List Update → Prop
  | _, [] => True
  | b, u :: es =>
    let s := b.packed.input
    Sections.extent s (field s 40 8) (field s 60 2) ∧
    ∃ e, u.bind (Directory.expected s) = some e ∧
    let r := predictOne b e
    ∃ src, expected (imageFromBytes s) = some src ∧
    AreaRoom b.packed.layout ∧
    (∀ slots xs, ReaderSpec.table s.val.length (file s) = .found slots xs →
      EditRoom slots xs.length e.rows.val.length e.prior.bytes.val.length) ∧
    Fits src b e ∧
    (∀ a q, r.2 = some (a, q) → Allowed s (r.1.2.2 ++ q)) ∧
    Admissible (advance b r) es

def Ready (b : Snapshot) : Prop := Replay.Ready b.packed ∧ identityOK b.packed.input

private theorem rows (b : Snapshot) (e : Bound) (src : Source)
    (found : expected (imageFromBytes b.packed.input) = some src) (fit : Fits src b e)
    (cap : Changes.TableRoom (lazyRows e.plan.plt)) :
    applyRows src b e (Replay.predictOne b.packed e.toRequest) = ok (predictOne b e) := by
  unfold applyRows predictOne
  cases h : (Replay.predictOne b.packed e.toRequest).1 with
  | Err => simp [h]
  | Ok pair =>
    obtain ⟨new, ext⟩ := pair
    obtain ⟨room, space⟩ := fit new ext h
    simp only [h, found, Option.bind_some, routeEq src b e new _ room space, bind_ok]
    cases no : attempt src b e new with
    | some out => simp [← h]
    | none => simp [wholeEq src b e new cap room no, ← h]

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

theorem replay (b : Snapshot) (es : List Update) (start : Ready b)
    (admitEdits : Admissible b es) :
    run b es = ok (forecast b es) ∧ Ready (forecast b es).2 := by
  induction es generalizing b with
  | nil => exact ⟨rfl, start⟩
  | cons u es ih =>
    obtain ⟨sectionFit, e, bound, src, found, areas, room, fit, bounds, rest⟩ := admitEdits
    have located := Directory.locateEq _ start.1.1.header sectionFit
    obtain ⟨_, sections, agree⟩ := returned (sectionBounds _ start.1.1.header)
    cases agree.mpr sectionFit
    obtain ⟨_, identity, eq⟩ := returned (elfIdentity b.packed.input)
    cases eq.mpr start.2
    obtain ⟨_, opened, image, rfl, edit⟩ := returned
      (rewriteFile e.gn e.g e.gone e.correct b.packed.input start.1.1 start.1.2 b.packed.layout
        areas e.rows e.kind e.asked e.prior room)
    obtain ⟨out, executed, eq⟩ := returned edit
    change report out = Replay.predictOne b.packed e.toRequest at eq
    obtain ⟨later, final⟩ := ih _ (nextReady b _ start bounds) rest
    refine ⟨?_, by simpa only [forecast,bound] using final⟩
    have ready := checkpointReady _ start.1.1 start.1.2
    have cold := coldRead _ ready.small ready.ph ready.dyn
    rw [opened, WP.spec_ok, Option.some.injEq] at cold
    have tags : lookup image = ok (some src) := by rw [cold, lookupEq _ ready.fits, found]
    have cap := boundPlt _ _ _ (by have := ready.small; omega) bound
    simp [run, identity, sections, located, bound, opened, tags, executed, eq, rows b e src found fit cap,
      storeEq b _ start bounds, later, forecast]
    cases forecast (advance b (predictOne b e)) es; rfl

namespace PltTests

-- Two sections share a name. The first has one nonlocal descriptor,
-- one matching descriptor and five trailing bytes. The second is valid.
private def input : Bytes :=
  let header := [127,69,76,70,2,1] ++ octets 34 0 ++ octets 8 160 ++ octets 10 0 ++
    octets 2 64 ++ octets 2 4 ++ octets 2 1
  let names := [0,46,114,101,108,97,46,112,108,116,0] ++ octets 5 0
  let desc := fun sym => octets 8 32 ++ octets 4 1031 ++ octets 4 sym ++ octets 8 1
  let payload := desc 1 ++ desc 0 ++ desc 0 ++ octets 8 0
  let record := Changes.DirectoryTests.record
  let directory := record 0 0 0 0 0 ++ record 0 3 64 11 0 ++
    record 1 4 80 53 0 ++ record 1 4 128 24 0
  let data := (header ++ names ++ payload ++ directory).map (scalar (ty := .U8))
  if h : data.length ≤ Std.Usize.max then Slice.from data h else Slice.from [] (by scalar_tac)

private def table (q : Queue) :=
  lazyRows ((Directory.expected (save input q)).bind (·.plt))

private def extent (q : Queue) := (table q).map fun (p,rs) => (p,rs.length)

private def edit (q : Queue) :=
  (Changes.retell .Aarch64 (table q) [⟨32#u64, .Pair, .Existing 7#u64⟩] ([], [])).map Prod.snd

#guard extent [] == some (80,2)
#guard edit [] == some [(120, [7,0,0,0,0,0,0,0])]
-- Clearing the first descriptor's symbol makes it the first match.
#guard edit [(80+12,[0])] == some [(96, [7,0,0,0,0,0,0,0])]
-- Header 2 starts at 288. Move it, truncate its last complete record, or hide its name.
#guard edit [(288+24,[128])] == some [(144, [7,0,0,0,0,0,0,0])]
#guard (edit [(288+32,[47])]).isNone
#guard edit [(288,[0])] == some [(144, [7,0,0,0,0,0,0,0])]
#guard (table [(65,[0])]).isNone
-- Neither an unreadable range nor SHT_NOBITS falls through to the duplicate.
#guard extent [(288+24,octets 8 (2^64-1))] == some (2^64-1,0)
#guard extent [(288+4,[8])] == some (80,0)

end PltTests

end Mixed

#print axioms Mixed.replay
end Relr.Extracted
