import RelrRustDecode
import RelrRustDecodeTablesMir
import RelrEndToEnd

/-!
Lift a cold read through the production Tags::read, table and relatives
control flow. In particular the public record reader treats an invalid
table as empty, while the rewrite path distinguishes an error from an
absent table. The two empty results can be observationally identical.
-/
namespace Relr.RustTables

open FileHistory Store History Refinement MappedHistory Mapping Directory

def raw (z : Region) (d : Map) (f : File) : Image :=
  ⟨some (fun k => (z.locate f k).map fun o => (o - 8, fetch 8 false f o)),
   offsetOf d.segments,
   fun o n => if o + n ≤ d.size then some (read f o n) else none⟩

def records (kind : Nat) (words : Memory) (sites : List Nat) : List Rela :=
  sites.map fun p => ⟨p, 0, kind, signed (words p)⟩

theorem signed_bits (v : Nat) (fit : v < 2^64) :
    -(2^63) ≤ signed v ∧ signed v < 2^63 ∧ (signed v % 2^64).toNat = v := by
  unfold signed
  have h : (v : Int) % 2^64 = (v : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  split
  · rw [h, show (v : Int).toNat = v from rfl]; omega
  · rw [Int.sub_emod, Int.emod_self, h, Int.sub_zero, h, show (v : Int).toNat = v from rfl]; omega

private theorem parsed (z : Region) (d : Map) (f : File) (s : State)
    (found : Directory.parse z d.segments d.size d.fields f = some (layout d, s)) :
    Tagged z (layout d) f ∧
    (∃ o, offsetOf d.segments (fetch 8 false f (layout d).addrTag) = some o ∧
      o + fetch 8 false f (layout d).sizeTag ≤ d.size ∧
      s.image.table = read f o (fetch 8 false f (layout d).sizeTag)) ∧
    s.image.words = memory 8 false (layout d) f := by
  simp [Directory.parse, Option.bind_eq_some_iff] at found
  obtain ⟨a, ha, b, hb, o, addr, bound, lay, rfl⟩ := found
  have first : a = (layout d).addrTag := congrArg Layout.addrTag lay
  have second : b = (layout d).sizeTag := congrArg Layout.sizeTag lay
  subst a b
  dsimp only
  rw [lay]
  refine ⟨⟨ha, hb⟩, ⟨o, addr, bound, ?_⟩, rfl⟩
  rfl

private theorem value_at (z : Region) (d : Map) (f : File)
    (ok : check 8 d) (p : Nat) (hp : p ∈ d.fields) :
    valueMir (raw z d f) p = some (signed (memory 8 false (layout d) f p)) := by
  simp only [check, Bool.and_eq_true] at ok
  have field := (List.all_eq_true.mp ok.2) p hp
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at field
  obtain ⟨o, map⟩ := field.1.1
  obtain ⟨addr, bound⟩ := mapRange_sound map
  simp [valueMir, raw, addr, bound, Store.read, memory, layout, MappedHistory.offset, hp, fetch, Relr.order]

/-- The two destinations are taken from the first occurrences of the
requested keys. Reading uses their values, not their file offsets. -/
theorem table_exact (z : Region) (d : Map) (f : File) (s : State)
    (size : d.size < 2^64)
    (found : Directory.parse z d.segments d.size d.fields f = some (layout d, s))
    (valid : ∀ b ∈ s.image.table, b < 256) :
    tableMir (raw z d f) = some
      (match readIncremental s.image.table with
       | none => .malformed
       | some sites => .found ((layout d).addrTag - 8, (layout d).sizeTag - 8) sites) := by
  obtain ⟨tag, ⟨o, addr, bound, eq⟩, _⟩ := parsed z d f s found
  have small : s.image.table.length < 2^64 := by
    rw [eq]
    simp only [Store.read, List.length_map, List.length_range]
    omega
  simp [tableMir, raw, tagsMir, tag.1, tag.2, addr, bound, ← eq,
    RustDecode.decode_exact _ valid small]
  cases readIncremental s.image.table <;> rfl

private theorem records_at (z : Region) (d : Map) (f : File) (kind : Nat) (sites : List Nat)
    (ok : check 8 d) (covered : ∀ p ∈ sites, p ∈ d.fields) :
    sites.filterMap (recordMir (raw z d f) kind) = records kind (memory 8 false (layout d) f) sites := by
  induction sites with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at covered
    simp only [List.filterMap_cons, recordMir, value_at _ _ _ ok p covered.1,
      Option.bind_eq_bind, Option.bind_some]
    exact congrArg (fun xs => _ :: xs) (ih covered.2)

/-- Reopening yields exactly the decoded records, preserving multiplicity
and order, with each implicit addend interpreted as a signed 64-bit word. -/
theorem parsed_records (z : Region) (d : Map) (f : File) (s : State) (kind : Nat) (sites : List Nat)
    (ok : check 8 d) (size : d.size < 2^64)
    (found : Directory.parse z d.segments d.size d.fields f = some (layout d, s))
    (valid : ∀ b ∈ s.image.table, b < 256)
    (decoded : readIncremental s.image.table = some sites) (covered : ∀ p ∈ sites, p ∈ d.fields) :
    tableMir (raw z d f) = some (.found ((layout d).addrTag - 8, (layout d).sizeTag - 8) sites) ∧
    relativesMir (raw z d f) kind = some (records kind s.image.words sites) := by
  have h := table_exact z d f s size found valid
  rw [decoded] at h
  refine ⟨h, ?_⟩
  rw [relativesMir, h, (parsed _ _ _ _ found).2.2]
  exact congrArg some (records_at z d f kind sites ok covered)

/-- An independent specification using Directory.parse and the incremental
wire semantics. No parse result can mean either "do not have both tags"
or "have both tags but the byte range does not exist". -/
def inspect (z : Region) (d : Map) (f : File) : Result :=
  match Directory.parse z d.segments d.size d.fields f with
  | none =>
    if (z.locate f 36).isSome && (z.locate f 35).isSome then .malformed else .missing
  | some (l, state) =>
    match readIncremental state.image.table with
    | none => .malformed
    | some sites => .found (l.addrTag - 8, l.sizeTag - 8) sites

set_option maxHeartbeats 800000 in
/-- Every byte slice, including malformed tables and missing keys. No
ordering or separation of the load segments is needed for this result. -/
theorem inspect_exact (z : Region) (d : Map) (f : File)
    (size : d.size < 2^64) (octets : ∀ p < d.size, f p < 256) :
    tableMir (raw z d f) = some (inspect z d f) := by
  cases ha : z.locate f 36 with
  | none => simp [inspect, Directory.parse, tableMir, raw, tagsMir, ha]
  | some a =>
    cases hb : z.locate f 35 with
    | none => simp [inspect, Directory.parse, tableMir, raw, tagsMir, ha, hb]
    | some b =>
      cases h : offsetOf d.segments (fetch 8 false f a) with
      | none => simp [inspect, Directory.parse, tableMir, raw, tagsMir, ha, hb, h]
      | some o =>
        let n := fetch 8 false f b
        by_cases space : o + n ≤ d.size
        · have valid : ∀ b ∈ Store.read f o n, b < 256 := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp hi
            exact octets _ (by omega)
          have small : (Store.read f o n).length < 2^64 := by
            simp only [Store.read, List.length_map, List.length_range]
            omega
          have agree := RustDecode.decode_exact _ valid small
          dsimp [n] at space agree
          simp [inspect, Directory.parse, tableMir, raw, tagsMir, ha, hb, h,
            space, agree]
          cases readIncremental (Store.read f o (fetch 8 false f b)) <;> rfl
        · dsimp [n] at space
          simp [inspect, Directory.parse, tableMir, raw, tagsMir, ha, hb, h, space]

/-- A place that is not file-backed or whose word runs off the end
is skipped. This condition is weaker than mapRange. Only the first
byte needs to match the segment for the production reader. -/
def implicitRecord (d : Map) (f : File) (kind p : Nat) : Option Rela :=
  match offsetOf d.segments p with
  | none => none
  | some o =>
    if o + 8 ≤ d.size then some ⟨p, 0, kind, signed (fetch 8 false f o)⟩ else none

theorem relatives_exact (z : Region) (d : Map) (f : File) (kind : Nat)
    (size : d.size < 2^64) (octets : ∀ p < d.size, f p < 256) :
    relativesMir (raw z d f) kind = some
      (match inspect z d f with
       | .found _ sites => sites.filterMap (implicitRecord d f kind)
       | _ => []) := by
  have record : recordMir (raw z d f) kind = implicitRecord d f kind := by
    funext p
    cases h : offsetOf d.segments p with
    | none => simp [recordMir, valueMir, raw, implicitRecord, h]
    | some o =>
      by_cases fit : o + 8 ≤ d.size <;>
        simp [recordMir, valueMir, raw, implicitRecord, h, fit, Store.read, fetch, Relr.order]
  rw [relativesMir, inspect_exact z d f size octets, record]
  cases inspect z d f <;> rfl

/-- The actual decoder can refuse a checkpoint which the mathematical
loader can still consume, for example because of a final padding window.
The fallible and infallible entry points then return different answers. -/
theorem checkpoint_records (z : Region) (d : Map) (f : File) (kind : Nat)
    (ok : check 8 d) (size : d.size < 2^64) (plan : Decisions.Plan)
    (valid : Decisions.Valid 8 plan) (covered : Covered (layout d) plan)
    (found : Directory.parse z d.segments d.size d.fields f =
      some (layout d, Decisions.render 8 false plan)) :
    let sites := canonical plan.sites
    let accepts := readable none (Decisions.entries 8 plan)
    tableMir (raw z d f) = some
      (if accepts then .found ((layout d).addrTag - 8, (layout d).sizeTag - 8) sites else .malformed) ∧
    relativesMir (raw z d f) kind = some
      (if accepts then records kind plan.words sites else []) := by
  have bytes : ∀ b ∈ (Decisions.render 8 false plan).image.table, b < 256 :=
    validBytes 8 false _
  have prior := Decisions.checked_read plan valid
  cases h : readable none (Decisions.entries 8 plan) with
  | true =>
    rw [ite_eq_left h] at prior
    exact parsed_records z d f _ kind _ ok size found bytes prior
      (fun p hp => covered p ((canonical_mem p _).mp hp))
  | false =>
    rw [ite_eq_right (by simpa using h)] at prior
    have bad := table_exact z d f _ size found bytes
    rw [prior] at bad
    exact ⟨bad, by rw [relativesMir, bad]; rfl⟩

/-- For arbitrary admissible histories, the generated MIR reader recovers
the forecast signed records from the scheduled file output at every
readable checkpoint, and the exact failure otherwise. -/
theorem history_records (d : Map) (ok : check 8 d) (size : d.size < 2^64)
    (z : Region) (s : Disk) (kind : Nat)
    (vis : Visible 8 false d s) (present : s.present) (tag : Tagged z (layout d) s.bytes)
    (space : Reserved z (layout d)) (plan : Decisions.Plan)
    (valid : Decisions.Valid 8 plan) (covered : Covered (layout d) plan)
    (start : reopen 8 false (direct d) (image d s) = Decisions.render 8 false plan)
    (rs : List Request) (allowed : ∀ r ∈ rs, permitted 8 d r ∧ Keeps z (layout d) r) :
    let result := Decisions.forecast 8 false plan (rs.map (command 8 (layout d)))
    let last := result.1
    let sites := canonical last.sites
    let accepts := readable none (Decisions.entries 8 last)
    ∃ final : Disk,
      (∀ choose, scheduledRun 8 false (layout d) choose 0 s rs = some (final, result.2)) ∧
      tableMir (raw z d final.bytes) = some
        (if accepts then .found ((layout d).addrTag - 8, (layout d).sizeTag - 8) sites else .malformed) ∧
      relativesMir (raw z d final.bytes) kind = some
        (if accepts then records kind last.words sites else []) := by
  obtain ⟨final, _, parsedLast, _, scheduled, _⟩ :=
    EndToEnd.publication d ok z s vis present tag space plan valid covered start rs allowed
  have finalValid := (Decisions.checkpoint 8 (.inr rfl) false plan valid
    (rs.map (command 8 (layout d)))).2
  have ready := fun r hr => ready_of_permitted ok r (allowed r hr).1
  have finalCoverage := forecast_covered 8 false _ plan covered rs ready
  exact ⟨final, fun choose => (scheduled choose).1,
    checkpoint_records z d final.bytes kind ok size _ finalValid finalCoverage parsedLast⟩

end Relr.RustTables
