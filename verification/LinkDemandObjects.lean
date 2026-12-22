import IndexedList
import LinkDemandCertificate
import LinkDemandCache
import LinkResolveContract
import LinkAudit

/-! Direct static x86-64 inputs, ordinary global and weak bindings,
no section GC. Use the winning input label's st_size. The prior image
has its own symbol table and may be missing or ambiguous. -/
namespace LinkDemand.Elf
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

structure Decoded where
  job : Job
  records : List (List LinkObjects.SizeSite)

def Decoded.sizes (x : Decoded) :=
  (x.records.flatMap id).filter fun r => x.job.parts.any fun p => p.block.id == r.sectionId

def Decoded.codes (x : Decoded) := x.records.map (List.map SizeSite.code)

def decode (files : List ByteArray) : ResultOf Decoded := do
  let us ← files.indexed.mapM fun (i,b) => readUnit i b
  let input : Input := ⟨us.map fun x => x.1.object,[],.lazy⟩
  need (valid input) "unresolved symbol or duplicate definition"
  let some start := lookup input (key defaultEntry.bytes) | throw "entry missing"
  let parts := us.flatMap fun x => x.1.parts
  let s : Source := ⟨input,parts.map Part.block,[start.sectionId],false,[]⟩
  let ids := (kept s (lookup input)).map Block.id
  need (ids.contains start.sectionId) "entry section missing"
  let live := parts.filter fun p => ids.contains p.block.id
  return ⟨{source := s, parts := live, start, options := {}, absolute := []},us.map Prod.snd⟩

def unique {α : Type} : List α → Option α
  | [x] => some x
  | _ => none

theorem unique_iff {α : Type} {xs : List α} {x : α} :
    unique xs = some x ↔ xs = [x] := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [unique]

def labels (j : Job) (d : Defn) :=
  ((j.parts.filter fun p => p.block.id == d.sectionId).flatMap Part.labels).filter fun s =>
    (s.binding == 1 || s.binding == 2) && (s.binding == 2) == d.weak &&
      key s.name == d.key && s.value == d.value

def declared (j : Job) (k : Nat) : Option Nat := do
  let d ← oracle j.source.input k
  let sym ← unique (labels j d)
  if sym.size = d.size then some d.size else none

theorem declared_size {j : Job} {k : Nat} (present : (declared j k).isSome) :
    ∃ d sym, oracle j.source.input k = some d ∧ labels j d = [sym] ∧
      sym.size = d.size ∧ declared j k = some d.size := by
  unfold declared at present
  cases win : oracle j.source.input k with
  | none => simp [win] at present
  | some d =>
    cases found : unique (labels j d) with
    | none => simp [win,found] at present
    | some sym =>
      by_cases same : sym.size = d.size
      · exact ⟨d,sym,rfl,unique_iff.mp found,same,by simp [declared,win,found,same]⟩
      · simp [win,found,same] at present

/-- A layout may list additional bases. Every ordinary relocation must
name a definition in a live contribution of this job. -/
def destinations (x : Decoded) : Bool :=
  (LinkClosure.liveSites x.job.source).all fun s =>
    !s.kind.isSize && (s.key.isSome || s.kind == .literal) &&
    s.key.toList.all fun k => (oracle x.job.source.input k).any fun d =>
      x.job.parts.any fun p => p.block.id == d.sectionId && decide (d.value ≤ p.size)

def build (x : Decoded) (l : Layout) (lld : Bool) (len : Nat) (jumps : List Jump) :
    Option Snapshot :=
  if destinations x && covered x.job.source l && x.sizes.all (fun s =>
      (l.map Base.id).contains s.sectionId && (declared x.job s.key).isSome) then
    some ⟨x.job.source,l,lld,x.sizes,fun k => (declared x.job k).getD 0,len,jumps⟩
  else none

/-- With no forwarding jumps the address and literal sites are the
reference plan. The separate SIZE list follows those fields. -/
theorem build_direct {x : Decoded} {l lld len b} (made : build x l lld len [] = some b) :
    b.fields = plan b.source b.layout (oracle b.source.input) ++ b.sizes.map b.field := by
  unfold build at made
  split at made
  · rename_i ok
    cases made
    apply direct _ rfl
    intro a live
    have valid := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).1
    exact Bool.not_eq_true' _ |>.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp valid a live)).1).1
  · contradiction

/-- Feed all decoded objects to the summary, including discarded
sections. A fresh generation can seed the history with the resulting
bit without a separate caller-supplied flag invariant. -/
theorem cold_history {x : Decoded} {l lld len jumps b i}
    (made : build x l lld len jumps = some b)
    (linked : LinkLayout.fresh b.length b.fields = some i) :
    History b (Mir.readFlag (Mir.writeFlag (summary x.codes))) i := by
  apply cold linked
  unfold build at made
  split at made
  · cases made
    intro s mem
    obtain ⟨rs,m,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    exact ⟨_,List.mem_map_of_mem m,List.mem_map_of_mem hit⟩
  · contradiction

/-- The addend applies to the unique label of the first surviving strong
definition, or first weak if no strong survives. A losing definition's
size, the placement address, and slot capacity never enter the sum. -/
theorem expression {x : Decoded} {l lld len jumps b} (made : build x l lld len jumps = some b)
    {s} (live : s ∈ b.sizes) :
    ∃ d sym, Chosen (ordered (select x.job.source.input) s.key) d ∧
      labels x.job d = [sym] ∧ (b.field s).expression = (sym.size : Int) + s.addend := by
  unfold build at made
  split at made
  · rename_i good
    cases made
    have present := (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp good).2 s live) |>.2
    have hit := (select_exact x.job.source.input _).mp rfl
    obtain ⟨d,sym,win,label,size,got⟩ := declared_size present
    exact ⟨d,sym,(lookup_ordered hit _ _).mp (by rw [lookup_oracle,win]),
      label,by simp [Snapshot.field,size_expression,got,size]⟩
  · contradiction

/-- The actual size field of a GNU-mode repair equals the reference
field, including the current file offset and virtual placement. -/
theorem repair_size {x : Decoded} {l len jumps b} (made : build x l false len jumps = some b)
    {s} (live : s ∈ b.sizes) :
    b.field s = place l (oracle x.job.source.input) s.site := by
  unfold build at made
  split at made
  · rename_i good
    cases made
    have present := ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp good).2 s live)).2
    obtain ⟨d,_,win,_,_,got⟩ := declared_size present
    simp only [Snapshot.field,got,← size_place,win,Option.map_some]
  · contradiction

/-- Default-visible static output without synthetic, copied, localized
or folded symbols. Pinned-address substitution does not change st_size. -/
def globals (b : ByteArray) : ResultOf (List (Nat × Nat)) := do
  let f ← readInfoAs 8 2 b
  let some table := f.sections[f.table]? | throw "missing symbol table"
  let mut rows := []
  for (i,s) in f.symbols.toList.indexed do
    let visibility := number b (table.start + i*24 + 5) 1 % 4
    if Mir.eligible s.binding visibility s.sect then
      rows := (key s.name,s.size) :: rows
  return rows.reverse

def previous (rows : List (Nat × Nat)) (k : Nat) :=
  Mir.previous ((rows.filter fun r => r.1 == k).map Prod.snd)

private theorem ambiguous (xs : List Nat) :
    xs.foldl Mir.insert (some none) = some none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem unique_size (xs : List Nat) : Mir.previous xs = unique xs := by
  match xs with
  | [] | [_] => rfl
  | _ :: _ :: ys =>
    change (ys.foldl Mir.insert (some none)).join = none
    rw [ambiguous]
    rfl

theorem previous_iff (rows : List (Nat × Nat)) (k n : Nat) :
    previous rows k = some n ↔ (rows.filter fun r => r.1 == k).map Prod.snd = [n] := by
  rw [previous,unique_size,unique_iff]

end LinkDemand.Elf
