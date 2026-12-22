import LinkArchiveStorage

/-! The directory is keyed by metadata address. The returned pointer
is a view at the recorded word offset. We model that projection,
including the zero niche, without dereferencing a machine address. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkReference.Batch
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 3400000

def slice (xs : List Std.Usize) : Slice Std.Usize :=
  .from (xs.take Std.Usize.max) (by simp)

def stored (bs : List Block) (d : Region) :=
  slice (fetch (entries bs) d.start d.count)

def request (bs : List Block) (ptr : Nat → Std.Usize) (address count : Std.Usize) :
    Result Keys.Retained := do
  match lookup bs address with
  | none => ok none
  | some d =>
    let pair ← NameKeys.matching (some (ptr d.start,Keys.hostIndex d.count)) count
    ok (pair.map fun _ => stored bs d)

def read (bs : List Block) (address count : Std.Usize) : Keys.Retained := do
  let d ← lookup bs address
  if Keys.hostIndex d.count = count then some (stored bs d) else none

theorem requested (bs : List Block) (ptr : Nat → Std.Usize) (address count : Std.Usize) :
    request bs ptr address count = ok (read bs address count) := by
  rw [request,read]
  cases lookup bs address with
  | none => rfl
  | some d =>
    by_cases eq : Keys.hostIndex d.count = count <;> simp [NameKeys.matching,eq]

theorem read_iff {bs : List Block} {address count : Std.Usize} {xs : Slice Std.Usize} :
    read bs address count = some xs ↔
      ∃ d, lookup bs address = some d ∧ Keys.hostIndex d.count = count ∧ stored bs d = xs := by
  unfold read
  cases lookup bs address with
  | none => simp
  | some d =>
    by_cases eq : Keys.hostIndex d.count = count <;> simp [eq]

structure Publication where
  members : List Nat
  keep : Keep
  published : Nat → Std.Usize
  current : Nat → Std.Usize
  bound : Nat

namespace Publication

def blocks (p : Publication) (table : LazyTable) (f : Hashes) (r : Request) :=
  p.members.map fun i => Block.mk (p.published i) (words table f r p.keep i)

def retained (p : Publication) (t : Catalog) (table : LazyTable) (f : Hashes)
    (r : Request) : Retention := fun i =>
  if p.bound = t.capacity + 1 then
    read (p.blocks table f r) (p.current i) (Keys.hostIndex (inputNames r i).length)
  else none

structure Valid (p : Publication) (r : Request) (j : Job) : Prop where
  fits : ∀ i ∈ p.members, (inputNames r i).length ≤ Std.Usize.max
  occupied : ∀ i ∈ p.members, ∀ k ∈ p.members, p.published i = p.published k →
    0 < (inputNames r i).length → 0 < (inputNames r k).length → i = k
  distinct : ∀ x ∈ activeRows r j, ∀ i ∈ p.members,
    p.published i = p.current x.file →
    (inputNames r i).length = (inputNames r x.file).length → i = x.file

def currentMember (p : Publication) (t : Catalog) (i : Nat) :=
  p.bound = t.capacity + 1 ∧ i ∈ p.members ∧ p.published i = p.current i

variable {p : Publication} {r : Request} {j : Job} {t : Catalog} {table : LazyTable}
    {f : Hashes} {x : InputRow} {xs : Slice Std.Usize}

theorem stale (mismatch : p.bound ≠ t.capacity + 1) :
    p.retained t table f r = Archive.empty := by
  funext idx
  simp [retained,mismatch,Archive.empty]

theorem Valid.hit (valid : p.Valid r j) (ready : prepare r = .ok j)
    (mem : x ∈ activeRows r j)
    (hit : p.retained t table f r x.file = some xs) :
    p.currentMember t x.file ∧ xs.val = words table f r p.keep x.file := by
  unfold retained at hit
  split at hit
  · rename_i bound
    obtain ⟨d,key,count,rfl⟩ := read_iff.mp hit
    obtain ⟨_,_,b,member,address,eq,found⟩ := located key
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    change d.count = (words table f r p.keep i).length at eq
    have length := (active ready mem).2
    have atFile : i = x.file := by
      apply valid.distinct x mem i inside address
      rw [eq,size] at count
      have same := congrArg UScalar.val count
      rwa [Keys.host_index (valid.fits i inside),Keys.host_index length] at same
    subst i
    refine ⟨⟨bound,inside,address⟩,?_⟩
    have fit : (words table f r p.keep x.file).length ≤ Std.Usize.max := by rw [size]; exact length
    rw [stored,found,slice,Slice.from_val]
    exact List.take_of_length_le fit
  · contradiction

theorem Valid.available (valid : p.Valid r j) (ready : prepare r = .ok j)
    (mem : x ∈ activeRows r j) :
    (∃ xs, p.retained t table f r x.file = some xs) ↔ p.currentMember t x.file := by
  constructor
  · rintro ⟨xs,hit⟩
    exact (valid.hit ready mem hit).1
  · rintro ⟨bound,member,addr⟩
    have nonempty : words table f r p.keep x.file ≠ [] := by
      have pos := (List.getElem?_eq_some_iff.mp (active ready mem).1).choose
      intro h
      have nil := size table f r p.keep x.file
      rw [h,List.length_nil] at nil
      omega
    let b : Block := ⟨p.published x.file,words table f r p.keep x.file⟩
    have inside : b ∈ p.blocks table f r := List.mem_map.mpr ⟨_,member,rfl⟩
    obtain ⟨d,hit⟩ := found inside nonempty
    obtain ⟨positive,_,c,hc,eq,count,_⟩ := located hit
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have same : i = x.file := by
      apply valid.occupied i hi x.file member eq
      · rw [count] at positive
        exact (size table f r p.keep i) ▸ positive
      · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp (active ready mem).1).choose
    subst i
    rw [retained,ite_eq_left bound,← addr]
    refine ⟨_,read_iff.mpr ⟨d,hit,?_,rfl⟩⟩
    rw [count]
    exact congrArg Keys.hostIndex (size table f r p.keep x.file)

theorem Valid.slot (valid : p.Valid r j) (ready : prepare r = .ok j)
    (fit : t.Fits) (built : t.Built table) (mem : x ∈ activeRows r j)
    (hit : p.retained t table f r x.file = some xs) :
    ∃ bits, xs.val[x.index]? = some bits ∧
      (bits = 0#usize ↔ p.keep x.file x.index = false ∨ t.result (f.route x.spelling.bytes) = none) ∧
      (bits.val/4 = 0 ∨ bits.val/4 = (t.candidate (f.route x.spelling.bytes)).val) := by
  rw [(valid.hit ready mem hit).2]
  exact cached fit built f p.keep ready mem

theorem Valid.retains (valid : p.Valid r j) (ready : prepare r = .ok j)
    (fit : t.Fits) (built : t.Built table) (f : Hashes) :
    t.Retains f (p.retained t table f r) r j := by
  intro x mem xs hit
  obtain ⟨bits,atRow,_,value⟩ := valid.slot ready fit built mem hit
  exact ⟨bits,atRow,value⟩

end Publication
end LinkReference.Archive.Cache
