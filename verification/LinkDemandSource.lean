import LinkDemandCompare

/-! Start with two lists of object files, the previous ELF and a cache
header. The current ELF is neither an argument nor an oracle for repair. -/
namespace LinkDemand.Elf
open LinkObjects LinkPlan LinkLayout Relr.Elf

private theorem digit (b : Nat) (bs : List Nat) :
    key (b :: bs).reverse = key bs.reverse * 257 + b + 1 := by
  simp [key,List.foldl_append]

private theorem spelled {xs ys : List Nat}
    (hx : ∀ b ∈ xs, b < 256) (hy : ∀ b ∈ ys, b < 256)
    (h : key xs.reverse = key ys.reverse) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [digit] at h; change 0 = _ at h; omega
  | cons x xs ih =>
    rw [digit] at h
    cases ys with
    | nil => change _ = 0 at h; omega
    | cons y ys =>
      rw [digit] at h
      rw [List.forall_mem_cons] at hx hy
      have same : x = y := by omega
      rw [same,ih hx.2 hy.2 (by omega)]

/-- The key used for exact comparison is injective on all byte strings,
even when every fingerprint and every index hash collides. -/
theorem spelling_eq {xs ys : List Nat}
    (hx : ∀ b ∈ xs, b < 256) (hy : ∀ b ∈ ys, b < 256) :
    key xs = key ys ↔ xs = ys := by
  refine ⟨fun h => List.reverse_inj.mp (spelled ?_ ?_ ?_),congrArg key⟩
  · simpa using hx
  · simpa using hy
  · simpa using h

/-- Only the incremental mode and SIZE bit of an admitted cache header
are used here. The cache's freshness and ownership have separate proofs. -/
def cacheFlag (b : ByteArray) : Option Bool := do
  guard (b.size ≥ 248 && (b.extract 0 8).data == "BALDHCF\x00".toUTF8.data &&
    number b 8 4 == 152 && bytes b 101 != 0)
  return Mir.readFlag (bytes b Mir.sizeByte)

structure Generation where
  files : List ByteArray
  layout : Layout
  jumps : List Jump

structure Request where
  before : Generation
  after : Generation
  old : ByteArray
  cache : ByteArray
  length : Nat
  lld : Bool
  index : LinkReaders.Index
  env : LinkAdoption.Env
  start : LinkAdoption.Objects
  rounds : List LinkAdoption.Round
  definitions : List Definition

def Request.evidence (r : Request) (rows : List (Nat × Nat)) : Evidence :=
  ⟨r.index,r.env,r.start,r.rounds,r.definitions,previous rows⟩

def Request.prior (r : Request) (a : Snapshot) : Image :=
  ⟨r.old.size,a.fields,bytes r.old⟩

def Generation.plan (g : Generation) (lld : Bool) (len : Nat) (x : Decoded) :=
  build x g.layout lld len g.jumps

/-- All successful old size lookups come from the prior ELF. Check the
predecessor against its own objects and use the cache's actual flag. -/
def run (r : Request) : Option Image := do
  let flag ← cacheFlag r.cache
  let rows ← (globals r.old).toOption
  let x ← (decode r.before.files).toOption
  let a ← r.before.plan r.lld r.old.size x
  let y ← (decode r.after.files).toOption
  let b ← r.after.plan r.lld r.length y
  if Valid (r.prior a) ∧ (a.sizes = [] ∨ flag = true) then
    execute a b flag (r.evidence rows) (r.prior a)
  else none

/-- The two placements and the planner inputs are supplied. No old
reader list, previous size oracle or current relocation bytes are. -/
theorem run_correct {r : Request} {i : Image} (ok : run r = some i) :
    ∃ flag rows x a y b,
      cacheFlag r.cache = some flag ∧ (globals r.old).toOption = some rows ∧
      (decode r.before.files).toOption = some x ∧ r.before.plan r.lld r.old.size x = some a ∧
      (decode r.after.files).toOption = some y ∧ r.after.plan r.lld r.length y = some b ∧
      History a flag (r.prior a) ∧ execute a b flag (r.evidence rows) (r.prior a) = some i ∧
      Tracks b flag ∧
      (∃ clean, fresh b.length b.fields = some clean ∧
        ∀ f ∈ b.fields, Relr.Store.read i.bytes f.file f.width =
          Relr.Store.read clean.bytes f.file f.width) ∧
      (∀ l len c, build y l r.lld len [] = some c →
        Separated y r.after.layout → Separated y l → Allowed c.length c.fields →
        ∃ clean, fresh c.length c.fields = some clean ∧ Equivalent y b c i clean) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨flag,bit,rows,old,x,before,a,first,y,after,b,last,h⟩ := ok
  split at h
  · rename_i checked
    have initial : History a flag (r.prior a) := by
      apply from_prior
      refine ⟨checked.1,rfl,?_,?_⟩
      · unfold Generation.plan build at first
        split at first
        · cases first; rfl
        · contradiction
      · intro s m
        exact checked.2.resolve_left (by intro nil; simp [nil] at m)
    obtain ⟨tracked,freshImage⟩ := no_stale initial h
    exact ⟨flag,rows,x,a,y,b,bit,old,before,first,after,last,initial,h,tracked,freshImage,
      fun _ _ _ made => different_layouts initial h last made⟩
  · contradiction

end LinkDemand.Elf
