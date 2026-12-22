import LinkArchiveImage

/-! A retained word is the nonzero ordinal from the table lookup,
including its provider flags. Skip a row by clearing it. This covers
the unrenamed member path with any subset of cached names. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkReference.Batch
namespace LinkReference.Archive.Cache
set_option maxHeartbeats 3600000

abbrev Keep := Nat → Nat → Bool

def rawWord : Option EntryRef → Std.Usize
  | none => 0#usize
  | some e => raw e.ordinal

def resolve (table : LazyTable) (q : Route) (keep : Bool) : Result Std.Usize := do
  if keep then
    let e ← LazyTable.impl.entry table q.hash q.stamp.confirm q.len
    ok (rawWord e)
  else ok 0#usize

def capture (table : LazyTable) (q : Route) (keep : Bool) : Std.Usize :=
  match (resolve table q keep).match with
  | .ok word => word
  | _ => 0#usize

def words (table : LazyTable) (f : Hashes) (r : Request) (keep : Keep) (idx : Nat) :=
  (indexRows idx (inputNames r idx)).map fun x =>
    capture table (f.route x.spelling.bytes) (keep x.file x.index)

variable {t : Catalog} {table : LazyTable} {r : Request} {j : Job} {x : InputRow}

theorem niche (answer : Option EntryRef) :
    rawWord answer = 0#usize ↔ answer = none := by
  cases answer with
  | none => simp [rawWord]
  | some e =>
    have nz : (raw e.ordinal).val ≠ 0 := e.ordinal.inner.property
    have ne : raw e.ordinal ≠ 0#usize := fun eq => nz (by rw [eq]; rfl)
    simp [rawWord,ne]

theorem resolved (fit : t.Fits) (built : t.Built table) (q : Route) (keep : Bool) :
    resolve table q keep = ok (capture table q keep) ∧
      (capture table q keep).val / 4 = (if keep then (t.candidate q).val else 0) ∧
      (capture table q keep = 0#usize ↔ keep = false ∨ t.result q = none) := by
  cases keep with
  | false => simp [capture,resolve]
  | true =>
    obtain ⟨shard,hit,_⟩ := built.stores _ q.small
    have place : table.shards.val[(index table.shard_mask q.hash).val]? = some shard := by
      rw [built.mask,partitioned]
      exact hit
    obtain ⟨b,filter,_⟩ := may_contain built.bits q.hash
    have run := entry place filter q.stamp.confirm q.len
    let selected := if b then (shard.candidates q.stamp.confirm).find?
      (matchesName q.stamp.confirm q.len) else none
    have call : LazyTable.impl.entry table q.hash q.stamp.confirm q.len =
        ok (selected.map handle) := by cases b <;> simpa [selected] using run
    have eq : t.result q = selected.map number := by
      have both := (fit.read built q).symm.trans (extracted selected call)
      simpa using both
    simp only [capture,resolve,ite_true,call,bind_ok,Catalog.candidate,eq]
    refine ⟨rfl,?_,?_⟩
    · cases selected with
      | none => simp [rawWord]
      | some e => simp [rawWord,handle,number,Keys.saved_value]
    · simp [niche]

theorem size (table : LazyTable) (f : Hashes) (r : Request) (keep : Keep) (idx : Nat) :
    (words table f r keep idx).length = (inputNames r idx).length := by
  simp [words,indexRows]

theorem active (ready : prepare r = .ok j) (mem : x ∈ activeRows r j) :
    (inputNames r x.file)[x.index]? = some x.spelling ∧
      (inputNames r x.file).length ≤ Std.Usize.max := by
  obtain ⟨o,live,row⟩ := List.mem_flatMap.mp mem
  have bound := suffix_fits ready live
  cases x with
  | mk file index spelling =>
    cases slot : o.fileSlot with
    | none => simp [rowsOf,slot] at row
    | some idx =>
      simp only [rowsOf,slot] at row bound
      obtain ⟨⟨a,i⟩,h,eq⟩ := List.mem_map.mp row
      cases eq
      refine ⟨List.mk_mem_zipIdx_iff_getElem?.mp h,?_⟩
      simp only [indexRows,List.length_map,List.length_zipIdx] at bound
      rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> dsimp <;> omega

theorem cached (fit : t.Fits) (built : t.Built table) (f : Hashes) (keep : Keep)
    (ready : prepare r = .ok j) (mem : x ∈ activeRows r j) :
    ∃ bits, (words table f r keep x.file)[x.index]? = some bits ∧
      (bits = 0#usize ↔ keep x.file x.index = false ∨ t.result (f.route x.spelling.bytes) = none) ∧
      (bits.val/4 = 0 ∨ bits.val/4 = (t.candidate (f.route x.spelling.bytes)).val) := by
  have hit := (active ready mem).1
  refine ⟨capture table (f.route x.spelling.bytes) (keep x.file x.index),?_,(resolved fit built _ _).2.2,?_⟩
  · simp [words,indexRows,List.getElem?_zipIdx,hit]
  · rw [(resolved fit built _ _).2.1]
    split <;> simp

end LinkReference.Archive.Cache
