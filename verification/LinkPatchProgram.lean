import LinkPatchWindows
import RelrElf
import RelrByteStore

/-! Decode the validated in-place plan captured before mutation. An
empty protected list represents an ordinary store, including a gap
copy, slack fill or relocation fixup. Keep operation order for rewrites
that intentionally supersede part of an earlier resize. -/
namespace LinkPatch
open Relr Relr.Store Relr.Elf

structure Copy where
  base : Nat
  input : List Nat
  windows : List Window

def Copy.writes (c : Copy) := copies c.base c.input 0 c.windows

def Copy.ready (n : Nat) (c : Copy) :=
  decide (c.base + c.input.length ≤ n) && valid c.input.length 0 c.windows

def readPlan (b : ByteArray) (size : Nat) : Except String (List Copy) := do
  if b.size < 16 || number b 0 8 != size then throw "incorrect patch extent"
  let count := number b 8 8
  if 16+count*24 > b.size then throw "oversized operation count"
  let mut cursor := 16
  let mut ops := []
  for _ in [:count] do
    if cursor + 24 > b.size then throw "missing patch operation"
    let atByte := number b cursor 8
    let len := number b (cursor+8) 8
    let protectedCount := number b (cursor+16) 8
    cursor := cursor+24
    if cursor+len+protectedCount*16 > b.size || atByte+len > size then
      throw "invalid patch operation"
    let input := read (bytes b) cursor len
    cursor := cursor+len
    let mut windows := []
    for _ in [:protectedCount] do
      windows := Window.mk (number b cursor 8) (number b (cursor+8) 8) :: windows
      cursor := cursor+16
    ops := Copy.mk atByte input windows.reverse :: ops
  if cursor != b.size then throw "trailing patch data"
  return ops.reverse

def program (b : ByteArray) (size : Nat) : Except String (List Write) := do
  let ops ← readPlan b size
  if ops.all (Copy.ready size) then return ops.flatMap Copy.writes
  throw "invalid protected windows"

theorem program_exact {b : ByteArray} {n : Nat} {ws : List Write}
    (ok : program b n = .ok ws) :
    ∃ ops, readPlan b n = .ok ops ∧ ws = ops.flatMap Copy.writes ∧
      (∀ w ∈ ws, stop w ≤ n) ∧
      ∀ c ∈ ops, ∀ (previous : File) (i : Nat) (_ : i < c.input.length),
        queue previous c.writes (c.base+i) =
          if protectedAt c.windows i then previous (c.base+i) else c.input[i] := by
  unfold program at ok
  cases parsed : readPlan b n with
  | error => simp [parsed,Bind.bind,Except.bind] at ok
  | ok ops =>
    simp only [parsed,Bind.bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · rename_i checked
      cases ok
      have ready (c : Copy) (mem : c ∈ ops) :=
        (Bool.and_eq_true _ _).mp (List.all_eq_true.mp checked c mem)
      refine ⟨ops,rfl,rfl,?_,?_⟩
      · intro w m
        obtain ⟨c,h,k⟩ := List.mem_flatMap.mp m
        exact Nat.le_trans (ranges c.base c.input (ready c h).2 k).2 (of_decide_eq_true (ready c h).1)
      intro c m previous i bound
      simpa only [Copy.writes,Nat.not_lt_zero,false_or] using
        byte previous c.base c.input (ready c m).2 i bound
    · contradiction

/-- For every decoded operation which has the last say at a byte, a
protected interval retains the pre-operation value. Otherwise the
publication must contain the new input byte. Earlier operations can
overlap it, e.g. a fixup after a resized copy. -/
theorem execute {old out data : ByteArray} {ws : List Write}
    (plan : program data old.size = .ok ws) (ok : ByteStore.batch old ws = some out)
    {pre post : List Copy} {c : Copy}
    (step : readPlan data old.size = .ok (pre ++ c :: post))
    {i : Nat} (bound : i < c.input.length)
    (last : ∀ w ∈ post.flatMap Copy.writes, c.base+i < w.offset ∨ stop w ≤ c.base+i) :
    bytes out (c.base+i) =
      if protectedAt c.windows i then queue (bytes old) (pre.flatMap Copy.writes) (c.base+i)
      else c.input[i] := by
  obtain ⟨ops,h,rfl,_,fromInput⟩ := program_exact plan
  rw [step] at h
  cases h
  rw [(ByteStore.batchExact _ _ _ ok).2,List.flatMap_append,List.flatMap_cons,
    queue_append,queue_append,frame _ _ _ last]
  exact fromInput c (by simp) _ i bound

end LinkPatch
