import LinkByteScan
import RelrStore
import RelrElf

/-! Reconstruct each pre-store queue from the replacement writer. The
base image is the previous public file resized to the new length. No readback
data supply the write values or boundaries. -/
namespace LinkStores
open Relr.Store Relr.Elf

def Checked (size : Nat) (initial output : File) (ws : List Write) :=
  (∀ w ∈ ws, stop w ≤ size) ∧
  ∀ w ∈ ws, read output w.offset w.bytes.length =
    read (queue initial ws) w.offset w.bytes.length

instance (size initial output ws) : Decidable (Checked size initial output ws) := by
  unfold Checked
  infer_instance

/-- A checked queue cannot take the partial failure exit. Both the
again writer's original order and any valid split schedule agree with
the published file on every touched byte. -/
theorem consistent {size initial output ws} (ok : Checked size initial output ws)
    (order : List Nat) (perm : order.Perm (List.range (putAll ws).length))
    (sorted : Sorted (putAll ws) order) (stride : Nat) (pieces : List Write)
    (parallel : pieces.Perm (fast (putAll ws) order stride)) :
    let result := queue initial ws
    store size initial ws = (result,true) ∧
    store size initial (pieces ++ serial (putAll ws) order) = (result,true) ∧
    ∀ w ∈ ws, read result w.offset w.bytes.length = read output w.offset w.bytes.length := by
  intro result
  have fit : ∀ w ∈ putAll ws, stop w ≤ size := by
    intro w hw
    exact ok.1 w (List.mem_filter.mp hw).1
  refine ⟨(store_success _ _ _).mpr ok.1,?_,fun w m => (ok.2 w m).symm⟩
  rw [store_scheduled size initial _ _ perm sorted stride pieces parallel fit,
    commit_ok initial fit,putAll_queue]

def touched (ws : List Write) (n : Nat) : Bool :=
  ws.any (fun w => decide (w.offset ≤ n ∧ n < stop w))

abbrev follows (initial output : File) (ws : List Write) := LinkByteScan.scan initial output (touched ws)

theorem scanBytes_eq (initial output : ByteArray) (ws : List Write) :
    LinkByteScan.scanBytes initial output (touched ws) = follows (bytes initial) (bytes output) ws output.size := rfl

theorem outside {size initial output ws} (ok : follows initial output ws size)
    {i} (hi : i < size) (away : ∀ w ∈ ws, i < w.offset ∨ stop w ≤ i) :
    output i = initial i := by
  induction size with
  | zero => omega
  | succ n ih =>
    rw [follows, LinkByteScan.scan] at ok
    split at ok
    · rename_i pass
      by_cases e : i = n
      · subst i
        rcases Bool.or_eq_true _ _ |>.mp pass with same | touched
        · exact eq_of_beq same
        obtain ⟨w,m,hit⟩ := List.any_eq_true.mp touched
        have := of_decide_eq_true hit
        have := away w m
        omega
      · exact ih ok (by omega)
    · contradiction

/-- No output comparison is restricted to named sections or changed
fields. This includes the rest of every segment, padding and dead space. -/
theorem entire {size initial output ws} (ok : Checked size initial output ws)
    (kept : follows initial output ws size) (i : Nat) (hi : i < size) :
    queue initial ws i = output i := by
  by_cases written : ∃ w ∈ ws, w.offset ≤ i ∧ i < stop w
  · obtain ⟨w,m,lo,lt⟩ := written
    unfold stop at lt
    have index : i-w.offset < w.bytes.length := by omega
    have same := ok.2 w m
    have a := read_at output w.offset w.bytes.length (i-w.offset) (by simpa)
    have b := read_at (queue initial ws) w.offset w.bytes.length (i-w.offset) (by simpa)
    have pos : w.offset + (i-w.offset) = i := by omega
    rw [pos] at a b
    have eq := congrArg (fun xs => xs[i-w.offset]?) same
    simp only [List.getElem?_eq_getElem (show i-w.offset < (read output w.offset w.bytes.length).length by simpa),
      List.getElem?_eq_getElem (show i-w.offset < (read (queue initial ws) w.offset w.bytes.length).length by simpa),
      a,b,Option.some.injEq] at eq
    exact eq.symm
  · have away : ∀ w ∈ ws, i < w.offset ∨ stop w ≤ i := by
      intro w hw
      have nope : ¬ (w.offset ≤ i ∧ i < stop w) := fun h => written ⟨w,hw,h⟩
      omega
    rw [frame initial ws i away, outside kept hi away]

/-- End-to-end readback for any admitted execution order. The byte
comparison includes locations for which the queue contains no request. -/
theorem complete {size initial output ws} (ok : Checked size initial output ws)
    (kept : follows initial output ws size)
    (order : List Nat) (perm : order.Perm (List.range (putAll ws).length))
    (sorted : Sorted (putAll ws) order) (stride : Nat) (pieces : List Write)
    (parallel : pieces.Perm (fast (putAll ws) order stride)) :
    let result := store size initial (pieces ++ serial (putAll ws) order)
    result.2 = true ∧ store size initial ws = result ∧ ∀ i < size, result.1 i = output i := by
  obtain ⟨serialOk,splitOk,_⟩ := consistent ok order perm sorted stride pieces parallel
  dsimp only
  rw [serialOk,splitOk]
  exact ⟨rfl,rfl,entire ok kept⟩

def decode (data : ByteArray) (size : Nat) : Except String (List Write) := do
  if data.size < 24 || number data 0 8 > 1 || number data 8 8 != size then
    throw "wrong mapped extent"
  let count := number data 16 8
  if count*16 + 24 > data.size then throw "oversized queue"
  let mut pos := 24
  let mut ws := []
  for _ in [:count] do
    let off := number data pos 8
    let len := number data (pos+8) 8
    pos := pos+16
    if pos+len > data.size || off+len > size then throw "invalid write"
    ws := Write.mk off (read (bytes data) pos len) :: ws
    pos := pos+len
  if pos != data.size then throw "trailing write"
  return ws.reverse

def run : IO Unit := do
  let stdin ← IO.getStdin
  let mut count := 0
  let mut writes := 0
  let mut total := 0
  let mut again := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [dir,path,prior] := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected mapped output")
    let root := System.FilePath.mk dir
    let data ← IO.FS.readBinFile (root / "obs-stores-queue")
    let initial ← IO.FS.readBinFile prior
    let output ← IO.FS.readBinFile path
    let ws ← IO.ofExcept (decode data output.size)
    unless LinkByteScan.scanBytes initial output (touched ws) &&
        decide (Checked output.size (bytes initial) (bytes output) ws) do
      throw (IO.userError s!"mapped store mismatch on {path}")
    if let some w := ws.find? (fun w => !w.bytes.isEmpty) then
      let bad := output.set! w.offset (output.get! w.offset ^^^ 1)
      if decide (Checked output.size (bytes initial) (bytes bad) ws) then
        throw (IO.userError "accepted changed write destination")
      let escaped := {w with offset := output.size}
      if decide (Checked output.size (bytes initial) (bytes output) (escaped::ws)) then
        throw (IO.userError "accepted out-of-range write")
    count := count+1
    again := again+number data 0 8
    writes := writes+ws.length
    total := ws.foldl (fun n w => n + w.bytes.length) total
  unless count > 0 && writes > 0 do throw (IO.userError "no mapped stores")
  IO.println s!"Matched {count} real mapped queues ({again} repeated), {writes} writes and {total} bytes."

end LinkStores

def main : IO Unit := LinkStores.run
