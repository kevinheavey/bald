import RelrRustEmitMir
import RelrRustSettle

/-!
The MIR writer is interpreted as a log of checked slice copies. The
observable effect of that log is exactly one write at the section offset.
-/
namespace Relr.RustEmit
open Store Mir History Refinement Convergence

/-- Byte-exact admission, including rejection of partial final slots,
a one-byte-short output and wraparound of the end address. -/
theorem admission (w : Nat) (hw : w = 4 ∨ w = 8) (o bytes count limit : Nat)
    (bound : limit < 2^64) :
    Mir.checked o bytes w count limit =
      if bytes % w = 0 ∧ count ≤ bytes / w ∧ o + bytes ≤ limit
      then some ⟨o,w,count,bytes / w⟩ else none := by
  have ne : w ≠ 0 := by omega
  simp only [Mir.checked, ite_eq_right ne, add?]
  by_cases d : o + bytes ≤ limit
  · have lt : o + bytes < 2^64 := by omega
    by_cases le : count ≤ bytes / w
    · simp [d, lt, le, Nat.not_lt.mpr le, Nat.not_lt.mpr d]
    · simp [d, le, Nat.lt_of_not_le le]
  · by_cases lt : o + bytes < 2^64 <;> simp [d, lt, Nat.lt_of_not_le d]

private theorem octetSize (w x : Nat) : (octets w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ k ih => simp [octets, ih]

private theorem takeSize (w : Nat) (hw : w = 4 ∨ w = 8) (x : Nat) :
    takeBytes (octets 8 x) w = some (octets w x) := by rcases hw with rfl | rfl <;> rfl

def padded (xs : List Nat) (slots : Nat) := xs ++ List.replicate (slots - xs.length) 1

private theorem issue_ok (w : Nat) (hw : w = 4 ∨ w = 8) (o atByte i x n : Nat)
    (xs : List Nat) (hx : (padded xs n)[i]? = some x) :
    issue ⟨o,w,xs.length,n⟩ (atByte, atByte+w) i xs = some ⟨atByte, octets w x⟩ := by
  unfold padded at hx
  by_cases test : i < xs.length
  · rw [List.getElem?_append_left test] at hx
    have get : wordAt xs i = some x := by rw [wordAt, ite_eq_left test, hx]
    simp [issue, test, get, takeSize w hw, copyBytes, octetSize] <;> omega
  · rw [List.getElem?_append_right (Nat.le_of_not_lt test), List.getElem?_replicate] at hx
    split at hx
    · cases hx
      simp [issue, test, takeSize w hw, copyBytes, octetSize] <;> omega
    · contradiction

private theorem step_ok (w : Nat) (hw : w = 4 ∨ w = 8) (o i x n limit : Nat)
    (xs : List Nat) (acc : List Write) (hx : (padded xs n)[i]? = some x)
    (hi : i < n) (room : o + w*n ≤ limit) (bound : limit < 2^64) :
    Mir.step ⟨o,w,xs.length,n⟩ limit xs n i acc =
      some (.again (i+1) (⟨o+i*w, octets w x⟩ :: acc)) := by
  have sz : o+i*w+w ≤ limit := by rcases hw with rfl | rfl <;> omega
  have inc : i+1 < 2^64 := by rcases hw with rfl | rfl <;> omega
  have target : slot limit (Mir.range ⟨o,w,xs.length,n⟩ i) = some (o+i*w, o+i*w+w) := by
    simp [slot, Mir.range, slice, Nat.mod_eq_of_lt (show i*w < 2^64 by omega),
      Nat.mod_eq_of_lt (show o+i*w < 2^64 by omega),
      Nat.mod_eq_of_lt (show o+i*w+w < 2^64 by omega), sz]
  simp [Mir.step, hi, target, issue_ok w hw o (o+i*w) i x n xs hx, Nat.mod_eq_of_lt inc]

private theorem pieces_cons (w : Nat) (hw : w = 4 ∨ w = 8) (o x : Nat) (xs : List Nat) :
    pieces w o (serialize w false (x :: xs)) =
      ⟨o, octets w x⟩ :: pieces w (o+w) (serialize w false xs) := by
  have width := octetSize w x
  have pos : 0 < w := by omega
  have ne : serialize w false (x :: xs) ≠ [] := by
    intro h
    have a := congrArg List.length h
    simp [byteSize, Nat.mul_succ] at a
    omega
  rw [pieces, ite_eq_right (mt List.isEmpty_iff.mp ne)]
  cases xs with
  | nil =>
    rw [ite_eq_left (Or.inr (by simp [byteSize]))]
    simp [serialize, order, pieces]
  | cons y ys =>
    have big : w < (serialize w false (x::y::ys)).length := by
      simp [byteSize, Nat.mul_succ]
      omega
    rw [ite_eq_right (by omega), serialize, order, ite_eq_right (by decide), List.take_left' width, List.drop_left' width]

/-- One traversal iteration per remaining word, including padding. No
partial byte slice, arithmetic wrap, invalid read or exhausted fuel. -/
theorem traversal (w : Nat) (hw : w = 4 ∨ w = 8) (o n limit : Nat) (xs : List Nat)
    (room : o + w*n ≤ limit) (bound : limit < 2^64)
    (i : Nat) (acc : List Write) (rest : List Nat) (len : i + rest.length = n)
    (drop : (padded xs n).drop i = rest) :
    loop ⟨o,w,xs.length,n⟩ limit xs (rest.length+1) n i acc =
      some (acc.reverse ++ pieces w (o+i*w) (serialize w false rest)) := by
  induction rest generalizing i acc with
  | nil =>
    have stop : ¬i < n := by simp at len; omega
    simp [loop, Mir.step, stop, serialize, pieces]
  | cons x ys ih =>
    have hx : (padded xs n)[i]? = some x := by rw [← List.head?_drop, drop]; rfl
    have tail : (padded xs n).drop (i+1) = ys := by
      rw [← List.drop_drop, drop, List.drop_succ_cons, List.drop_zero]
    simp only [List.length_cons] at len
    have next := ih (i+1) (⟨o+i*w, octets w x⟩ :: acc) (by omega) tail
    rw [loop, step_ok w hw o i x n limit xs acc hx (by omega) room bound]
    simpa only [List.length_cons, pieces_cons w hw, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.succ_mul, Nat.add_assoc] using next

theorem exact_write (w : Nat) (hw : w = 4 ∨ w = 8) (o n limit : Nat) (xs : List Nat)
    (room : o + w*n ≤ limit) (bound : limit < 2^64) (fits : xs.length ≤ n) :
    Mir.write ⟨o,w,xs.length,n⟩ limit xs =
      some (pieces w o (serialize w false (padded xs n))) := by
  have len : (padded xs n).length = n := by simp [padded, Nat.add_sub_of_le fits]
  have h := traversal w hw o n limit xs room bound 0 [] (padded xs n) (by omega) (by simp)
  simpa only [len, Mir.write, Nat.zero_mul, Nat.add_zero, List.reverse_nil, List.nil_append] using h

/-- The concrete wrapper short-circuits absent and NOBITS sections.
For a real section, no payload or a malformed reservation fails before
a copy. These cases remain distinct from an empty but present table. -/
theorem wrapper (w : Nat) (hw : w = 4 ∨ w = 8) (o bytes limit : Nat)
    (bound : limit < 2^64) (xs : List Nat) :
    writeRelr w limit none (some xs) = some [] ∧
    writeRelr w limit (some (true,o,bytes)) (some xs) = some [] ∧
    writeRelr w limit (some (false,o,bytes)) none = none ∧
    writeRelr w limit (some (false,o,bytes)) (some xs) =
      if bytes % w = 0 ∧ xs.length ≤ bytes / w ∧ o + bytes ≤ limit
      then some (pieces w o (serialize w false (padded xs (bytes/w)))) else none := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [writeRelr, Bool.false_eq_true, ite_false, admission w hw o bytes xs.length limit bound]
  by_cases ok : bytes % w = 0 ∧ xs.length ≤ bytes / w ∧ o + bytes ≤ limit
  · rw [ite_eq_left ok, ite_eq_left ok]
    have room : o + w * (bytes / w) ≤ limit :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le bytes w) o) ok.2.2
    exact exact_write w hw o _ limit xs room bound ok.2.1
  · rw [ite_eq_right ok, ite_eq_right ok]

/-- Each physical byte receives the very same ordered events as a single
copy of the wire representation. The statement covers offsets before and
after the table too. -/
theorem physical (w : Nat) (hw : w = 4 ∨ w = 8) (o n limit : Nat) (xs : List Nat)
    (room : o + w*n ≤ limit) (bound : limit < 2^64) (fits : xs.length ≤ n) (f : File) :
    let data := serialize w false (padded xs n)
    ∃ log, writeRelr w limit (some (false,o,w*n)) (some xs) = some log ∧
      (∀ p, events p log = events p [⟨o,data⟩]) ∧
      commit limit f log = (applyWrite f ⟨o,data⟩, true) ∧
      read (queue f log) o (w*n) = data := by
  let data := serialize w false (padded xs n)
  let log := pieces w o data
  have width : 0 < w := by omega
  have len : data.length = w*n := by
    simp [data, byteSize, padded, Nat.add_sub_of_le fits]
  have same : queue f log = applyWrite f ⟨o,data⟩ := by
    change queue f (pieces w o data) = queue f [⟨o,data⟩]
    funext p
    rw [last_byte, last_byte, pieces_events]
  refine ⟨log, ?_, fun p => pieces_events p w o data, ?_, ?_⟩
  · rw [(wrapper w hw o (w*n) limit bound xs).2.2.2]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ width, fits, room, log, data]
  · rw [commit_ok f (pieces_bound w o limit data (by omega)), same]
  · rw [same]
    exact len ▸ read_write f ⟨o,data⟩

private theorem selected_le (w : Nat) (hw : w = 4 ∨ w = 8) (slots cap : Nat)
    (ps : List Placement) (valid : ∀ p ∈ ps, Valid w cap p)
    {n : Nat} {p : Placement} (won : winner w slots ps = some (n,p)) :
    n ≤ max slots cap := by
  induction ps generalizing slots with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.forall_mem_cons] at valid
    rw [winner] at won
    split at won
    · cases won
      exact Nat.le_max_left _ _
    · have le := ih _ valid.2 won
      have bound := bounded w hw q valid.1
      omega

/-- Execute the extracted encoder and settler for each attempted layout.
Read the image back from the resulting writer log. The actual number of
retries, selected words, exact bytes and all loader visits follow from
the source placements. This path ends before any big-endian byte swap. -/
theorem settled_loader (sort : RustSettle.Sorter) (hs : RustEncode.Sorts sort)
    (w : Nat) (hw : w = 4 ∨ w = 8) (slots cap : Nat) (small : cap < 2^60)
    (ps : List Placement) (valid : ∀ p ∈ ps, RustSettle.ValidInput w cap p)
    (budget : cap - slots + (ps.filter (fun p => !p.otherFit)).length < ps.length)
    (o limit : Nat) (bound : limit < 2^64) (room : o + w * max slots cap ≤ limit) (f : File) :
    ∃ n p data log,
      winner w slots ps = some (n,p) ∧ p ∈ ps ∧ p.otherFit ∧
      RustSettle.run sort w (w*slots) ps = some (reports w slots ps, some (w*n,p,data)) ∧
      writeRelr w limit (some (false,o,w*n)) (some data) = some log ∧
      let table := read (queue f log) o (w*n)
      commit limit f log = (applyWrite f ⟨o,table⟩, true) ∧
      (∀ p, events p log = events p [⟨o,table⟩]) ∧
      (∀ bias, loader w bias (wireCodec w false) ⟨table,p.words⟩ =
        freshLoader w bias (freshInitial p.sites p.words)) ∧
      ∀ q, (readWire w false table).count q = if q ∈ p.sites then 1 else 0 := by
  have all := fun p h => (valid p h).1
  have start : w * slots < 2^64 := by rcases hw with rfl | rfl <;> omega
  obtain ⟨n,p,won,mem,other,fit,actual⟩ :=
    RustSettle.converges sort hs w hw slots cap small start ps valid budget
  have le := selected_le w hw slots cap ps all won
  have target := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left w le) o) room
  obtain ⟨log,out,ev,committed,reopened⟩ :=
    physical w hw o n limit (canonicalEncoder w p.sites) target bound fit f
  let prior := empty p.words
  obtain ⟨n',p',won',_,_,_,_,_,loaded,counts⟩ :=
    Convergence.settled_loader w hw false prior cap slots ps all budget
  rw [won] at won'
  cases won'
  rw [execution w hw false prior cap slots ps all, won] at loaded counts
  refine ⟨n,p,_,log,won,mem,other,actual,out,?_⟩
  dsimp only
  rw [reopened]
  exact ⟨committed, ev, loaded, counts⟩

/-- The composed observation includes exhausted and undersized runs.
It calls writeRelr only after the extracted settler returns a payload. -/
def publish (sort : RustSettle.Sorter) (w slots : Nat) (ps : List Placement)
    (o limit : Nat) (f : File) : Option (List Status × File) := do
  let (statuses, result) ← RustSettle.run sort w (w*slots) ps
  match result with
  | none => return (statuses, f)
  | some (bytes, _, payload) =>
    let log ← writeRelr w limit (some (false,o,bytes)) (some payload)
    return (statuses, queue f log)

/-- No pass budget and no lower bound on the output reservation.
Layout exhaustion keeps the initial file. An undersized output fails
the byte check. Otherwise exactly the winner's padded table is written. -/
theorem publication (sort : RustSettle.Sorter) (hs : RustEncode.Sorts sort)
    (w : Nat) (hw : w = 4 ∨ w = 8) (slots cap : Nat) (small : cap < 2^60)
    (ps : List Placement) (valid : ∀ p ∈ ps, RustSettle.ValidInput w cap p)
    (o limit : Nat) (bound : limit < 2^64) (hint : w*slots < 2^64) (f : File) :
    publish sort w slots ps o limit f =
      match winner w slots ps with
      | none => some (reports w slots ps, f)
      | some (n,p) =>
        if o + w*n ≤ limit then
          let data := Relr.emit w false (canonical p.sites) (n - size w p)
          some (reports w slots ps, applyWrite f ⟨o, data⟩)
        else none := by
  unfold publish
  rw [RustSettle.history sort hs w hw slots cap small hint ps valid]
  cases won : winner w slots ps with
  | none => rfl
  | some result =>
    obtain ⟨n,p⟩ := result
    have all := fun p h => (valid p h).1
    obtain ⟨_,_,fit,_⟩ := winner_valid w cap slots ps all won
    by_cases room : o + w*n ≤ limit
    · obtain ⟨log,out,ev,_,_⟩ :=
        physical w hw o n limit (canonicalEncoder w p.sites) room bound fit f
      let data := Relr.emit w false (canonical p.sites) (n - size w p)
      have effects : queue f log = applyWrite f ⟨o, data⟩ := by
        change queue f log = queue f [⟨o, data⟩]
        funext q
        rw [last_byte, last_byte, ev]
        rfl
      simp [RustSettle.forecast, room, out, effects, data]
    · have fail : writeRelr w limit (some (false,o,w*n)) (some (canonicalEncoder w p.sites)) = none := by
        rw [(wrapper w hw o (w*n) limit bound _).2.2.2, ite_eq_right (fun h => room h.2.2)]
      simp [RustSettle.forecast, room, fail]

end Relr.RustEmit
