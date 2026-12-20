import RelrComparison
import RelrEndToEnd

/-!
Structural soundness of the executable ELF reader. The range
iterator theorem exposes the indices visited by the actual reader.
Their specifications use physical byte offsets and lists in file order.
-/
namespace Relr.Elf.Metadata

open Mapping Mixed

/-- Reason about the reader's for-loops without unfolding a private
iterator or materializing an index list in the reader. -/
theorem scanRange {α : Type} (n : Nat) (init : α)
    (step : Nat → α → Except String (ForInStep α)) :
    forIn [:n] init step = forIn (List.range' 0 n) init step := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

private theorem passed {β : Type} {cond : Bool} {msg : String}
    {k : Unit → Except String β} {y : β}
    (h : (need cond msg >>= k) = .ok y) : cond ∧ k () = .ok y := by
  cases cond
  · cases h
  · exact ⟨rfl,h⟩

private theorem bound {α β : Type} {p : Except String α}
    {k : α → Except String β} {y : β}
    (h : (p >>= k) = .ok y) : ∃ a, p = .ok a ∧ k a = .ok y := by
  cases p with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

/-- Complete non-null rows in physical order, followed by a complete
terminator. The count is the available space, including ignored rows. -/
inductive Rows (b : ByteArray) (w : Nat) : Nat → Nat → Tags → Prop
  | stop {o n : Nat} (null : number b o w = 0) : Rows b w o (n+1) []
  | next {o n : Nat} {xs : Tags} (live : number b o w ≠ 0)
      (unique : number b o w ∉ xs.map Prod.fst)
      (rest : Rows b w (o+2*w) n xs) :
      Rows b w o (n+1) ((number b o w, number b (o+w) w) :: xs)

private abbrev Acc := Option Tags × Tags

private def nextRow (b : ByteArray) (w start i : Nat) (a : Acc) :
    Except String (ForInStep Acc) :=
  let off := start + 2*w*i
  let key := number b off w
  if key == 0 then .ok (.done ⟨some a.2.reverse, a.2⟩)
  else do
    need (!a.2.any (fun t : Nat × Nat => t.1 == key)) "duplicate dynamic tag"
    return .yield ⟨none, (key, number b (off+w) w) :: a.2⟩

private theorem scan_tags (b : ByteArray) (w start fuel i : Nat) (a : Tags)
    (out : Tags) (last : Tags)
    (h : forIn (List.range' i fuel) ⟨none, a⟩ (nextRow b w start) =
      .ok ⟨some out, last⟩) :
    ∃ xs, Rows b w (start+2*w*i) fuel xs ∧ out = a.reverse ++ xs ∧
      ∀ k ∈ a.map Prod.fst, k ∉ xs.map Prod.fst := by
  induction fuel generalizing i a with
  | zero =>
    rw [List.range'_zero, List.forIn_nil] at h
    cases h
  | succ fuel ih =>
    rw [List.range'_succ, List.forIn_cons] at h
    obtain ⟨r, step, done⟩ := bound h
    unfold nextRow at step
    dsimp only at step
    split at step
    · rename_i null
      cases step
      change Except.ok (Prod.mk _ _) = Except.ok (Prod.mk _ _) at done
      cases done
      exact ⟨[], .stop (eq_of_beq null), by simp, by simp⟩
    · rename_i live
      obtain ⟨fresh, yielded⟩ := passed step
      cases yielded
      obtain ⟨xs, rows, same, sep⟩ := ih (i+1) _ done
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at rows
      simp only [List.map_cons, List.forall_mem_cons] at sep
      refine ⟨_, .next (fun e => live (beq_iff_eq.mpr e)) sep.1 rows, ?_, ?_⟩
      · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using same
      · intro k hk
        rw [List.map_cons, List.mem_cons]
        refine fun bad => bad.elim (fun eq => ?_) (sep.2 k hk)
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
        have yes : a.any (fun t => t.1 == number b (start + 2*w*i) w) := List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr eq⟩
        simp [yes] at fresh

theorem tags_read {b : ByteArray} {w : Nat} {s : Segment} {ts : Tags}
    (ok : tags b w s = .ok ts) :
    s.filesz % (2*w) = 0 ∧ s.offset + s.filesz ≤ b.size ∧
    Rows b w s.offset (s.filesz / (2*w)) ts := by
  unfold tags at ok
  obtain ⟨size, run⟩ := passed ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at size
  obtain ⟨⟨result, last⟩, loop, done⟩ := bound run
  rw [scanRange] at loop
  cases result with
  | none => cases done
  | some xs =>
    change Except.ok xs = Except.ok ts at done
    cases done
    obtain ⟨ys, rows, same, _⟩ := scan_tags b w s.offset (s.filesz / (2*w)) 0 [] ts last loop
    simp at rows same
    exact ⟨size.1,size.2,same.symm ▸ rows⟩


def stride (w : Nat) := if w == 4 then 8 else 24
def atRow (t : Table) (w i : Nat) := t.offset + i * stride w

def action (b : ByteArray) (w : Nat) (t : Table) (i : Nat) : Action :=
  let p := atRow t w i
  ⟨number b p w, if w == 4 then none else some (number b (p+2*w) w)⟩

def actionsAt (b : ByteArray) (w : Nat) (t : Table) :=
  (List.range (t.size / stride w)).map (action b w t)

private def nextAction (b : ByteArray) (w : Nat) (t : Table) (i : Nat) (a : List Action) :
    Except String (ForInStep (List Action)) := do
  need (number b (atRow t w i+w) w == 8) "unsupported residual relocation"
  return .yield (action b w t i :: a)

private theorem scan_ops (b : ByteArray) (w : Nat) (t : Table) (fuel i n : Nat)
    (a out : List Action) (room : i + fuel = n)
    (h : forIn (List.range' i fuel) a (nextAction b w t) = .ok out) :
    out.reverse = a.reverse ++ (List.range' i fuel).map (action b w t) ∧
    ∀ j, i ≤ j → j < n → number b (atRow t w j + w) w = 8 := by
  induction fuel generalizing i a with
  | zero =>
    rw [List.range'_zero, List.forIn_nil] at h
    cases h
    exact ⟨by simp, by intros; omega⟩
  | succ fuel ih =>
    rw [List.range'_succ, List.forIn_cons] at h
    obtain ⟨r, step, done⟩ := bound h
    obtain ⟨typ, yield⟩ := passed step
    cases yield
    obtain ⟨same, checked⟩ := ih (i+1) _ (by omega) done
    constructor
    · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.range'_succ,
        List.map_cons] using same
    · intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact eq_of_beq typ
      · exact checked j lt hi

theorem unpacked_read {b : ByteArray} {w : Nat} {t : Table} {ops : List Action}
    (h : unpacked b w t = .ok ops) :
    ops = actionsAt b w t ∧
    ∀ i < t.size / stride w, number b (atRow t w i+w) w = 8 := by
  obtain ⟨out, loop, done⟩ := bound h
  rw [scanRange] at loop
  change Except.ok out.reverse = Except.ok ops at done
  cases done
  obtain ⟨same, typ⟩ := scan_ops b w t (t.size / stride w) 0 _ [] out (Nat.zero_add _) loop
  exact ⟨by simpa [actionsAt, List.range_eq_range'] using same, fun i => typ i (by omega)⟩

def TableSpec (b : ByteArray) (ss : List Segment) (ts : Tags) (addr size ent unit : Nat) :
    Option Table → Prop
  | none => ts.lookup addr = none ∧ ts.lookup size = none ∧ ts.lookup ent = none
  | some t => ts.lookup addr = some t.address ∧ ts.lookup size = some t.size ∧
    ts.lookup ent = some unit ∧ t.size % unit = 0 ∧
    mapRange ss b.size t.address t.size = some t.offset ∧ t.offset + t.size ≤ b.size

theorem table_read {b : ByteArray} {ss : List Segment} {ts : Tags}
    {addr size ent unit : Nat} {t : Option Table}
    (h : table b ss ts addr size ent unit = .ok t) :
    TableSpec b ss ts addr size ent unit t := by
  unfold table at h
  split at h
  · cases h
    exact ⟨by assumption, by assumption, by assumption⟩
  · obtain ⟨good, got⟩ := passed h
    simp only [Bool.and_eq_true, beq_iff_eq] at good
    split at got
    · rename_i off mapped
      cases got
      rw [← good.1]
      exact ⟨by assumption, by assumption, by assumption, good.1.symm ▸ good.2,
        mapped, (mapRange_sound mapped).2⟩
    · cases got
  · cases h


def ehSize (w : Nat) := if w == 4 then 52 else 64
def phSize (w : Nat) := if w == 4 then 32 else 56
def start (b : ByteArray) (w : Nat) := number b (24+w) w
def count (b : ByteArray) (w : Nat) := number b (ehSize w - 8) 2

def headers (b : ByteArray) (w : Nat) :=
  (List.range (count b w)).map fun i => header b w (start b w + i * phSize w)

def otherSpec (b : ByteArray) (w : Nat) (ss : List Segment) (ts : Tags) (t : Option Table) :=
  if w == 4 then TableSpec b ss ts 17 18 19 8 t
  else TableSpec b ss ts 7 8 9 24 t

def residual (b : ByteArray) (w : Nat) (t : Option Table) :=
  (t.map (actionsAt b w)).getD []

def relrActions (b : ByteArray) (e : Parsed) :=
  (readWire e.width false (payload b e.relr)).map fun p => Action.mk p none

structure Sound (b : ByteArray) (e : Parsed) (ts : Tags) : Prop where
  width : e.width = 4 ∨ e.width = 8
  ident : number b 0 4 = 0x464c457f ∧ number b 5 2 = 0x0101
  machine : number b 4 1 = e.width / 4 ∧ number b 16 2 = 3 ∧
    number b 18 2 = (if e.width == 4 then 3 else 62) ∧ number b 20 4 = 1
  eh : ehSize e.width ≤ b.size ∧ number b (ehSize e.width - 12) 2 = ehSize e.width
  ph : number b (ehSize e.width - 10) 2 = phSize e.width ∧
    ehSize e.width ≤ start b e.width ∧ count b e.width < 65535 ∧
    start b e.width + count b e.width * phSize e.width ≤ b.size
  exactHeaders : e.segments = headers b e.width
  ok : layoutOk e.segments b.size
  dynamic : e.segments.filter (fun s => s.kind == 2) = [e.dynamic]
  mapped : mapRange e.segments b.size e.dynamic.vaddr e.dynamic.filesz = some e.dynamic.offset
  room : e.dynamic.filesz % (2*e.width) = 0 ∧ e.dynamic.offset + e.dynamic.filesz ≤ b.size
  rows : Rows b e.width e.dynamic.offset (e.dynamic.filesz / (2*e.width)) ts
  packed : TableSpec b e.segments ts 36 35 37 e.width e.relr
  other : otherSpec b e.width e.segments ts e.other
  operations : e.ops = relrActions b e ++ residual b e.width e.other
  relative : ∀ t, e.other = some t → ∀ i < t.size / stride e.width,
    number b (atRow t e.width i + e.width) e.width = 8
  prefixCount : (ts.lookup (if e.width == 4 then 0x6ffffffa else 0x6ffffff9)).getD 0 ≤
    (residual b e.width e.other).length

private theorem branches {α β : Type} {c : Bool} {x y : Except String α}
    {k : α → Except String β} {o : β}
    (ok : (if c then x >>= k else y >>= k) = .ok o) :
    ∃ z, (if c then x else y) = .ok z ∧ k z = .ok o := by
  cases c <;> exact bound ok

private theorem rest_bound {b : ByteArray} {w : Nat} {o : Option Table}
    {k : List Action → Except String Parsed} {e : Parsed}
    (ok : (match o with
      | none => pure [] >>= k
      | some t => unpacked b w t >>= k) = .ok e) :
    k (residual b w o) = .ok e ∧
      ∀ t, o = some t → ∀ i < t.size / stride w, number b (atRow t w i + w) w = 8 := by
  cases o with
  | none => exact ⟨ok, by simp⟩
  | some t =>
    obtain ⟨out, acc, fin⟩ := bound ok
    obtain ⟨rfl, typ⟩ := unpacked_read acc
    exact ⟨fin, fun u h => by cases h; exact typ⟩

private theorem other_read {b : ByteArray} {w : Nat} {ss : List Segment} {ts : Tags}
    {o : Option Table}
    (h : (if w == 4 then table b ss ts 17 18 19 8 else table b ss ts 7 8 9 24) = .ok o) :
    otherSpec b w ss ts o := by
  unfold otherSpec
  split at h
  · rw [ite_eq_left (by assumption)]
    exact table_read h
  · rw [ite_eq_right (by assumption)]
    exact table_read h

set_option maxHeartbeats 250000 in
theorem parse_sound {b : ByteArray} {e : Parsed} (ok : parse b = .ok e) :
    ∃ ts, Sound b e ts := by
  unfold parse at ok
  obtain ⟨dirs, ok, rest⟩ := bound ok
  unfold directory at ok
  obtain ⟨id, h⟩ := passed ok
  obtain ⟨head, h⟩ := passed h
  obtain ⟨ph, h⟩ := passed h
  obtain ⟨layout, h⟩ := passed h
  split at h
  case _ =>
    rename_i dyn dynEq
    obtain ⟨mapped, h⟩ := passed h
    obtain ⟨ts, got, h⟩ := bound h
    cases h
    obtain ⟨packed, pt, h⟩ := bound rest
    obtain ⟨other, ot, h⟩ := branches h
    obtain ⟨_, h⟩ := passed h
    obtain ⟨h, typed⟩ := rest_bound h
    obtain ⟨counted, h⟩ := passed h
    obtain ⟨units, fits, scan⟩ := tags_read got
    cases h
    simp only [Bool.and_eq_true] at id head ph
    refine ⟨ts, ?_, ⟨eq_of_beq id.1.2,eq_of_beq id.2⟩,
      ⟨eq_of_beq head.1.1.1.1.1, eq_of_beq head.1.1.1.1.2,
        eq_of_beq head.1.1.1.2, eq_of_beq head.1.1.2⟩,
      ⟨of_decide_eq_true head.1.2, eq_of_beq head.2⟩,
      ⟨eq_of_beq ph.1.1.1, of_decide_eq_true ph.1.1.2,
        of_decide_eq_true ph.1.2, of_decide_eq_true ph.2⟩,
      rfl,layout,dynEq,eq_of_beq mapped,⟨units,fits⟩,scan,table_read pt,?_,rfl,typed,
      of_decide_eq_true counted⟩
    · change (if number b 4 1 == 1 then 4 else 8) = 4 ∨ (if number b 4 1 == 1 then 4 else 8) = 8
      split <;> simp
    · exact other_read ot
  case _ => cases h

private theorem run_rows {b : ByteArray} {w o n : Nat} {xs : Tags}
    (rows : Rows b w o n xs) (start i : Nat) (atRow : o = start + 2*w*i)
    (acc : Tags)
    (distinct : ∀ k ∈ acc.map Prod.fst, k ∉ xs.map Prod.fst) :
    ∃ last, forIn (List.range' i n) ⟨none,acc⟩ (nextRow b w start) =
      .ok ⟨some (acc.reverse ++ xs),last⟩ := by
  induction rows generalizing i acc with
  | @stop o n null =>
    rw [List.range'_succ, List.forIn_cons]
    have step : nextRow b w start i ⟨none,acc⟩ =
        .ok (.done ⟨some acc.reverse,acc⟩) := by
      simp [nextRow,← atRow,null]
    rw [step,List.append_nil]
    exact ⟨acc,rfl⟩
  | @next o n xs live unique _ ih =>
    have no : ¬acc.any (fun t => t.1 == number b o w) := by
      intro h
      obtain ⟨p,hp,k⟩ := List.any_eq_true.mp h
      exact distinct (number b o w) (List.mem_map.mpr ⟨p,hp,eq_of_beq k⟩)
        (List.mem_cons.mpr (.inl rfl))
    let row := (number b o w, number b (o+w) w)
    have sep : ∀ k ∈ (row::acc).map Prod.fst, k ∉ xs.map Prod.fst := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | mem
      · exact unique
      · exact fun here => distinct k mem (List.mem_cons.mpr (.inr here))
    have step : nextRow b w start i ⟨none,acc⟩ = .ok (.yield ⟨none,row::acc⟩) := by
      unfold nextRow
      simp only [← atRow]
      rw [ite_eq_right (fun h => live (eq_of_beq h))]
      have fresh : acc.any (fun t => t.1 == number b o w) = false := by exact Bool.eq_false_iff.mpr no
      rw [fresh]
      rfl
    rw [List.range'_succ, List.forIn_cons, step]
    have shifted : o+2*w = start+2*w*(i+1) := by rw [atRow,Nat.mul_add,Nat.mul_one, Nat.add_assoc]
    obtain ⟨last,done⟩ := ih (i+1) shifted _ sep
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at done
    exact ⟨last,done⟩

/-- Sufficiency of the physical row predicate for the executable dynamic
scan. Values may have changed since an earlier successful scan. -/
theorem Rows.tags_exact {b : ByteArray} {w : Nat} {s : Segment} {ts : Tags}
    (rows : Rows b w s.offset (s.filesz / (2*w)) ts)
    (whole : s.filesz % (2*w) = 0) (fits : s.offset + s.filesz ≤ b.size) :
    tags b w s = .ok ts := by
  obtain ⟨last,done⟩ := run_rows rows s.offset 0 (by simp) [] (by simp)
  have size : (s.filesz % (2*w) == 0 && decide (s.offset+s.filesz ≤ b.size)) = true :=
    by simp [whole,fits]
  unfold tags
  rw [size]
  simp only [List.reverse_nil,List.nil_append] at done
  change (forIn [:(s.filesz / (2*w))] ⟨none, []⟩ (nextRow b w s.offset)).bind _ = _
  rw [scanRange, done]
  rfl

theorem Rows.new_values {b c : ByteArray} {w o n : Nat} {ts : Tags}
    (rows : Rows b w o n ts)
    (same : ∀ i < n, number c (o+2*w*i) w = number b (o+2*w*i) w) :
    ∃ ys, Rows c w o n ys ∧ ys.map Prod.fst = ts.map Prod.fst := by
  induction rows with
  | @stop off len null =>
    have head := same 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at head
    exact ⟨[], .stop (head.trans null),rfl⟩
  | @next off len xs live unique _ ih =>
    have head := same 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at head
    obtain ⟨ys,valid,keys⟩ := ih (by
      intro i hi
      have h := same (i+1) (by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2*w*i),← Nat.add_assoc] at h
      exact h)
    refine ⟨_,.next (head ▸ live) (by rw [keys,head];exact unique) valid,?_⟩
    simp only [List.map_cons,keys,head]

end Relr.Elf.Metadata
