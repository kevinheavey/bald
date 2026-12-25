import RecordAfter

/-! **The relocation records in the cache after a patch.** A write puts all of a section's new records in place, or some words of them. Either way it is a piece of the new ones. -/
open Aeneas Aeneas.Std Result
namespace RecordPieces
open CacheImage CacheFields CacheWrites CacheBytes PatchSnapshots FieldRepairs
set_option linter.unusedSimpArgs false

/-- Where the records of each section begin, if they are kept. -/
def spots : Nat → List (Option Bytes) → List (Option Nat)
  | _, [] => []
  | p, none :: l => none :: spots p l
  | p, some x :: l => some p :: spots (up (p + x.length)) l

/-- Section `k` keeps the records `x` at `o`. -/
def Kept (p : Nat) (l : List (Option Bytes)) (k o : Nat) (x : Bytes) : Prop := (spots p l)[k]? = some (some o) ∧ l[k]? = some (some x)

/-- The write is a piece of a section's records. -/
def Piece (p : Nat) (l : List (Option Bytes)) (w : Write) : Prop :=
  ∃ k o x, Kept p l k o x ∧ o ≤ w.1 ∧ w.1 + w.2.length ≤ o + x.length ∧ w.2 = part x (w.1 - o) w.2.length

theorem Kept.low : ∀ {l : List (Option Bytes)} {p k o x}, Kept p l k o x → p ≤ o ∧ o + x.length ≤ finish p l
  | [], _, _, _, _, h => by simp [Kept,spots] at h
  | none :: l, p, 0, _, _, h => by simp [Kept,spots] at h
  | none :: l, p, k+1, _, _, h => Kept.low (l := l) (p := p) (k := k) (by simpa [Kept,spots] using h)
  | some y :: l, p, 0, o, x, h => by
    obtain ⟨rfl,rfl⟩ : p = o ∧ y = x := by simpa [Kept,spots] using h
    have := finish_le l (up (p + y.length)); have := up_le (p + y.length)
    simp only [finish]; omega
  | some y :: l, p, k+1, o, x, h => by
    have := Kept.low (l := l) (p := up (p + y.length)) (k := k) (o := o) (x := x) (by simpa [Kept,spots] using h)
    have := up_le (p + y.length)
    simp only [finish]; omega

/-- The records of a section end before those of a later one. -/
theorem Kept.before : ∀ {l : List (Option Bytes)} {p j k o q x y}, Kept p l j o x → Kept p l k q y → j < k → o + x.length ≤ q
  | [], _, _, _, _, _, _, _, h, _, _ => by simp [Kept,spots] at h
  | none :: l, p, 0, _, _, _, _, _, h, _, _ => by simp [Kept,spots] at h
  | _ :: _, _, _, 0, _, _, _, _, _, _, lt => by omega
  | none :: l, p, j+1, k+1, _, _, _, _, h, g, lt => Kept.before (l := l) (p := p) (j := j) (k := k) (by simpa [Kept,spots] using h) (by simpa [Kept,spots] using g) (by omega)
  | some z :: l, p, 0, k+1, o, q, x, y, h, g, _ => by
    obtain ⟨rfl,rfl⟩ : p = o ∧ z = x := by simpa [Kept,spots] using h
    have := (Kept.low (l := l) (p := up (p + z.length)) (k := k) (o := q) (x := y) (by simpa [Kept,spots] using g)).1
    have := up_le (p + z.length); omega
  | some z :: l, p, j+1, k+1, _, _, _, _, h, g, lt =>
    Kept.before (l := l) (p := up (p + z.length)) (j := j) (k := k) (by simpa [Kept,spots] using h) (by simpa [Kept,spots] using g) (by omega)

/-- A byte of a piece that is in the records of section `k` is one of theirs. -/
theorem Piece.byte {p l w k o x i} (h : Piece p l w) (kept : Kept p l k o x) (a : w.1 ≤ i) (b : i < w.1 + w.2.length) (c : o ≤ i) (d : i < o + x.length) :
    w.2[i - w.1]? = x[i - o]? := by
  obtain ⟨j,q,y,kept',e,f,is⟩ := h
  have : j = k := by
    rcases Nat.lt_trichotomy j k with lt | e | lt
    · have := kept'.before kept lt; omega
    · exact e
    · have := kept.before kept' lt; omega
  subst this
  obtain rfl : q = o := by have := kept'.1.symm.trans kept.1; simpa using this
  obtain rfl : y = x := by have := kept'.2.symm.trans kept.2; simpa using this
  rw [is,part,Stub.field,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop]
  congr 1; omega

/-- Pieces never disagree. -/
theorem pieces_agree {p l a b} (x : Piece p l a) (y : Piece p l b) : Agree a b := by
  intro i a1 a2 b1 b2
  obtain ⟨k,o,z,kept,lo,hi,_⟩ := id x
  rw [x.byte kept a1 a2 (by omega) (by omega),y.byte kept b1 b2 (by omega) (by omega)]

private theorem saved_all {d : Bytes} : ∀ {l : List (Option Bytes)} {p : Nat}, (∀ k o x, Kept p l k o x → At d o x) ↔ Saved d p l
  | [], p => by simp [Saved,Kept,spots]
  | none :: l, p => by
    rw [Saved,← saved_all (l := l) (p := p)]
    exact ⟨fun h k o x g => h (k+1) o x (by simpa [Kept,spots] using g),fun h k o x g => by
      cases k with
      | zero => simp [Kept,spots] at g
      | succ k => exact h k o x (by simpa [Kept,spots] using g)⟩
  | some y :: l, p => by
    rw [Saved,← saved_all (l := l) (p := up (p + y.length))]
    refine ⟨fun h => ⟨h 0 p y (by simp [Kept,spots]),fun k o x g => h (k+1) o x (by simpa [Kept,spots] using g)⟩,fun h k o x g => ?_⟩
    cases k with
    | zero => obtain ⟨rfl,rfl⟩ : p = o ∧ y = x := by simpa [Kept,spots] using g
              exact h.1
    | succ k => exact h.2 k o x (by simpa [Kept,spots] using g)

/-- The same sections keep records, of the same lengths. -/
def Sized (old new : List (Option Bytes)) : Prop := old.map (Option.map List.length) = new.map (Option.map List.length)

private theorem spots_same : ∀ {old new : List (Option Bytes)} {p : Nat}, Sized old new → spots p old = spots p new
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Sized] at h
  | _ :: _, [], _, h => by simp [Sized] at h
  | none :: a, none :: b, p, h => by simp only [spots]; rw [spots_same (by simpa [Sized] using h)]
  | none :: a, some y :: b, _, h => by simp [Sized] at h
  | some x :: a, none :: b, _, h => by simp [Sized] at h
  | some x :: a, some y :: b, p, h => by
    simp only [Sized,List.map_cons,Option.map_some,List.cons.injEq,Option.some.injEq] at h
    simp only [spots,h.1]; rw [spots_same h.2]

/-- **The new relocation records are in the cache** if every write that reaches them is a piece of them, and every byte that changed is written. -/
theorem records_renewed {old new : List (Option Bytes)} {p : Nat} {d : Bytes} {ws : List Write} (sound : Sound ws d.length) (saved : Saved d p old) (sized : Sized old new)
    (pieces : ∀ w ∈ ws, Piece p new w ∨ w.1 + w.2.length ≤ p)
    (each : ∀ k o x y j, Kept p old k o x → Kept p new k o y → x[j]? ≠ y[j]? → Touched ws (o + j)) : Saved (written d ws) p new := by
  refine saved_all.mp fun k o y kept => ?_
  have len := congrArg (·[k]?) sized
  simp only [List.getElem?_map,kept.2,Option.map_some] at len
  obtain ⟨x,at_,same⟩ : ∃ x, old[k]? = some (some x) ∧ x.length = y.length := by
    cases h : old[k]? with
    | none => simp [h] at len
    | some r => cases r with
      | none => simp [h] at len
      | some x => exact ⟨x,rfl,by simpa [h] using len⟩
  have was : Kept p old k o x := ⟨by rw [spots_same sized]; exact kept.1,at_⟩
  refine piece_renewed sound (saved_all.mpr saved k o x was) same (fun w m i a b c e => ?_) fun j _ ne => each k o x y j was kept ne
  rcases pieces w m with h | h
  · exact h.byte kept a b c e
  · have := kept.low.1; omega

theorem sized_finish : ∀ {old new : List (Option Bytes)} {p : Nat}, Sized old new → finish p old = finish p new
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Sized] at h
  | _ :: _, [], _, h => by simp [Sized] at h
  | none :: a, none :: b, p, h => by simp only [finish]; exact sized_finish (by simpa [Sized] using h)
  | none :: a, some y :: b, _, h => by simp [Sized] at h
  | some x :: a, none :: b, _, h => by simp [Sized] at h
  | some x :: a, some y :: b, p, h => by
    simp only [Sized,List.map_cons,Option.map_some,List.cons.injEq,Option.some.injEq] at h
    simp only [finish,h.1]; exact sized_finish h.2

open PatchPlan PatchSaved PatchTables RecordRepairs RecordAfter bald_input_cache_fingerprint
variable {σ : Type} [Foreign σ] [Calls σ]
open RecordValues (Values Renews Puts)

/-- **After a patch, the reader finds the new values and the new relocation records.** `kept_` are the new records, section by section. As `record_after`, but the writes behind
the tables are pieces of these. -/
theorem whole_record_after {i : Input σ} {p : PatchBlobPlan (σ := σ)} (made : PatchBlobPlan.new i = ok (some p)) (native : i.fingerprint.arch ≠ .Riscv64)
    (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) {d e : Slice Std.U8} (holds : Holds i p.header d.val) {n : Tables} {new : Values} {ws : List Write}
    {kept_ : List (Option Bytes)} (alike : Alike (tablesOf i) n) (agrees : Agrees (placesOf (tablesOf i)) new (valuesOf n)) (sized : Sized (recordsKept i) kept_)
    (renews : Renews (placesOf (tablesOf i)) (valuesOf (tablesOf i)) new 0 ws) (puts : ∀ w ∈ ws, Puts (placesOf (tablesOf i)) new 0 w ∨ Piece (recordsAt i) kept_ w)
    (each : ∀ k o x y j, Kept (recordsAt i) (recordsKept i) k o x → Kept (recordsAt i) kept_ k o y → x[j]? ≠ y[j]? → Touched ws (o + j))
    (after : e.val = written d.val ws) :
    ∃ v, decode_patch_blob (σ := σ) e = ok (some v) ∧ View p.header n v ∧ Saved v.blob.val (recordsAt i) kept_ := by
  classical
  let r := ws.filter fun w => decide (Piece (recordsAt i) kept_ w)
  have pieces : ∀ w ∈ r, Piece (recordsAt i) kept_ w := fun w m => by simpa using (List.mem_filter.mp m).2
  have ends : ∀ w ∈ r, recordsAt i ≤ w.1 ∧ w.1 + w.2.length ≤ proofsAt i := fun w m => by
    obtain ⟨k,o,x,kept,lo,hi,_⟩ := pieces w m
    have := kept.low
    rw [← sized_finish sized] at this
    change _ ∧ _ ≤ finish _ _; omega
  have order_ := (PatchBack.tables_end i).2
  have behind : Behind (tablesOf i) r := ⟨fun w m => by have := (ends w m).1; omega,fun a ma b mb => pieces_agree (pieces a ma) (pieces b mb)⟩
  have puts' : ∀ w ∈ ws, Puts (placesOf (tablesOf i)) new 0 w ∨ w ∈ r := fun w m => (puts w m).imp id fun h => List.mem_filter.mpr ⟨m,by simpa using h⟩
  obtain ⟨v,run,view,blob⟩ := record_after made native inside holds alike agrees behind (fun w m => (ends w m).2) renews puts' after
  obtain ⟨_,plan⟩ := PatchPlan.planned made
  have f := PatchBack.fits plan.heads inside
  obtain ⟨_,fields⟩ := rows alike ⟨f.sizes,f.hashes,f.windows⟩ agrees renews puts'
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := order (tablesOf i)
  have up_ : recordsAt i ≤ proofsAt i := finish_le _ _
  have sides : ∀ w ∈ ws, Piece (recordsAt i) kept_ w ∨ w.1 + w.2.length ≤ recordsAt i := fun w m => by
    rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,_⟩
    case inr.inr.inr.inr => exact .inl (pieces w hb)
    all_goals (right; simp only [le32_length,le64_length]; omega)
  have room : ∀ w ∈ ws, w.1 + w.2.length ≤ d.val.length := fun w m => by
    have l := holds.length
    rcases sides w m with h | h
    · have := (ends w (List.mem_filter.mpr ⟨m,by simpa using h⟩)).2; omega
    · omega
  refine ⟨v,run,view,?_⟩
  rw [blob,after]
  refine PatchBack.saved_take _ _ (by rw [← sized_finish sized]; exact Nat.le_refl _) ?_
  exact records_renewed (agree alike behind fields room) holds.records sized sides each

#print axioms pieces_agree
#print axioms records_renewed
#print axioms whole_record_after
end RecordPieces
