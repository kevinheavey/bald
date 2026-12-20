import RelrRowPublish

/-! X129–X132. Compare two runs after an arbitrary edit history. Only
the packed loader observation is compared, never the residual RELA order. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode Reader Replay History

theorem lastEdit (start : Snapshot) (past : List Request) (e : Request)
    (ready : Replay.Ready start) (admissible : Admissible start (past ++ [e])) :
    let earlier := Replay.forecast start past
    Replay.run start (past ++ [e]) =
      ok (earlier.1 ++ [predictOne earlier.2 e], nextImage earlier.2 e) ∧
    Admissible earlier.2 [e] := by
  rw [(replayEdits start _ ready admissible).1]
  clear ready
  induction past generalizing start with
  | nil => exact ⟨rfl, admissible⟩
  | cons head tail ih =>
    have h := ih (Replay.advance start (predictOne start head)) admissible.2.2.2
    dsimp only [List.cons_append, Replay.forecast] at h ⊢
    exact ⟨congrArg (fun p => Result.ok (predictOne start head :: p.1, p.2))
      (Result.ok_injective h.1), h.2⟩

/-- A committed bitmap can have an unrepresentable next cursor. The
next attempt reopens those bytes and retains the prior snapshot. -/
theorem refusedHistory (start : Snapshot) (past : List Request) (e : Request)
    (ready : Replay.Ready start) (admissible : Admissible start (past ++ [e]))
    (msg : String) (bad : expectedTable
      (imageFromBytes (Replay.forecast start past).2.input) = .malformed msg) :
    let earlier := Replay.forecast start past
    ¬accepted (predictOne earlier.2 e) ∧
    Replay.run start (past ++ [e]) = ok (earlier.1 ++ [predictOne earlier.2 e], earlier.2) := by
  obtain ⟨declined, same⟩ := unreadable _ e msg bad
  have actual := (lastEdit start past e ready admissible).1
  rw [same] at actual
  exact ⟨declined, actual⟩

def collision (loc : Locate) (k : Std.U32) (q : Nat) (a b : Rela) (post : List Rela) :=
  hits loc k q a ∧ hits loc k q b ∧
    a.addend.bv.toNat ≠ b.addend.bv.toNat ∧ untouched loc k q post

private theorem compareWords (b : Snapshot) (e : Request) (t : Tags) (xs : List Nat)
    (read : expectedTable (imageFromBytes b.input) = .found t xs)
    (q pos bias x : Nat)
    (a c : Rela) (pre post : List Rela) (rs : Slice Rela)
    (left : e.rows.val = pre ++ a :: c :: post) (right : rs.val = pre ++ c :: a :: post)
    (l r : Snapshot)
    (ltab : tableBytes l = data (inputs b e xs)) (rtab : tableBytes r = data (inputs b e xs))
    (lx : field l.input pos 8 = staged b e q x)
    (rx : field r.input pos 8 = staged b { e with rows := rs } q x) :
    (loaded l q pos bias ≠ loaded r q pos bias ↔ collision (locations b) e.kind q a c post) ∧
    (loaded l q pos bias ≠ loaded r q pos bias →
      (readWire 8 false (tableBytes l)).count q = 1 ∧
      (modulus 8 - loaded r q pos bias + loaded l q pos bias) % modulus 8 =
        (modulus 8 - a.addend.bv.toNat + c.addend.bv.toNat) % modulus 8) := by
  have see := visits _ _ _ read e (locations b) q bias
  have h := exchanged (locations b) e.kind q x a c pre post
  have changeAt :
      (field l.input pos 8 ≠ field r.input pos 8 ↔ collision (locations b) e.kind q a c post) ∧
      (field l.input pos 8 ≠ field r.input pos 8 →
        field l.input pos 8 = c.addend.bv.toNat ∧ field r.input pos 8 = a.addend.bv.toNat) := by
    rw [lx, rx]
    simpa only [staged, left, right, collision] using h
  unfold loaded
  rw [ltab, rtab, inputs, (see (fun _ => field l.input pos 8)).2,
    (see (fun _ => field r.input pos 8)).2, (see (fun _ => x)).1]
  by_cases different : field l.input pos 8 ≠ field r.input pos 8
  · have coll := changeAt.1.mp different
    have live : q ∈ (inputs b e xs).map UScalar.val := by
      rw [inputs, List.map_append, List.mem_append]
      exact .inr ((member ..).mpr ⟨a, by simp [left], coll.1⟩)
    obtain ⟨lval, rval⟩ := changeAt.2 different
    have lc : field l.input pos 8 < modulus 8 := fieldBound _ _ _
    have rc : field r.input pos 8 < modulus 8 := fieldBound _ _ _
    obtain ⟨neq, diff⟩ := cancelBias _ _ bias lc rc different
    rw [lval, rval] at diff neq
    simp only [show q ∈ (kept e xs ++ placed (locations b) e.kind e.rows.val).map UScalar.val
      from live, ite_true, lval, rval]
    exact ⟨iff_of_true neq coll, fun _ => ⟨trivial, diff⟩⟩
  · have no := mt changeAt.1.mpr different
    have same : field l.input pos 8 = field r.input pos 8 := Classical.byContradiction different
    simp [same, no]

/-- The earlier reports and both final reports are from the extracted
reader and editor. On refusal both runs restore the entire old snapshot.
On success only a surviving collision changes the loaded word. -/
theorem exchangeHistory (start : Snapshot) (past : List Request) (e : Request)
    (rs : Slice Rela) (a c : Rela) (pre post : List Rela)
    (left : e.rows.val = pre ++ a :: c :: post) (right : rs.val = pre ++ c :: a :: post)
    (ready : Replay.Ready start) (al : Admissible start (past ++ [e]))
    (ar : Admissible start (past ++ [{ e with rows := rs }]))
    (b : Snapshot) (cut : (Replay.forecast start past).2 = b)
    (t : Tags) (xs : List Nat) (read : expectedTable (imageFromBytes b.input) = .found t xs)
    (q pos bias x : Nat) (watch : Watch b e t xs q pos x) :
    let e' := { e with rows := rs }
    let reports := (Replay.forecast start past).1
    let l := nextImage b e
    let r := nextImage b e'
    Replay.run start (past ++ [e]) = ok (reports ++ [predictOne b e], l) ∧
    Replay.run start (past ++ [e']) = ok (reports ++ [predictOne b e'], r) ∧
    (accepted (predictOne b e) ↔ canPublish b e xs) ∧
    (accepted (predictOne b e') ↔ canPublish b e xs) ∧
    (¬canPublish b e xs → l = b ∧ r = b) ∧
    tableBytes l = tableBytes r ∧
    (loaded l q pos bias ≠ loaded r q pos bias ↔
      canPublish b e xs ∧ collision (locations b) e.kind q a c post) ∧
    (loaded l q pos bias ≠ loaded r q pos bias →
      (readWire 8 false (tableBytes l)).count q = 1 ∧
      (modulus 8 - loaded r q pos bias + loaded l q pos bias) % modulus 8 =
        (modulus 8 - a.addend.bv.toNat + c.addend.bv.toNat) % modulus 8) := by
  let e' := { e with rows := rs }
  have hl := lastEdit start past e ready al
  have hr := lastEdit start past e' ready ar
  dsimp only at hl hr ⊢
  rw [cut] at hl hr
  have perm : e.rows.val.Perm rs.val := by
    rw [left, right]
    exact (List.Perm.swap c a post).append_left pre
  obtain ⟨_, mapped, _, _, same⟩ :=
    samePlan (locations b) e.kind q (kept e xs) _ _ perm
  have bytesEq : data (inputs b e xs) = data (inputs b e' xs) := same
  have gate : canPublish b e' xs ↔ canPublish b e xs := by
    unfold canPublish
    rw [bytesEq, mapped]
  have watch' : Watch b e' t xs q pos x := by
    refine ⟨watch.fits, ?_, watch.before, watch.small, ?_⟩
    · exact fun row h => watch.disjoint row (perm.mem_iff.mpr h)
    rw [← bytesEq]
    exact watch.away
  obtain ⟨ok, rollback, good⟩ := publicationResult b e t xs read q pos x watch hl.2
  obtain ⟨ok', rollback', good'⟩ := publicationResult b e' t xs read q pos x watch' hr.2
  refine ⟨hl.1, hr.1, ok, ok'.trans gate, fun h => ⟨rollback h, rollback' (mt gate.mp h)⟩, ?_⟩
  by_cases fit : canPublish b e xs
  · obtain ⟨ltab, lx⟩ := good fit
    obtain ⟨rtab, rx⟩ := good' (gate.mpr fit)
    rw [← bytesEq] at rtab
    refine ⟨ltab.trans rtab.symm, ?_⟩
    simpa only [fit, true_and] using
      compareWords b e t xs read q pos bias x a c pre post rs left right _ _ ltab rtab lx rx
  · simp [fit, rollback fit, rollback' (mt gate.mp fit), e']

#print axioms lastEdit
#print axioms refusedHistory
#print axioms exchangeHistory
end Relr.Extracted.Edit
