import RelrValidateMir
import RelrRustEdit

/-!
Round-trip certificates for the admission, retention, routing and queue
updates of bald-elf-replace-relr. RelrValidateText.lean checks the renderings
against rustc. All user data, callback outcomes and queue lengths below
are symbolic. The block fuel bounds each invocation, not the number of
records in the table or the number of revisions.
-/

namespace Relr.Validate
open RustEdit History Store FileHistory Refinement

def packCode : List Block := [
  ⟨[(4, .kind 1), (3, .eq 4 2)], .switch 3 3 1⟩,
  ⟨[(6, .symbol 1), (5, .zero32 6)], .switch 5 3 2⟩,
  ⟨[(8, .site 1), (7, .low 8), (0, .zero64 7)], .jump 4⟩,
  ⟨[(0, .no)], .jump 4⟩,
  ⟨[], .ret⟩]

def keepCode : List Block := [
  ⟨[(5, .pairCopy 1)], .call 4 (.gone 2 5) 1⟩,
  ⟨[(3, .negate 4)], .call 0 (.thenSome 3 1) 2⟩,
  ⟨[], .ret⟩]

def routeCode : List Block := [
  ⟨[], .call 4 (.packable 1 2) 1⟩,
  ⟨[], .switch 4 8 2⟩,
  ⟨[(9, .site 1), (8, .pairMove 9)], .call 7 (.locate 3 8) 3⟩,
  ⟨[], .call 6 (.branch 7) 4⟩,
  ⟨[(10, .discr 6)], .cases 10 6 7 5⟩,
  ⟨[], .unreachable⟩,
  ⟨[(11, .payload 6), (5, .packed 11 1), (0, .just 5)], .jump 9⟩,
  ⟨[], .call 0 .residual 9⟩,
  ⟨[(12, .unpacked 1), (0, .just 12)], .jump 9⟩,
  ⟨[], .ret⟩]

def pushCode : List Block := [
  ⟨[(4, .discr 2)], .cases 4 3 2 1⟩,
  ⟨[], .unreachable⟩,
  ⟨[(16, .unpackedRow 2), (17, .other 1), (18, .deref 16)], .call 0 (.addOther 17 18) 7⟩,
  ⟨[(5, .packedAt 2), (6, .packedRow 2), (12, .addend 6)], .call 11 (.little 12) 4⟩,
  ⟨[(10, .borrow 11), (9, .unsize 10)], .call 8 (.toVec 9) 5⟩,
  ⟨[], .call 7 (.put 3 5 8) 6⟩,
  ⟨[(14, .places 1), (15, .site 6)], .call 13 (.addPlace 14 15) 7⟩,
  ⟨[], .ret⟩]

def args (x y z : Val) : Nat → Val
  | 0 => .unit
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => .undef

def empty : Mir.Stage := ⟨[], [], []⟩

private def noCalls : Pack := fun _ _ => none

def packRun (r : Row) (k : Nat) :=
  run packCode noCalls k 5 0 ⟨args (.row r) (.num k) .undef, empty⟩

def pack : Pack := fun r k => (packRun r k).map Prod.fst

def keep (gone : Nat → Bool) (p : Nat) :=
  run keepCode noCalls 0 3 0 ⟨args (.num p) (.check gone) .undef, empty⟩

def route (f : Pack) (locate : Nat → Option Nat) (r : Row) (k : Nat) :=
  run routeCode f k 10 0 ⟨args (.row r) (.num k) (.lookup locate), empty⟩

def push (s : Mir.Stage) (r : Row) (k : Nat) (a : Option Nat) :=
  run pushCode noCalls k 8 0 ⟨args .plan (.route r a) .writes, s⟩

set_option maxRecDepth 6000 in
theorem pack_exact (r : Row) (k : Nat) :
    pack r k = some (.flag (Mir.packable (r.record k))) := by
  have shape : packRun r k =
      (if r.kind == k then
         if r.symbol == 0 then some (.flag ((r.site &&& 1) == 0), empty)
         else some (.flag false, empty)
       else some (.flag false, empty)) := by rfl
  simp only [pack, shape, Mir.packable, Row.record]
  by_cases kind : (r.kind == k) = true <;> by_cases sym : (r.symbol == 0) = true <;>
    simp [kind, sym]

set_option maxRecDepth 6000 in
theorem keep_exact (gone : Nat → Bool) (p : Nat) :
    keep gone p = some (.opt (Mir.retained gone p), empty) := by rfl

set_option maxRecDepth 6000 in
theorem push_exact (s : Mir.Stage) (r : Row) (k : Nat) (a : Option Nat) :
    push s r k a = some (.unit, Mir.push s (r.record k) a) := by cases a <;> rfl

private def afterPack (locate : Nat → Option Nat) (r : Row) (k : Nat) (b : Bool) :=
  let q := State.mk (args (.row r) (.num k) (.lookup locate)) empty
  q.set 4 (.flag b)

private def afterLocate (locate : Nat → Option Nat) (r : Row) (k : Nat) (a : Option Nat) :=
  let q := afterPack locate r k true
  let q := q.set 9 (.num r.site)
  let q := q.set 8 (.tuple r.site)
  q.set 7 (.opt a)

private def packSpec : Pack := fun row rel => some (.flag (Mir.packable (row.record rel)))
private theorem pack_call (locate : Nat → Option Nat) (r : Row) (k : Nat) (c : Continue) :
    blockStep routeCode packSpec k c 0 ⟨args (.row r) (.num k) (.lookup locate), empty⟩ =
      c 1 (afterPack locate r k (Mir.packable (r.record k))) := by rfl

private theorem offset_call (locate : Nat → Option Nat) (r : Row) (k : Nat) (c : Continue) :
    blockStep routeCode packSpec k (blockStep routeCode packSpec k c) 1 (afterPack locate r k true) =
      c 3 (afterLocate locate r k (locate r.site)) := by rfl

theorem route_exact (locate : Nat → Option Nat) (r : Row) (k : Nat) :
    route pack locate r k =
      some (.result ((Mir.route locate (r.record k)).map (fun a => (r, a))), empty) := by
  have eq : pack = packSpec := funext fun row => funext fun rel => pack_exact row rel
  rw [eq, route, run, pack_call, Mir.route]
  cases Mir.packable (r.record k)
  · rfl
  · rw [run, run, offset_call]
    change run routeCode packSpec k 7 3 (afterLocate locate r k (locate r.site)) =
      some (.result (((locate r.site).map some).map (fun a => (r, a))), empty)
    cases locate r.site <;> rfl

def retainAll (gone : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs => do
    let (.opt p, _) ← keep gone x | none
    return p.toList ++ (← retainAll gone xs)

def consume (locate : Nat → Option Nat) (k : Nat) :
    List Row → Mir.Stage → Option (Bool × Mir.Stage)
  | [], s => some (true, s)
  | x :: xs, s => do
    let (.result action, _) ← route pack locate x k | none
    match action with
    | none => return (false, s)
    | some (r, a) =>
      let (.unit, next) ← push s r k a | none
      consume locate k xs next

def records (k : Nat) (rows : List Row) := rows.map (fun row => row.record k)

theorem retainAll_exact (gone : Nat → Bool) (xs : List Nat) :
    retainAll gone xs = some (xs.filterMap (Mir.retained gone)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [retainAll, keep_exact, ih, List.filterMap_cons]
    cases Mir.retained gone x <;> rfl

theorem consume_exact (locate : Nat → Option Nat) (k : Nat) (rows : List Row) (s : Mir.Stage) :
    consume locate k rows s = some (Mir.consume locate (records k rows) s) := by
  induction rows generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [consume, route_exact, records, List.map_cons, Mir.consume]
    cases Mir.route locate (x.record k)
    · rfl
    · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, pure, push_exact]
      exact ih _

/-- Replay the verified steps in the order of the rewrite loop. The
existing compiler extraction still supplies the final capacity check,
publication and truncation. -/
def rewriteAt (addr size : Nat) (d : Layout) (a cap : Nat) (old : List Nat) (gone : Nat → Bool)
    (rows : List Row) (k : Nat) (mapped : Nat → Bool) (prior : List Write) : Option Mir.Result := do
  let places ← retainAll gone old
  let (ok, s) ← consume (locate d mapped) k rows ⟨places, [], prior⟩
  if ok then Mir.finish encoder addr size a (d.offset a) cap prior.length s
  else return ⟨.unmapped, s.writes.take prior.length, none⟩

def rewrite (d : Layout) := rewriteAt (d.addrTag - 8) (d.sizeTag - 8) d

theorem rewrite_eq (d : Layout) (a cap : Nat) (old : List Nat) (gone : Nat → Bool)
    (rows : List Row) (k : Nat) (mapped : Nat → Bool) (prior : List Write) :
    rewrite d a cap old gone rows k mapped prior =
      routed d a cap old gone (records k rows) mapped prior := by
  simp only [rewrite, rewriteAt, retainAll_exact, consume_exact, routed, Mir.rewrite]
  rfl

theorem rewrite_exact {d : Layout} (safe : Safe 8 d) (tags : Tags d) (a cap : Nat)
    (old : List Nat) (gone : Nat → Bool) (rows : List Row) (k : Nat) (mapped : Nat → Bool)
    (prior : List Write) (valid : fits old) (new : ∀ p ∈ targets (records k rows), p < 2^64)
    (size : old.length + rows.length < 2^61) :
    let rs := records k rows
    let table := serialize 8 false (production 8 (old.filter (fun p => !gone p) ++ targets rs))
    rewrite d a cap old gone rows k mapped prior =
      some (if (targets rs).all mapped then
        if table.length ≤ cap then accept d a prior rs table else refuse prior .tooLarge
      else refuse prior .unmapped) := by
  rw [rewrite_eq]
  exact RustEdit.rewrite_exact safe tags a cap old gone (records k rows) mapped prior valid new
    (by simpa [records] using size)

/-! The no-table policy runs a short-circuiting predicate on the new
rows. The only external callback of absentCode is predicateCode, whose
only external callback is packCode. -/

def predicateCode : List Block := [
  ⟨[(4, .capture 1), (3, .deref 4)], .call 0 (.packableMove 2 3) 1⟩,
  ⟨[], .ret⟩]

def absentCode : List Block := [
  ⟨[], .switchCopy 1 2 1⟩,
  ⟨[], .call 6 (.iterRows 2) 3⟩,
  ⟨[(4, .no)], .jump 4⟩,
  ⟨[(5, .iterRef 6), (8, .borrow 3), (7, .makePredicate 8)], .call 4 (.anyRow 5 7) 4⟩,
  ⟨[(10, .copyFlag 4), (9, .negate 10)], .call 0 (.thenRows 9 2) 5⟩,
  ⟨[], .ret⟩]

def predicate : Pack := fun r k =>
  (run predicateCode pack k 2 0 ⟨args (.predicate k) (.row r) .undef, empty⟩).map Prod.fst

def withoutTable (asked : Bool) (rows : List Row) (k : Nat) :=
  run absentCode predicate k 6 0 ⟨args (.flag asked) (.rows rows) (.num k), empty⟩

theorem predicate_exact (r : Row) (k : Nat) :
    predicate r k = some (.flag (packed (r.record k))) := by
  have eq : pack = packSpec := funext fun row => funext fun rel => pack_exact row rel
  rw [predicate, eq, ← eligible]
  rfl

theorem any_exact (rows : List Row) (k : Nat) :
    anyRow predicate k rows = some ((records k rows).any packed) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [anyRow, predicate_exact, records, List.map_cons, List.any_cons]
    cases packed (r.record k)
    · exact ih
    · rfl

private def beforeAny (rows : List Row) (k : Nat) :=
  let q := State.mk (args (.flag true) (.rows rows) (.num k)) empty
  let q := q.set 6 (.iter rows)
  let q := q.set 5 (.iter rows)
  let q := q.set 8 (.num k)
  q.set 7 (.predicate k)

private theorem any_call (rows : List Row) (k : Nat) (c : Continue) :
    blockStep absentCode predicate k
      (blockStep absentCode predicate k (blockStep absentCode predicate k c))
      0 ⟨args (.flag true) (.rows rows) (.num k), empty⟩ =
    (do
      let (v, s) ← (do return (Val.flag (← anyRow predicate k rows), empty))
      c 4 (({ beforeAny rows k with stage := s } : State).set 4 v)) := by rfl

/-- With no reserved table, refusal is necessary and sufficient for a
request to pack together with at least one eligible record. -/
theorem withoutTable_exact (asked : Bool) (rows : List Row) (k : Nat) :
    withoutTable asked rows k =
      some (.selected (if asked && (records k rows).any packed then none else some rows), empty) := by
  cases asked
  · rfl
  · rw [withoutTable, run, run, run, any_call, any_exact]
    cases (records k rows).any packed <;> rfl

/-! Discharge the Writes::put contract used by push for *any* byte
length. Cleanup blocks are represented in the text, and are unreachable
under the same successful-allocation contract as Vec::push above. -/

def putCode : List Block := [
  ⟨[(10, .no), (10, .yes), (5, .borrow 3)], .callUnwind 4 (.isEmpty 5) 1 8⟩,
  ⟨[], .switch 4 2 3⟩,
  ⟨[(7, .queue 1), (10, .no), (9, .moveBytes 3), (8, .pair 2 9)],
    .callUnwind 6 (.pushWrite 7 8) 9 8⟩,
  ⟨[], .switchCopy 10 4 6⟩,
  ⟨[], .ret⟩,
  ⟨[], .cleanupResume⟩,
  ⟨[], .drop 3 4⟩,
  ⟨[], .cleanupDrop 3 5⟩,
  ⟨[], .cleanupSwitch 10 5 7⟩,
  ⟨[], .jump 3⟩]

set_option maxRecDepth 6000 in
theorem put_exact (s : Mir.Stage) (a : Nat) (b : List Nat) :
    let v := args .writes (.num a) (.bytes b)
    run putCode noCalls 0 10 0 ⟨v, s⟩ = Call.eval noCalls 0 v s (.put 1 2 3) := by
  cases b
  · change some (Val.unit, s) = some (.unit, { s with writes := s.writes ++ [] })
    rw [List.append_nil]
  · rfl

/-- A representative of each abstract row for any given relative kind.
The two choices for a different kind are representable even at u32::MAX.
The forward simulation above works with arbitrary actual kinds. -/
def rowOf (k : Nat) (r : Record) : Row :=
  ⟨r.site, r.symbol, if r.relative then k else if k == 0 then 1 else 0, r.addend⟩

def rowsOf (k : Nat) (rs : List Record) := rs.map (rowOf k)

theorem records_rowsOf (k : Nat) (rs : List Record) : records k (rowsOf k rs) = rs := by
  have inverse (r : Record) : (rowOf k r).record k = r := by
    rcases r with ⟨site, addend, relative, symbol⟩
    cases relative <;> cases k <;> simp [rowOf, Row.record]
  simp [records, rowsOf, List.map_map, Function.comp_def, inverse]

theorem rewrite_of_records (d : Layout) (a cap : Nat) (old : List Nat) (gone : Nat → Bool)
    (rs : List Record) (k : Nat) (mapped : Nat → Bool) (prior : List Write) :
    rewrite d a cap old gone (rowsOf k rs) k mapped prior =
      routed d a cap old gone rs mapped prior := by
  rw [rewrite_eq, records_rowsOf]

/-- Raw tag offsets here come from the actual file scanner, including
when one of the checked increments in publication would overflow. -/
theorem file_rewrite (addr size : Nat) (d : Layout) (a cap : Nat)
    (old : List Nat) (gone : Nat → Bool) (rs : List Record) (k : Nat)
    (mapped : Nat → Bool) (prior : List Write) :
    rewriteAt addr size d a cap old gone (rowsOf k rs) k mapped prior =
      Mir.rewrite encoder addr size a (d.offset a) cap old gone rs (locate d mapped) prior := by
  simp only [rewriteAt, retainAll_exact, consume_exact, records_rowsOf, Mir.rewrite]
  rfl

end Relr.Validate
