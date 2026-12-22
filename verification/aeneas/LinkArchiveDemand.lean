import LinkArchiveState

/-! Test a physical candidate with archive numbers. Missing entries
cannot pull members. Both the request and the candidate definitions
are looked up in the same immutable catalog. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve
open LinkReference.Selection bald_resolve_lazy_table
namespace LinkReference.Archive
set_option maxHeartbeats 3900000

def qualifies (mode : ArchiveMode) (d : Demand) (x : Defn) :=
  (!d.upgrade || (!x.weak && x.common.isNone)) &&
    (!d.upgrade || mode != .gnu || x.kind != 2)

def offers (f : Hashes) (table : LazyTable) (mode : ArchiveMode) (d : Demand)
    (n : Std.Usize) : List Defn → Result Bool
  | [] => ok false
  | x :: xs => do
    let key ← probeKey f table x.key
    if decide (key = some n) && qualifies mode d x then ok true else offers f table mode d n xs

def test (f : Hashes) (table : LazyTable) (mode : ArchiveMode) (s : State)
    (d : Demand) (o : Object) : Result Bool := do
  let key ← probeKey f table d.ref.key
  match key with
  | none => ok false
  | some n =>
    if n.val = 0 then fail .panic
    else
      match s[n.val-1]? with
      | none => fail .arrayOutOfBounds
      | some state =>
        let needed ← state.needs_provider d.upgrade
        if !d.ref.weak && needed && availableLater mode d o then offers f table mode d n o.defs
        else ok false

variable {i : Input} {f g : Hashes} {count : Nat} {t : Catalog} {table : LazyTable} {s : State}
    {flags : Flags} {m : Table} {d : Demand} {n : Std.Usize}
    {o : Object} {live : List Object}

theorem offered (clear : Unambiguous i f) (fit : t.Fits) (read : Access t f table g count)
    (query : uses i d.ref.key) (hit : t.id f d.ref.key = some n)
    {xs : List Defn} (members : ∀ x ∈ xs, uses i x.key) :
    offers g table i.mode d n xs = ok (xs.any fun x =>
      answers d x && (!d.upgrade || i.mode != .gnu || x.kind != 2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : t.id f x.key = some n ↔ x.key = d.ref.key := by
      exact ⟨fun same => clear.same fit (members x (by simp)) query same hit,fun same => same ▸ hit⟩
    have label : decide (t.id f x.key = some n) = (x.key == d.ref.key) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq,beq_iff_eq] using eq
    have rest := ih (fun y h => members y (List.mem_cons_of_mem _ h))
    rw [offers,read.probe,bind_ok,label,List.any_cons,answers,qualifies,
      ← Bool.and_assoc,rest]
    split <;> simp_all only [Bool.true_or,Bool.false_or,Bool.not_eq_true]

theorem absent (ext : LinkObjects.external d.ref.key) (member : o ∈ i.archive)
    (miss : (fromInput i f flags).id f d.ref.key = none) (live : List Object) :
    eligible i.mode live (d,o) = false := by
  have no : (o.defs.any fun x =>
      answers d x && (!d.upgrade || i.mode != .gnu || x.kind != 2)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨x,h,good⟩ := List.any_eq_true.mp yes
    have eq : x.key = d.ref.key :=
      eq_of_beq (Bool.and_eq_true_iff.mp (show answers d x from (Bool.and_eq_true_iff.mp good).1)).1
    obtain ⟨n,someKey⟩ := provider (f := f) (flags := flags) member h ext eq
    rw [miss] at someKey
    contradiction
  simp [eligible,no]

theorem tested (clear : Unambiguous i f) (fit : (fromInput i f flags).Fits)
    (read : Access (fromInput i f flags) f table g count) (sub : live ⊆ i.regular ++ i.archive)
    (rep : Mirrors i f (fromInput i f flags) count s m) (model : Represents m live)
    (names : Named i.mode live) (request : d ∈ demands i.mode live) (member : o ∈ i.archive) :
    test g table i.mode s d o = ok (eligible i.mode live (d,o)) := by
  have query := used sub request
  rw [test,read.probe,bind_ok]
  cases hit : (fromInput i f flags).id f d.ref.key with
  | none => rw [absent (names _ request) member hit]
  | some n =>
    have pos := (fit.slot hit).1
    have members : ∀ x ∈ o.defs, uses i x.key :=
      fun x mem => ⟨o,List.mem_append_right _ member,.inl ⟨x,mem,rfl⟩⟩
    have eq := model d
    unfold settled at eq
    simp only [ite_eq_right pos.ne',rep.cell _ query _ hit,pending,eq,bind_ok,
      offered clear fit read query hit members,eligible]
    split <;> simp_all only [Bool.true_and,Bool.false_and,Bool.not_eq_true]

end LinkReference.Archive
