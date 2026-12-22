import LinkArchiveQuery
import LinkBatchWidths
import LinkBatchChecked

/-! Supply the full occurrence scan from a catalog. Identity still
requires the shard, confirmation and length to distinguish active
spellings. No probe answer or key range is supplied per spelling. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkObjects LinkPlan LinkResolve
open LinkReference.Batch
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

structure Hashes where
  hash : List Nat → Std.U64
  confirm : List Nat → Std.U64

def Hashes.route (f : Hashes) (bs : List Nat) : Route :=
  ⟨f.hash bs,f.confirm bs,Keys.narrow bs.length⟩

def Hashes.Separates (f : Hashes) (r : Request) (j : Job) :=
  ∀ x ∈ spellings r j, ∀ y ∈ spellings r j,
    Keys.shardIndex (f.hash x) = Keys.shardIndex (f.hash y) →
    f.confirm x = f.confirm y → x.length = y.length → x = y

abbrev Retention := Nat → Keys.Retained
def empty : Retention := fun _ => none

namespace Catalog

def metadata (t : Catalog) (f : Hashes) (ks : Retention) : NameData :=
  ⟨f.hash,f.confirm,fun bs => t.candidate (f.route bs),ks⟩

def Retains (t : Catalog) (f : Hashes) (ks : Retention) (r : Request) (j : Job) :=
  ∀ x ∈ activeRows r j, ∀ slots, ks x.file = some slots →
    ∃ bits, slots.val[x.index]? = some bits ∧
      (bits.val / 4 = 0 ∨ bits.val / 4 = (t.candidate (f.route x.spelling.bytes)).val)

def visitRow (table : LazyTable) (f : Hashes) (ks : Retention) (x : InputRow) : Result Keys.Row := do
  let row := f.route x.spelling.bytes
  let i ← KeyNumbers.bald_resolve_types.shard_of_hash row.hash
  ok ⟨i.val,row.stamp,ks x.file,Keys.hostIndex x.index,
    Archive.callback (some table) row.hash row.stamp.confirm row.len⟩

def scan (table : LazyTable) (f : Hashes) (ks : Retention) (n : Std.Usize)
    (r : Request) (j : Job) : Result (List Keys.Label) := do
  let xs ← scanActive r j
  let rows ← xs.mapM (visitRow table f ks)
  Keys.gather n rows

variable {t : Catalog} {table : LazyTable} {f : Hashes} {ks : Retention}
    {r : Request} {j : Job}

theorem disabled (t : Catalog) (f : Hashes) (r : Request) (j : Job) :
    t.Retains f empty r j := by simp [Retains,empty]

theorem Fits.row (fit : t.Fits) (data : t.Built table) (f : Hashes) (ks : Retention) :
    visitRow table f ks = (t.metadata f ks).readRow := by
  funext x
  let q := f.route x.spelling.bytes
  have same : Archive.callback (some table) q.hash q.stamp.confirm q.len =
      fun _ => ok (t.candidate q) := by
    funext u
    cases u
    exact fit.callback data _
  rw [NameData.read_row,visitRow,show f.route x.spelling.bytes = q from rfl,same]
  obtain ⟨i,call,eq,_⟩ := Keys.routed q.hash
  rw [call,bind_ok,eq]
  rfl

theorem Fits.ranged (fit : t.Fits) (q : Route) (pos : 0 < (t.candidate q).val) :
    t.start q.shard < (t.candidate q).val ∧ (t.candidate q).val ≤ t.start (q.shard+1) ∧
      (t.candidate q).val ≤ t.capacity := by
  have has := (fit.positive q).mp pos
  rw [fit.value has]
  exact fit.inside q.small (of_decide_eq_true (Bool.and_eq_true_iff.mp has).2)

theorem Fits.unique (fit : t.Fits) {a b : Route}
    (left : 0 < (t.candidate a).val) (right : 0 < (t.candidate b).val)
    (eq : t.candidate a = t.candidate b) : a.shard = b.shard ∧ a.stamp = b.stamp := by
  have ma := (fit.positive a).mp left
  have mb := (fit.positive b).mp right
  refine fit.separate a.small b.small
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ma).2)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp mb).2) ?_
  exact Nat.add_right_cancel ((fit.value ma).symm.trans ((congrArg UScalar.val eq).trans (fit.value mb)))

theorem Fits.fresh (fit : t.Fits) (len : Encodable r j) (saved : t.Retains f ks r j)
    (x : InputRow) (mem : x ∈ activeRows r j) : (t.metadata f ks).Fresh t.limit x := by
  have bound := len x mem
  refine ⟨by omega,fun _ _ => ⟨?_,saved x mem⟩⟩
  change (t.candidate (f.route x.spelling.bytes)).val < 2^31
  by_cases pos : 0 < (t.candidate (f.route x.spelling.bytes)).val
  · exact Nat.lt_of_le_of_lt (fit.ranged _ pos).2.2 fit.tag
  · omega

theorem Fits.faithful (fit : t.Fits) (len : Encodable r j) (saved : t.Retains f ks r j)
    (separates : f.Separates r j) : (t.metadata f ks).Faithful t.limit r j := by
  refine ⟨fit.fresh len saved,?_,fun x a y b _ _ => separates x a y b⟩
  intro x a y b k l eq
  obtain ⟨same,stamp⟩ := fit.unique (a := f.route x) (b := f.route y) k.2.1 l.2.1 eq
  refine separates x a y b same (congrArg Keys.Stamp.confirm stamp) ?_
  have bound (z : List Nat) (mem : z ∈ spellings r j) : z.length < 2^32 := by
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact (fit.fresh len saved x h).1
  have lengths := congrArg (fun s => s.length.val) stamp
  change (Keys.narrow x.length).val = (Keys.narrow y.length).val at lengths
  rwa [Keys.narrow_val (bound x a),Keys.narrow_val (bound y b)] at lengths

theorem Fits.scanned (fit : t.Fits) (data : t.Built table)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (len : Encodable r j) (saved : t.Retains f ks r j) :
    scan table f ks t.limit r j = ok (occurrenceLabels (t.metadata f ks) t.limit r j) := by
  rw [scan,fit.row data]
  exact (scan_occurrences ready host (fit.fresh len saved)).1

end Catalog
end LinkReference.Archive
