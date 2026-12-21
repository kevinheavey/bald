import LinkBatchUsed
import LinkKeyRoute

/-! Connect a physical nonlocal row to the shard and key computed by
Rust. Hashes and table answers are parameters on the original spelling.
Retained rows are indexed by file and global slot, independently of
those answers. No information is required from a bypassed lookup. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

structure NameData where
  hash : List Nat → Std.U64
  confirm : List Nat → Std.U64
  key : List Nat → Std.Usize
  retained : Nat → Keys.Retained

namespace NameData

def stamp (d : NameData) (bs : List Nat) : Keys.Stamp := ⟨d.confirm bs,Keys.narrow bs.length⟩

def symbol (d : NameData) (n : Std.Usize) (bs : List Nat) : Keys.Name :=
  if bs.length = 0 ∨ (d.key bs).val = 0 ∨ n.val < (d.key bs).val then
    .extra (d.stamp bs)
  else .key (UScalar.cast .U32 (d.key bs))

def route (d : NameData) (n : Std.Usize) : Router :=
  fun bs => ⟨Keys.shardIndex (d.hash bs),d.symbol n bs⟩

def row (d : NameData) (x : InputRow) : Keys.Row :=
  let bs := x.spelling.bytes
  ⟨Keys.shardIndex (d.hash bs),d.stamp bs,d.retained x.file,Keys.hostIndex x.index,
    fun _ => ok (d.key bs)⟩

def readRow (d : NameData) (x : InputRow) : Result Keys.Row := do
  let i ← KeyNumbers.bald_resolve_types.shard_of_hash (d.hash x.spelling.bytes)
  ok { d.row x with shard := i.val }

/-- Retention is optional. A retained key can be missing (only two
state bits remain), or must identify the table's candidate. -/
def Fresh (d : NameData) (n : Std.Usize) (x : InputRow) : Prop :=
  let bs := x.spelling.bytes
  bs.length < 2^32 ∧ (0 < n.val → 0 < bs.length →
    (d.key bs).val < 2^31 ∧ ∀ slots, d.retained x.file = some slots →
      ∃ bits, slots.val[x.index]? = some bits ∧
        (bits.val / 4 = 0 ∨ bits.val / 4 = (d.key bs).val))

variable {d : NameData} {x : InputRow} {n : Std.Usize}

theorem read_row (d : NameData) (x : InputRow) : d.readRow x = ok (d.row x) := by
  obtain ⟨i,call,eq,_⟩ := Keys.routed (d.hash x.spelling.bytes)
  rw [readRow,call,bind_ok,eq]
  rfl

theorem row_index (d : NameData) (bound : x.index < 2^32) : (d.row x).index.val = x.index := by
  apply Keys.host_index
  rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem resolves (bound : x.index < 2^32) (fresh : d.Fresh n x) :
    ∃ hit, Keys.visit n (d.row x) = ok hit ∧ Keys.label (d.row x) hit = d.route n x.spelling.bytes := by
  have len : (d.row x).stamp.length.val = x.spelling.bytes.length := Keys.narrow_val fresh.1
  refine ⟨_,Keys.hit_for n (d.row x) (d.key x.spelling.bytes) rfl ?_,?_⟩
  · rw [len]
    intro pos nonempty
    obtain ⟨small,correct⟩ := fresh.2 pos nonempty
    refine ⟨small,?_⟩
    intro slots atFile
    rw [row_index d bound]
    exact correct slots atFile
  · rw [Keys.hitFor,len,route,symbol]
    split <;> rfl

end NameData
end LinkReference.Batch
