import LinkKeyLive

/-! Start at the per-file occurrence lookups. After any order of
worker completions, run both grouping borrows, number each shard,
then compute and install the checked global bases. -/
open Aeneas Aeneas.Std Result KeyPrefix
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

def joinedBytes (n : Std.Usize) (qs : List Label) : Slice Std.U8 :=
  .from (barrier n qs) (by simp [barrier]; scalar_tac)

def FromRanges (s : Slice Std.U8) (qs : List Label) (ns : Widths) (old : Bases)
    (total : Std.U32) (bs : Bases) (t : Table) :=
  ∃ counts : Slice ShardCounts, prepareAll s qs ns = ok counts.val ∧
    global_bases counts old = ok (some total,bs) ∧
    join counts.val bs.val = ok (t.bases.val,t.words.val)

variable {n : Std.Usize} {qs : List Label} {rows : List Row} {ns : Widths}
    {s : Slice Std.U8} {is : List Nat}

theorem from_ranges (aligned : s.val.length = extent ns*64)
    (qs : List Label) (old : Bases) (total : Std.U32) (bs : Bases) (t : Table) :
    FromRanges s qs ns old total bs t ↔ Produced (plan s.val qs ns) old total bs t := by
  rw [FromRanges,prepare_all aligned]
  rfl

theorem joined_bytes (read : gather n rows = ok qs) (order : is.Perm (touched qs)) :
    Marks is (List.replicate n.val 0#u8) (joinedBytes n qs).val :=
  (frozen read order).mpr (by simp [joinedBytes])

theorem assemble (read : gather n rows = ok qs) (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) s.val) (aligned : n.val = extent ns*64)
    (homes : ∀ q ∈ qs, Home ns q) (fit : qs.dedup.length < 2^32)
    (old : Bases) (len : old.val.length = ns.length) :
    ∃ total bs t, FromRanges s qs ns old total bs t ∧
      Allocated ((plan s.val qs ns).map Work.shard) total bs t ∧
      total.val = qs.dedup.length ∧
      ∀ q, Admits ((plan s.val qs ns).map Work.shard) q ↔ q ∈ qs := by
  have shape := dimensions s.val qs 0 0 ns
  have length : s.val.length = extent ns*64 := by rw [run.effect.1,List.length_replicate,aligned]
  have size := exact_count read order run homes
  have bound := s.property
  have space : wordCount ((plan s.val qs ns).map Work.shard) ≤ Std.Usize.max := by
    rw [plan,shape.2.2]
    omega
  have small := size.trans_lt fit
  obtain ⟨total,bs,t,done,numbered⟩ := allocate old (len.trans shape.1.symm)
    (fun _ mem => plan_valid run small mem) shape.2.1 space small
  exact ⟨total,bs,t,(from_ranges length ..).mpr done,numbered,
    numbered.count.trans size,coverage read order run homes⟩

end LinkReference.Keys
