import LinkArchiveCompact
import LinkArchiveAssembled

/-! The translated production policy delegates to the direct builder
below 16,384 definitions and to the sixteen-shard builder from that
point on. This uses the unfiltered case with no version aliases. -/
open Aeneas Aeneas.Std Result ArchiveProbe
open LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
open Archive Archive.Cache
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def construct (i : Input) (f : Hashes) (bits : Flags) (home : Bucket) (shell : LazyTable) :
    Result LazyTable := do
  let count ← shardCount (Keys.hostIndex (providers i).length)
  if count = 1#usize then direct home i f bits shell
  else assemble home (fromInput i f bits) shell

theorem chosen (i : Input) (f : Hashes) (bits : Flags) (home : Bucket) (shell : LazyTable)
    (room : Catalog.Room (providers i).length) :
    construct i f bits home shell =
      if (providers i).length < 16384 then direct home i f bits shell
      else assemble home (fromInput i f bits) shell := by
  have bound : (providers i).length ≤ Std.Usize.max := by unfold Catalog.Room at room; omega
  rw [construct,shard_count,Keys.host_index bound]
  split
  · rw [bind_ok,ite_eq_left rfl]
  · rw [bind_ok,ite_eq_right (by scalar_tac)]

def Constructed (table : LazyTable) (f : Hashes) (bits : Flags)
    (r : Request) (j : Job) (out : ByteArray) :=
  let i := j.source.input
  let t := fromInput i f bits
  if (providers i).length < 16384 then
    DirectTable i f bits table ∧
    ∀ ks enabled flags (e : Worker.Recording) seed,
      Compact table f bits ks enabled flags (e.mode seed r j) r j out
  else
    t.Built table ∧
    ∀ keep enabled flags (e : Worker.Recording) seed,
      let p := Archive.Cache.Publication.publish j t keep
      useKeys table enabled (p.retained t table f r) r j = enabled ∧
      Indexed table f bits p enabled flags (e.mode seed r j) r j out

theorem link_constructed {r : Request} {out : ByteArray} (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ (Defining.FitsFiles j → (activeRows r j).length ≤ Std.Usize.max →
      ∀ f, NameInputs f r j →
        let i := j.source.input
        Catalog.Room (providers i).length →
        Unambiguous i (if (providers i).length < 16384 then f.single else f) →
        ∀ bits home shell, ∃ table, construct i f bits home shell = .ok table ∧
          Constructed table f bits r j out) := by
  obtain ⟨j,ready,image⟩ := linked ok
  refine ⟨j,ready,?_⟩
  intro files size f input i room clear bits home shell
  rw [chosen i f bits home shell room]
  by_cases small : (providers i).length < 16384
  · rw [ite_eq_left small] at clear ⊢
    obtain ⟨table,run,built⟩ := Archive.one small f bits home shell
    refine ⟨table,run,?_⟩
    dsimp only [Constructed]
    rw [ite_eq_left small]
    exact ⟨built,fun ks enabled flags e seed =>
      compact_image ready image host files input small clear built ks enabled flags (e.mode seed r j)⟩
  · rw [ite_eq_right small] at clear ⊢
    obtain ⟨j',ready',run⟩ := link_assembled ok host
    have eq : j' = j := by rw [ready] at ready'; cases ready'; rfl
    subst j'
    obtain ⟨table,done,built,all⟩ := run files size f input clear room bits home shell
    refine ⟨table,done,?_⟩
    dsimp only [Constructed]
    rw [ite_eq_right small]
    exact ⟨built,all⟩

end LinkReference.Batch
