import LinkBatchSpelling
import LinkBatchRouting

/-! Only the archive range widths and agreeing name data are supplied.
The table may be disabled, with sixteen empty ranges, without changing
the scan or the assignment of nonlocal file slots. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

def emptyBases : Keys.Bases := .from (List.replicate 16 0#u32) (by simp; scalar_tac)

def workers (d : NameData) (n : Std.Usize) (ns : Keys.Widths) (r : Request) (j : Job) :=
  let qs := occurrenceLabels d n r j
  Keys.plan (Keys.joinedBytes n qs).val qs ns

structure NameTable (d : NameData) (n : Std.Usize) (ns : Keys.Widths) (r : Request) (j : Job) :
    Prop extends d.Faithful n r j where
  shards : ns.length = 16
  aligned : n.val = Keys.extent ns*64
  ranges : ∀ bs ∈ spellings r j, d.Keyed n bs →
    let i := Keys.shardIndex (d.hash bs)
    Keys.boundary ns i * 64 < (d.key bs).val ∧ (d.key bs).val ≤ Keys.boundary ns (i+1) * 64
  fit : (spellings r j).dedup.length < 2^32
  fallback : ∀ x ∈ inputs r j, ∀ y ∈ inputs r j, x.bytes = y.bytes →
    x.weak = y.weak ∨ ∃ defn, lookup j.source.input (key x.bytes) = some defn

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job}

theorem spelling_input (ready : prepare r = .ok j) {x : Spelling} (h : x ∈ inputs r j) :
    x.bytes ∈ spellings r j := by
  obtain ⟨a,hit,rfl⟩ := used ready h
  exact List.mem_map_of_mem hit

theorem NameTable.home (data : NameTable d n ns r j) {bs : List Nat} (live : bs ∈ spellings r j) :
    Keys.Home ns (d.route n bs) := by
  let i := Keys.shardIndex (d.hash bs)
  have lt : i < ns.length := by rw [data.shards]; exact Nat.mod_lt _ (by decide)
  have hit := List.getElem?_eq_getElem lt
  refine ⟨_,hit,?_⟩
  simp only [NameData.route,NameData.symbol]
  by_cases skip : bs.length = 0 ∨ (d.key bs).val = 0 ∨ n.val < (d.key bs).val
  · rw [ite_eq_left skip]
    trivial
  · rw [ite_eq_right skip]
    have keyed : d.Keyed n bs := by unfold NameData.Keyed; omega
    have inside := data.ranges bs live keyed
    change Keys.boundary ns i * 64 < (d.key bs).val ∧
      (d.key bs).val ≤ Keys.boundary ns (i+1) * 64 at inside
    rw [Keys.boundary_step hit] at inside
    change Keys.InRange (Keys.boundary ns i) ns[i] (UScalar.cast .U32 (d.key bs))
    rwa [Keys.InRange,data.key_value live keyed]

theorem NameTable.homes (data : NameTable d n ns r j) :
    ∀ q ∈ occurrenceLabels d n r j, Keys.Home ns q := by
  intro q h
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp h
  exact data.home (List.mem_map_of_mem hit)

theorem NameTable.unique_count (data : NameTable d n ns r j) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) :
    Keys.capacity ((workers d n ns r j).map Keys.Work.shard) = (spellings r j).dedup.length := by
  have read := (scan_occurrences ready host data.fresh).2
  have order := List.Perm.refl (Keys.touched (occurrenceLabels d n r j))
  exact (Keys.exact_count read order (Keys.joined_bytes read order) data.homes).trans data.count

theorem NameTable.partition (data : NameTable d n ns r j) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) : Partition (workers d n ns r j) emptyBases := by
  have read := (scan_occurrences ready host data.fresh).2
  have order := List.Perm.refl (Keys.touched (occurrenceLabels d n r j))
  have shape := Keys.dimensions (Keys.joinedBytes n (occurrenceLabels d n r j)).val
    (occurrenceLabels d n r j) 0 0 ns
  have fit := (data.unique_count ready host).trans_lt data.fit
  refine ⟨?_,fun _ h => Keys.plan_valid (Keys.joined_bytes read order) fit h,shape.2.1,?_,fit⟩
  · rw [show (workers d n ns r j).length = ns.length from shape.1]
    simp [emptyBases,data.shards]
  · have room : n.val ≤ Std.Usize.max := by scalar_tac
    rw [data.aligned] at room
    exact shape.2.2.trans_le (by omega)

theorem NameTable.registered (data : NameTable d n ns r j) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) :
    Registered (d.route n) ((workers d n ns r j).map Keys.Work.shard) r j := by
  have read := (scan_occurrences ready host data.fresh).2
  have order := List.Perm.refl (Keys.touched (occurrenceLabels d n r j))
  refine ⟨fun x h => ?_,fun _ a _ b => data.separates (spelling_input ready a)
    (spelling_input ready b),data.fallback⟩
  exact (Keys.coverage read order (Keys.joined_bytes read order) data.homes _).mpr
    (collected_input ready d n h)

end LinkReference.Batch
