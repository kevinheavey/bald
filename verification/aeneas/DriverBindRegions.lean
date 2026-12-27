import DriverBindRegionsSplit

/-! Run verification/driver_bind_regions.sh. The inputs at the serial cut
are the owned key ranges and number_shard callback. A Row carries the
table's entries in iter_mut order. No assumption identifies any regions.
The trace stops at the walk_shard arguments, assuming normal continuation
of each closure. Its shard index is the index in serial shard_out. -/
open Aeneas Aeneas.Std Result LinkReference.Keys KeyNumbers.bald_resolve_names
namespace DriverBindRegions
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {G : Type} {ns : Slice Row} {buf : List G} {enabled : Bool} {ranges : List Nat}
  {t : Trace G} {i : Nat} {r : Row}

/-- Table contract at the numbering boundary. No requirement on bucket order. -/
def Local (r : Row) := ∀ e ∈ r.2.2, r.1.val ≤ e.global_index.val ∧ e.global_index.val < width r

def shift (b : Std.U32) (e : ShardEntry) : ShardEntry :=
  {e with global_index := narrow (b.val + e.global_index.val)}

theorem entry {b : Std.U32} {e : ShardEntry} (fit : b.val + e.global_index.val < 2^32) :
    entryCall b e = some (shift b e) ∧
    (shift b e).global_index.val = b.val + e.global_index.val ∧
    rebase e.global_index b = ok (shift b e).global_index := by
  have eq : b.val + e.global_index.val = (shift b e).global_index.val := (narrow_val fit).symm
  refine ⟨?_,eq.symm,rebased eq⟩
  have run : ShardEntry.impl.rebase e b = ok (shift b e) := by
    exact addEntry e b _ ((Nat.add_comm ..).trans eq)
  rw [entryCall,run]
  rfl

theorem entries (es : List ShardEntry) (b : Std.U32)
    (fit : ∀ e ∈ es, b.val + e.global_index.val < 2^32) :
    es.mapM (entryCall b) = some (es.map (shift b)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at fit
    simp [List.mapM_cons,(entry fit.1).1,ih fit.2]

def sections (enabled : Bool) (total : Nat) :=
  List.replicate (if enabled then total else 0) 0#u32

def expected (rs : List Row) (buf : List G) (enabled : Bool) (i : Nat) (r : Row) (b : Std.U32) : Walk G :=
  ⟨i,b,part rs buf i r,part rs (sections enabled (sum rs)) i r,r.2.2.map (shift b)⟩

structure Bound (ns : Slice Row) (buf : List G) (enabled : Bool) (ranges : List Nat) (t : Trace G) : Prop where
  prefixRun : KeyPrefix.global_bases ns initial = ok (some t.total,t.bases)
  total : t.total.val = sum ns.val
  slots : buf.length = sum ns.val
  count : t.calls.length = ns.val.length
  keys : t.keys = keyCalls ranges t.bases.val
  each : ∀ (i : Nat) r, ns.val[i]? = some r → ∃ b,
    t.bases.val[i]? = some b ∧ b.val = before ns.val i ∧
    t.calls[i]? = some (expected ns.val buf enabled i r b)

/-- The only allocation law needed from with_capacity is spare room.
Regions refer to actual tokens in that allocation, including equal tokens. -/
theorem serial (sixteen : ns.val.length = 16) (fit : sum ns.val < 2^32)
    (tables : ∀ r ∈ ns.val, Local r) (ranges : List Nat) (enabled : Bool)
    {alloc : Nat → Option (List G)} {spare : List G}
    (made : alloc (reserve (sum ns.val)) = some spare)
    (room : reserve (sum ns.val) ≤ spare.length) :
    ∃ t, resolveMid ns ranges enabled alloc = some t ∧
      Bound ns (spare.take (sum ns.val)) enabled ranges t := by
  have len : initial.val.length = ns.val.length := by rw [sixteen]; simp [initial]
  obtain ⟨n,bs,run,total,_,base⟩ := bases_ok len fit
  have enough : sum ns.val ≤ spare.length := by
    exact (roomFor fit).trans room
  let buf := spare.take (sum ns.val)
  have size : buf.length = sum ns.val := by simp [buf,Nat.min_eq_left enough]
  let ss := sections enabled (sum ns.val)
  obtain ⟨g,grun,gcuts⟩ := cuts (rs := ns.val) false buf (.inl size)
  obtain ⟨s,srun,scuts⟩ := cuts (rs := ns.val) true ss (by cases enabled <;> simp [ss,sections])
  have length : (work ns.val g s).length = ns.val.length := by simp [work,gcuts.length,scuts.length]
  have one : ∀ (i : Nat) r, ns.val[i]? = some r → ∃ b, bs.val[i]? = some b ∧
      b.val = before ns.val i ∧ resolveShard bs.val (((r,part ns.val buf i r),part ns.val ss i r),i) =
        some (expected ns.val buf enabled i r b) := by
    intro i r hit
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    obtain ⟨b,get,beq⟩ := Option.map_eq_some_iff.mp (base i lt)
    have limit := before_end ns.val (show i+1 ≤ ns.val.length from lt)
    rw [before_step lt,eq] at limit
    have rows := entries r.2.2 b (fun e mem => by
      have small := (tables r (List.mem_of_getElem? hit) e mem).2
      omega)
    exact ⟨b,get,beq,by simp [resolveShard,get,rows,expected,ss]⟩
  obtain ⟨calls,done,count,atCall⟩ := mapCalls (xs := work ns.val g s) (resolveShard bs.val) (by
    intro i w got
    have lt := (List.getElem?_eq_some_iff.mp got).1
    rw [length] at lt
    have hit := List.getElem?_eq_getElem lt
    rw [workAt gcuts scuts hit] at got
    cases got
    obtain ⟨_,_,_,ok⟩ := one _ _ hit
    exact ⟨_,ok⟩)
  refine ⟨⟨n,bs,keyCalls ranges bs.val,calls⟩,?_,run,total,size,count.trans length,rfl,?_⟩
  · rw [resolveMid,run]
    rw [show (ok (some n,bs)).match = MatchResult.ok (some n,bs) from rfl]
    simp [total,made,guard,enough,← show buf = spare.take (sum ns.val) from rfl,grun,
      ← show ss = List.replicate (if enabled then sum ns.val else 0) 0#u32 from rfl,srun,done]
  intro i r hit
  obtain ⟨b,here,value,ok⟩ := one i r hit
  exact ⟨b,here,value,(atCall i _ (workAt gcuts scuts hit)).trans ok⟩

#print axioms entry
#print axioms entries
#print axioms serial
end DriverBindRegions
