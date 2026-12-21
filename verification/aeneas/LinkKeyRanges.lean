import LinkKeyCoverage

/-! Give the first numbering pass the full borrowed words and the start
of each range. Its result agrees with preparing the corresponding
per-shard slices, including the scan of unkeyed names. -/
open Aeneas Aeneas.Std Result KeyBitmap
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

def hostIndex (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem host_index {n : Nat} (fits : n ≤ Std.Usize.max) : (hostIndex n).val = n := by
  rw [← UScalar.max_USize_eq,UScalar.max] at fits
  apply (BitVec.toNat_ofNat ..).trans
  apply Nat.mod_eq_of_lt
  have positive : 0 < 2^UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
  omega

def prepareRange (gs : Groups) (w : Work) : Result ShardCounts := do
  let k ← number_range gs (hostIndex w.shard.origin) w.bases w.words 0#u32
  let e ← Extra.scan k.1 (0#u32,[]) w.shard.extras
  ok (k.1,e.2.1,⟨w.shard,⟨k.2.1,k.2.2⟩,e.1,e.2⟩)

def prepareAll (s : Slice Std.U8) (qs : List Label) (ns : Widths) : Result (List ShardCounts) := do
  let gs ← key_words s
  (plan s.val qs ns).mapM (prepareRange gs)

variable {n : Std.Usize} {xs : List Std.U8} {qs : List Label} {ns : Widths}
    {w : Work} {is : List Nat}

theorem plan_member (mem : w ∈ plan xs qs ns) :
    ∃ i m, ns[i]? = some m ∧ w = makeWork xs qs i (boundary ns i) m := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  rw [plan_at] at get
  obtain ⟨m,atM,rfl⟩ := Option.map_eq_some_iff.mp get
  exact ⟨i,m,atM,rfl⟩

theorem range_agrees (space : extent ns ≤ Std.Usize.max) (mem : w ∈ plan xs qs ns) :
    prepareRange (groupsAt xs 0 (hostIndex (extent ns))) w = prepare w := by
  obtain ⟨i,m,atM,rfl⟩ := plan_member mem
  have bound := within_table atM
  have lo : boundary ns i ≤ Std.Usize.max := by omega
  have inside : (hostIndex (boundary ns i)).val + m.val ≤ (hostIndex (extent ns)).val := by
    rwa [host_index lo,host_index space]
  let w := makeWork xs qs i (boundary ns i) m
  have bl : w.bases.val.length = m.val := by simp [w,makeWork]
  have run := select_range xs inside bl w.words 0#u32
  rw [host_index lo] at run
  rw [prepareRange,show (makeWork xs qs i (boundary ns i) m).shard.origin = boundary ns i from rfl,run]
  rfl

theorem prepare_all {s : Slice Std.U8} (aligned : s.val.length = extent ns*64) (qs : List Label) :
    prepareAll s qs ns = (plan s.val qs ns).mapM prepare := by
  have bound := s.property
  have space : extent ns ≤ Std.Usize.max := by omega
  rw [prepareAll,grouped_all s (hostIndex (extent ns)) (by rw [host_index space,aligned]),bind_ok]
  suffices ∀ ws : List Work, ws ⊆ plan s.val qs ns →
      ws.mapM (prepareRange (groupsAt s.val 0 (hostIndex (extent ns)))) = ws.mapM prepare from
    this _ (List.Subset.refl _)
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih =>
    intro sub
    rw [List.mapM_cons,List.mapM_cons,range_agrees space (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem _ h))]

theorem plan_valid (run : Marks is (List.replicate n.val 0#u8) xs)
    (fit : capacity ((plan xs qs ns).map Work.shard) < 2^32) (mem : w ∈ plan xs qs ns) :
    w.Valid := by
  have size : w.shard.size < 2^32 := by
    obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp mem
    rw [eq,capacity,List.map_append,List.map_cons,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons] at fit
    omega
  obtain ⟨_,_,_,rfl⟩ := plan_member mem
  exact ⟨binary_at run _ _,by simp [makeWork,groups_length],by simp [makeWork,groups_length],size⟩

end LinkReference.Keys
