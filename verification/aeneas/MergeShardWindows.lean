import MergeShardRuns
import MergeLengthEnds

/-! What `shards_end` needs of the sections follows from their scans. Every
shard of every section has a window of its own among the results. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- The shards of a scan lie one after another in its records. -/
def Ordered {n : Std.Usize} (sec : ScanSec n) (shards : Nat) : Prop :=
  ∀ sh < shards, ∃ a b : Std.U32, sec.offsets.val[sh]? = some a ∧ sec.offsets.val[sh+1]? = some b ∧ a.val ≤ b.val ∧ b.val ≤ sec.frags.val.length

theorem ordered_of_scan {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g) {shards : Nat}
    (wide : n.val = shards + 1) : Ordered sec shards := fun s lt => by
  obtain ⟨a,b,ha,hb,sum,inside⟩ := good.runs s (by omega)
  exact ⟨a,b,ha,hb,by omega,inside⟩

theorem Ordered.le {n : Std.Usize} {sec : ScanSec n} {shards : Nat} (h : Ordered sec shards) {a b : Nat} (le : a ≤ b) (inside : b ≤ shards) :
    ∀ x y : Std.U32, sec.offsets.val[a]? = some x → sec.offsets.val[b]? = some y → x.val ≤ y.val := by
  induction b, le using Nat.le_induction with
  | base => intro x y hx hy; rw [hx] at hy; cases hy; exact le_refl _
  | succ b le ih =>
    intro x y hx hy
    obtain ⟨c,d,hc,hd,up,_⟩ := h b (by omega)
    rw [hy] at hd; cases hd
    exact (ih (by omega) x c hx hc).trans up

theorem shard_part_ends {n : Std.Usize} (scans : Slice (ScanSec n)) (sec sh : Std.Usize) {s : ScanSec n} {a b : Std.U32} (here : scans.val[sec.val]? = some s)
    (first : s.offsets.val[sh.val]? = some a) (next : s.offsets.val[sh.val+1]? = some b) (up : a.val ≤ b.val) (inside : b.val ≤ s.frags.val.length) :
    Ends (shard_part scans sec sh) fun _ => True := by
  have most : sh.val + 1 ≤ Std.Usize.max := by
    have := (List.getElem?_eq_some_iff.mp next).1
    have := s.offsets.property
    scalar_tac
  unfold shard_part
  refine (read_slice (List.getElem?_eq_some_iff.mp here).1).step fun s' got_ => ?_
  have got_ := at_slice s' got_
  rw [here] at got_; cases got_
  have cut : Ends (ScanSec.shard s sh) fun _ => True := by
    unfold ScanSec.shard
    refine (read_array (List.getElem?_eq_some_iff.mp first).1).step fun a' got_ => ?_
    have got_ := at_array a' got_
    rw [first] at got_; cases got_
    obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize sh 1#usize (by simpa using most)
    simp only [run,wraps,lift,bind_ok]
    have sum : z.val = sh.val + 1 := by simpa using sum
    refine (read_array (by rw [sum]; exact (List.getElem?_eq_some_iff.mp next).1)).step fun b' got_ => ?_
    have got_ := at_array b' got_
    rw [sum,next] at got_; cases got_
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · exact ⟨_,rfl,trivial⟩
    · rename_i no
      exact absurd (by simpa [UScalar.le_equiv,small_size] using ⟨up,inside⟩) no
  refine Ends.step cut fun own _ => ?_
  refine (read_array (List.getElem?_eq_some_iff.mp first).1).step fun a' _ => ?_
  simp only [lift,bind_ok]
  exact ⟨_,rfl,trivial⟩

/-- Every table has a scan, a name and an alignment, and the results of the tables lie one after another. -/
structure Tabled {n : Std.Usize} (i : ShardInputs n) (shards total : Nat) : Prop where
  scan : ∀ (j : Nat) (id : MergeInputId), i.tables.val[j]? = some id → ∃ sec ni align first, i.scans.val[place id]? = some sec ∧
    i.names.val[place id]? = some ni ∧ i.aligns.val[place id]? = some align ∧ i.starts.val[j]? = some first ∧ Ordered sec shards ∧
    first.val + sec.frags.val.length ≤ total
  apart : ∀ (j j' : Nat) (id : MergeInputId) (sec : ScanSec n) (first first' : Std.Usize), j < j' → i.tables.val[j]? = some id →
    i.scans.val[place id]? = some sec → i.starts.val[j]? = some first → i.starts.val[j']? = some first' → first.val + sec.frags.val.length ≤ first'.val

/-- Where a share lies in its section. -/
theorem share_inside {n : Std.Usize} {i : ShardInputs n} {sh : Std.Usize} {j : Nat} {x : Share} (t : Takes i sh j x) :
    ∃ (id : MergeInputId) (sec : ScanSec n) (first : Std.Usize) (a b : Std.U32), i.tables.val[j]? = some id ∧ i.scans.val[place id]? = some sec ∧
      i.starts.val[j]? = some first ∧ sec.offsets.val[sh.val]? = some a ∧ sec.offsets.val[sh.val+1]? = some b ∧ a.val ≤ b.val ∧ b.val ≤ sec.frags.val.length ∧
      x.start = first.val + a.val ∧ x.own.val = (sec.frags.val.drop a.val).take (b.val - a.val) ∧ x.own.val.length = b.val - a.val ∧ x.long = sec.long := by
  obtain ⟨id,first,offset,ni,h1,h2,h3,h4,h5,_⟩ := t
  obtain ⟨sec,a,b,s1,s2,s3,up,inside,own,long,off⟩ := shard_part_sound _ _ _ _ h3
  rw [h2] at s1
  dsimp only at own long off
  exact ⟨id,sec,first,a,b,h1,s1,h4,s2,s3,up,inside,by rw [h5,off],own,by rw [own,List.length_take,List.length_drop]; omega,long⟩

theorem tabled_shares {n : Std.Usize} {i : ShardInputs n} {shards total : Nat} (h : Tabled i shards total) (small : shards ≤ Std.Usize.max) :
    ∃ share : Nat → Nat → Share, (∀ sh : Std.Usize, sh.val < shards → ∀ j < i.tables.val.length, Takes i sh j (share sh.val j)) ∧
      (∀ sh < shards, ∀ sh' < shards, ∀ j < i.tables.val.length, ∀ j' < i.tables.val.length, (sh,j) ≠ (sh',j') →
        (share sh j).start + (share sh j).own.val.length ≤ (share sh' j').start ∨
          (share sh' j').start + (share sh' j').own.val.length ≤ (share sh j).start) ∧
      ∀ sh < shards, ∀ j < i.tables.val.length, (share sh j).start + (share sh j).own.val.length ≤ total := by
  have one (sh j : Nat) : ∃ x : Share, ∀ us : Std.Usize, us.val = sh → sh < shards → j < i.tables.val.length → Takes i us j x := by
    by_cases lt : sh < shards ∧ j < i.tables.val.length
    · obtain ⟨lt,lt'⟩ := lt
      let us : Std.Usize := Usize.ofNatCore sh (by scalar_tac)
      have val : us.val = sh := by simp [us]
      have at_ : i.tables.val[j]? = some i.tables.val[j] := List.getElem?_eq_getElem lt'
      generalize i.tables.val[j] = id at at_
      obtain ⟨sec,ni,align,first,s1,s2,s3,s4,order,_⟩ := h.scan j id at_
      obtain ⟨a,b,ha,hb,up,inside⟩ := order sh lt
      obtain ⟨p,ran,p_⟩ := index_place id
      rw [← p_] at s1 s2 s3
      obtain ⟨⟨own,long,offset⟩,part,_⟩ := shard_part_ends i.scans p us s1 (by rw [val]; exact ha) (by rw [val]; exact hb) up inside
      refine ⟨⟨p,own,long,first.val + offset.val,align,ni.val⟩,fun us' eq _ _ => ?_⟩
      obtain rfl : us' = us := UScalar.eq_of_val_eq (eq.trans val.symm)
      exact ⟨id,first,offset,ni,at_,p_,part,s4,rfl,s2,rfl,s3⟩
    · exact ⟨⟨0#usize,Slice.from [] (by simp),Slice.from [] (by simp),0,0#u64,0⟩,fun _ _ a b => absurd ⟨a,b⟩ lt⟩
  choose share takes using one
  have at_ (sh : Nat) (lt : sh < shards) (j : Nat) (lt' : j < i.tables.val.length) : ∃ us : Std.Usize, us.val = sh ∧ Takes i us j (share sh j) :=
    ⟨Usize.ofNatCore sh (by scalar_tac),by simp,takes sh j _ (by simp) lt lt'⟩
  refine ⟨share,fun sh lt j lt' => takes sh.val j sh rfl lt lt',fun sh lt sh' lt' j inside j' inside' ne => ?_,fun sh lt j inside => ?_⟩
  · obtain ⟨us,rfl,t⟩ := at_ sh lt j inside
    obtain ⟨us',rfl,t'⟩ := at_ sh' lt' j' inside'
    obtain ⟨id,sec,first,a,b,h1,h2,h3,h4,h5,up,most,start,_,len,_⟩ := share_inside t
    obtain ⟨id',sec',first',a',b',g1,g2,g3,g4,g5,up',most',start',_,len',_⟩ := share_inside t'
    rw [start,start',len,len']
    rcases Nat.lt_trichotomy j j' with less | rfl | less
    · have := h.apart j j' id sec first first' less h1 h2 h3 g3
      omega
    · rw [h1] at g1; cases g1
      rw [h2] at g2; cases g2
      rw [h3] at g3; cases g3
      obtain ⟨_,_,_,_,s,_,_,_,order,_⟩ := h.scan j id h1
      rw [h2] at s; cases s
      rcases Nat.lt_trichotomy us.val us'.val with less | same | less
      · have := order.le (show us.val + 1 ≤ us'.val by omega) (by omega) b a' h5 g4
        omega
      · exact absurd (by rw [same]) ne
      · have := order.le (show us'.val + 1 ≤ us.val by omega) (by omega) b' a g5 h4
        omega
    · have := h.apart j' j id' sec' first' first less g1 g2 g3 h3
      omega
  · obtain ⟨us,rfl,t⟩ := at_ sh lt j inside
    obtain ⟨id,sec,first,a,b,h1,h2,h3,h4,h5,up,most,start,_,len,_⟩ := share_inside t
    obtain ⟨_,_,_,_,s,_,_,s',_,le⟩ := h.scan j id h1
    rw [h2] at s; cases s
    rw [h3] at s'; cases s'
    rw [start,len]
    omega

#print axioms tabled_shares
end bald_layout_bin_merge_dedup
