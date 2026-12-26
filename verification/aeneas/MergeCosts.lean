import MergeScanned

/-! What the records of a batch take in its shards: their bytes, and a gap for the alignment of each. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- Where each record of the lists is from. -/
theorem Listed.origin {scans : Nat → List FragStage} {first : Nat} {lists : List (List Rec)} (h : Listed scans first lists) {r : Rec} (mr : r ∈ lists.flatten) :
    ∃ j k f, j < lists.length ∧ (scans (first + j))[k]? = some f ∧ RecordOf (first + j) (scans (first + j)) k f r := by
  obtain ⟨l,ml,mr⟩ := List.mem_flatten.mp mr
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp ml
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp mr
  obtain ⟨size,each⟩ := h j l at_
  have lt := (List.getElem?_eq_some_iff.mp here).1
  have found := List.getElem?_eq_getElem (l := scans (first + j)) (i := k) (by omega)
  obtain ⟨r',here',rec_⟩ := each k _ found
  rw [here] at here'
  cases here'
  exact ⟨j,k,_,(List.getElem?_eq_some_iff.mp at_).1,found,rec_⟩

theorem start_sum (st : List FragStage) : ∀ k, startOf st k = ((st.take k).map (·.len.val)).sum
  | 0 => rfl
  | k+1 => by
    rw [List.take_add_one,List.map_append,List.sum_append,← start_sum st k]
    cases h : st[k]? with
    | none => simp [startOf,h]
    | some f => simp [startOf,h]

theorem cost_most (inputs : Inputs) {most : Nat} (even : ∀ al ∈ inputs.align.val, al.val ≤ most) (r : Rec) : cost inputs r ≤ r.len.val + most := by
  unfold cost
  cases h : inputs.align.val[r.input.val]? with
  | none => simp
  | some al => have := even al (List.mem_of_getElem? h); simpa using this

theorem costs_most (inputs : Inputs) {most : Nat} (even : ∀ al ∈ inputs.align.val, al.val ≤ most) : ∀ rs : List Rec,
    (rs.map (cost inputs)).sum ≤ (rs.map (·.len.val)).sum + rs.length * most
  | [] => by simp
  | r :: rs => by
    have rest := costs_most inputs even rs
    have one := cost_most inputs even r
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The records of a section have its bytes, and each has one at least. -/
theorem Listed.costs {scans : Nat → List FragStage} {size : Nat → Nat} (inputs : Inputs) {most : Nat} (even : ∀ al ∈ inputs.align.val, al.val ≤ most) :
    ∀ {lists : List (List Rec)} {first : Nat}, Listed scans first lists →
    (∀ j, j < lists.length → startOf (scans (first + j)) (scans (first + j)).length = size (first + j) ∧ (scans (first + j)).length ≤ size (first + j)) →
    (lists.flatten.map (cost inputs)).sum ≤ bytesFrom size first lists.length * (1 + most)
  | [], _, _, _ => by simp
  | l :: lists, first, h, cut => by
    have rest := Listed.costs inputs even (lists := lists) (first := first + 1) (fun j l' at_ => by
      have := h (j+1) l' (by simpa using at_)
      rwa [show first + (j + 1) = first + 1 + j by omega] at this) (fun j lt => by
      have := cut (j+1) (by simpa using lt)
      rwa [show first + (j + 1) = first + 1 + j by omega] at this)
    obtain ⟨size_,each⟩ := h 0 l rfl
    obtain ⟨whole,few⟩ := cut 0 (by simp)
    rw [Nat.add_zero] at size_ each whole few
    have lens : l.map (·.len.val) = (scans first).map (·.len.val) := by
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_map,List.getElem?_map]
      by_cases lt : k < l.length
      · have found := List.getElem?_eq_getElem (l := scans first) (i := k) (by omega)
        obtain ⟨r,here,_,_,staged,_⟩ := each k _ found
        rw [found,here]
        simp only [Option.map_some,Option.some.injEq]
        rw [← staged]
        rfl
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
        rfl
    have total := start_sum (scans first) (scans first).length
    rw [List.take_length,whole,← lens] at total
    have own := costs_most inputs even l
    have := bytes_add size first 1 lists.length
    have one : bytesFrom size first 1 = size first := by simp [bytesFrom]
    rw [List.length_cons,Nat.add_comm lists.length 1,this,one,List.flatten_cons,List.map_append,List.sum_append]
    have := Nat.mul_le_mul_right most (size_ ▸ few : l.length ≤ size first)
    rw [Nat.add_mul,Nat.mul_add (size first),Nat.mul_one]
    omega

/-- The sort by shard only moves the records. -/
theorem Sorted.perm {records : List Rec} {g : Group} (h : Sorted records g) : g.records.val.Perm records := by
  have size := h.size
  choose f hf using fun i : Fin records.length => h.from_ i.isLt
  have small (i : Fin records.length) : f i < records.length := by
    obtain ⟨x,at_,_⟩ := hf i
    exact (List.getElem?_eq_some_iff.mp at_).1
  let σ (i : Fin records.length) : Fin records.length := ⟨f i,small i⟩
  have inj : Function.Injective σ := by
    intro a b eq
    have eq : f a = f b := congrArg Fin.val eq
    obtain ⟨x,ax,wx⟩ := hf a
    obtain ⟨y,ay,wy⟩ := hf b
    rw [eq,ay] at ax
    cases ax
    rw [eq,wy] at wx
    exact Fin.ext wx.symm
  have moved : g.records.val = List.ofFn (records.get ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)) := by
    refine List.ext_getElem? fun i => ?_
    by_cases lt : i < records.length
    · obtain ⟨x,at_,where_⟩ := hf ⟨i,lt⟩
      have here := h.placed _ x at_
      rw [where_] at here
      rw [here,List.getElem?_ofFn,dite_eq_left lt]
      have := (List.getElem?_eq_some_iff.mp at_).2
      simp [σ,this]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simpa using lt)]
  rw [moved]
  exact (Equiv.Perm.ofFn_comp_perm _ _).trans (by rw [List.ofFn_get])

theorem shard_part {g : Group} {s : Std.Usize} : Gives (Group.shard g s) fun run => run.val.Sublist g.records.val := by
  unfold Group.shard
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => fun out ran => ?_
  obtain ⟨_,_,eq⟩ := vec_range out ran
  rw [eq]
  exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

/-- The records of one shard. -/
def shardRecs (sh : Nat) (rs : List Rec) : List Rec := rs.filter fun r => shardOfRec r = sh

/-- Every record is in one shard at most. -/
theorem shards_cost (f : Rec → Nat) (rs : List Rec) (n : Nat) : ((List.range n).map fun sh => ((shardRecs sh rs).map f).sum).sum ≤ (rs.map f).sum := by
  have once (r : Rec) : ∀ n, ((List.range n).map fun sh => if shardOfRec r = sh then f r else 0).sum = if shardOfRec r < n then f r else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split <;> split <;> split <;> omega
  have add (g h : Nat → Nat) : ∀ l : List Nat, (l.map fun x => g x + h x).sum = (l.map g).sum + (l.map h).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction rs with
  | nil => simp [shardRecs]
  | cons r rs ih =>
    have split_ (sh : Nat) : ((shardRecs sh (r :: rs)).map f).sum = (if shardOfRec r = sh then f r else 0) + ((shardRecs sh rs).map f).sum := by
      unfold shardRecs
      rw [List.filter_cons]
      by_cases h : shardOfRec r = sh <;> simp [h]
    simp only [split_,add,once,List.map_cons,List.sum_cons]
    split <;> omega

/-- A shard has a run in each group. -/
theorem runs_of (inputs : Inputs) (sh : Std.Usize) (small : sh.val < 32) : ∀ {records : List (List Rec)} {groups : List Group}, List.Forall₂ Sorted records groups →
    ∃ runs : List (Slice Rec), List.Forall₂ (fun g run => Group.shard g sh = ok run) groups runs ∧
      ((runs.flatMap (·.val)).map (cost inputs)).sum ≤ ((shardRecs sh.val records.flatten).map (cost inputs)).sum
  | _, _, .nil => ⟨[],.nil,by simp [shardRecs]⟩
  | _, _, .cons (l₁ := l) (b := g) one rest => by
    obtain ⟨runs,all_,le⟩ := runs_of inputs sh small rest
    obtain ⟨run,ran,mine⟩ := shard_run one sh small
    refine ⟨run :: runs,.cons ran all_,?_⟩
    have whole : shardRecs sh.val run.val = run.val := List.filter_eq_self.mpr fun x mx => by simpa using ((mine x).mp mx).2
    have part : (run.val).Sublist (shardRecs sh.val g.records.val) := by rw [← whole]; exact (shard_part run ran).filter _
    have a := (part.map (cost inputs)).sum_le_sum fun _ _ => Nat.zero_le _
    have b := ((one.perm.filter fun r => shardOfRec r = sh.val).map (cost inputs)).sum_eq
    unfold shardRecs at a le ⊢
    simp only [List.flatMap_cons,List.flatten_cons,List.filter_append,List.map_append,List.sum_append]
    omega

#print axioms Listed.costs
#print axioms shards_cost
#print axioms runs_of
end bald_layout_bin_merge_dedup
