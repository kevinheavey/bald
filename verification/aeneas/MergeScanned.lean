import MergeRecorded
import MergeBounds
import MergeJoined
import MergeParallel

/-! The parallel scan of a batch: a group of sections for each pair of neighbouring bounds, each with the
records that `scan_group` makes. Together they have the fragments of every section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_scan bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The bytes of `n` sections from number `first` on. -/
def bytesFrom (size : Nat → Nat) (first n : Nat) : Nat := ((List.range n).map fun j => size (first + j)).sum

theorem bytes_add (size : Nat → Nat) (first m n : Nat) : bytesFrom size first (m + n) = bytesFrom size first m + bytesFrom size (first + m) n := by
  unfold bytesFrom
  rw [List.range_add,List.map_append,List.sum_append,List.map_map]
  congr 2
  exact List.map_congr_left fun j _ => by simp [Nat.add_assoc]

/-- The sections of a batch, and how the scan cuts each. There is only one way to do that (`cut_unique`). -/
def Known_ (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : List bald_input_types.InputSectionId) (scans : Nat → List FragStage) (size : Nat → Nat) : Prop :=
  ∀ i, i < ids.length → ∃ id data strings unit, ids[i]? = some id ∧ Mergeable files id data strings unit ∧ data.val.length = size i ∧
    Cut data.val strings unit.val true (scans i) data.val.length

theorem bytes_within (size : Nat → Nat) {a b c d : Nat} (left : c ≤ a) (right : a + b ≤ c + d) : bytesFrom size a b ≤ bytesFrom size c d := by
  have one := bytes_add size c (a - c) (d - (a - c))
  have two := bytes_add size a b (c + d - (a + b))
  rw [show c + (a - c) = a by omega,show a - c + (d - (a - c)) = d by omega] at one
  rw [show b + (c + d - (a + b)) = d - (a - c) by omega] at two
  omega

theorem counts_within (size : Nat → Nat) : ∀ (counts : List Std.U32) (first : Nat), (∀ (i : Nat) (c : Std.U32), counts[i]? = some c → c.val ≤ size (first + i)) →
    (counts.map (·.val)).sum ≤ bytesFrom size first counts.length
  | [], _, _ => Nat.zero_le _
  | c :: counts, first, each => by
    have rest := counts_within size counts (first + 1) fun i c at_ => by
      have := each (i+1) c (by simpa using at_)
      rwa [show first + (i + 1) = first + 1 + i by omega] at this
    have here := each 0 c rfl
    have := bytes_add size first 1 counts.length
    have one : bytesFrom size first 1 = size first := by simp [bytesFrom]
    rw [List.length_cons,Nat.add_comm counts.length 1,this,one,List.map_cons,List.sum_cons]
    simp only [Nat.add_zero] at here
    omega

/-- The groups that cover the sections from `first` on. -/
structure Grouping (scans : Nat → List FragStage) (first n : Nat) (lists : List (List (List Rec))) (groups : List Group) : Prop where
  sorted : List.Forall₂ Sorted (lists.map List.flatten) groups
  listed : Listed scans first lists.flatten
  many : lists.flatten.length = n
  counted : (groups.flatMap (·.counts.val)).length = n
  counts : ∀ (i : Nat) (c : Std.U32), (groups.flatMap (·.counts.val))[i]? = some c → c.val = (scans (first + i)).length

/-- One group. -/
structure GroupOf (scans : Nat → List FragStage) (s e : Nat) (g : Group) : Prop where
  order : s ≤ e
  counted : g.counts.val.length = e - s
  gathered : Gathered scans s g.records.val g.counts.val
  lists : ∃ lists, lists.length = e - s ∧ Listed scans s lists ∧ Sorted lists.flatten g

theorem Listed.append {scans : Nat → List FragStage} {first : Nat} {a b : List (List Rec)} (one : Listed scans first a) (two : Listed scans (first + a.length) b) :
    Listed scans first (a ++ b) := by
  intro j l at_
  by_cases lt : j < a.length
  · rw [List.getElem?_append_left lt] at at_
    exact one j l at_
  · rw [List.getElem?_append_right (by omega)] at at_
    have := two _ l at_
    rwa [show first + a.length + (j - a.length) = first + j by omega] at this

theorem grouping_of (scans : Nat → List FragStage) : ∀ (groups : List Group) (b : Nat) (bounds : List Nat), bounds.length = groups.length →
    (∀ (j : Nat) (g : Group) (s e : Nat), groups[j]? = some g → (b :: bounds)[j]? = some s → (b :: bounds)[j+1]? = some e → GroupOf scans s e g) →
    ∀ last, (b :: bounds).getLast? = some last → ∃ lists, b ≤ last ∧ Grouping scans b (last - b) lists groups
  | [], b, bounds, len, each, last, eq => by
    obtain rfl : bounds = [] := List.eq_nil_of_length_eq_zero len
    obtain rfl : b = last := by simpa using eq
    exact ⟨[],Nat.le_refl _,.nil,fun j l at_ => by simp at at_,by simp,by simp,fun i c at_ => by simp at at_⟩
  | g :: groups, b, [], len, _, _, _ => by simp at len
  | g :: groups, b, e :: bounds, len, each, last, eq => by
    obtain ⟨lists,le,h⟩ := grouping_of scans groups e bounds (by simpa using len) (fun j g s e' hg hs he => each (j+1) g s e' (by simpa using hg) (by simpa using hs) (by simpa using he))
      last (by simpa using eq)
    obtain ⟨order,counted,gathered,own,many,listed,sorted⟩ := each 0 g b e rfl rfl rfl
    have total : last - b = (e - b) + (last - e) := by omega
    refine ⟨own :: lists,by omega,.cons sorted h.sorted,?_,?_,?_,fun i c at_ => ?_⟩
    · rw [List.flatten_cons]
      exact listed.append (by rw [many,show b + (e - b) = e by omega]; exact h.listed)
    · rw [List.flatten_cons,List.length_append,many,h.many,total]
    · rw [List.flatMap_cons,List.length_append,counted,h.counted,total]
    · rw [List.flatMap_cons] at at_
      by_cases lt : i < g.counts.val.length
      · rw [List.getElem?_append_left lt] at at_
        exact (gathered i c at_).1
      · rw [List.getElem?_append_right (by omega)] at at_
        have := h.counts _ c at_
        rwa [show e + (i - g.counts.val.length) = b + i by omega] at this

theorem all_some {I T : Type} {it : core.iter.traits.iterator.Iterator I (Option T)} : ∀ {xs : List (Option T)} {i : I} (acc : List T),
    core.iter.traits.iterator.Iterator.Yields it i xs → Gives (core.option.collectVec it i acc) fun o => ∀ v, o = some v → v.val.map some = acc.reverse.map some ++ xs
  | _, _, acc, .nil stop => by
    rw [core.option.collectVec.eq_1]
    simp only [stop,bind_ok,uncurry]
    split
    · refine Gives.ret fun v eq => ?_
      cases eq
      simp
    · exact fun _ no => by simp at no
  | _, _, acc, .cons (x := none) step rest => by
    rw [core.option.collectVec.eq_1]
    simp only [step,bind_ok,uncurry]
    exact Gives.ret fun v no => by cases no
  | _, _, acc, .cons (x := some x) step rest => by
    rw [core.option.collectVec.eq_1]
    simp only [step,bind_ok,uncurry]
    exact (all_some (x :: acc) rest).imp fun o h v eq => by rw [h v eq]; simp

theorem result_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem made {T F : Type} {fn : core.ops.function.FnMut F Unit T} : ∀ {n : Nat} {f : F}, Gives (alloc.vec.Vec.generate fn n f) fun xs => xs.length = n
  | 0, _ => Gives.ret rfl
  | n+1, _ => by
    unfold alloc.vec.Vec.generate
    exact Gives.step fun p _ => Gives.step fun tail ran => Gives.ret (by simp [made tail ran])

theorem scan_reusing_sound (hashable : Hashable (σ := σ)) (par : bald_par.Par) (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (ids : Slice bald_input_types.InputSectionId) (spare : alloc.vec.Vec (alloc.vec.Vec Rec)) (scans : Nat → List FragStage) (size : Nat → Nat)
    (short : ids.val.length < 2^32 - 1) (known : Known_ files ids.val scans size) (room : bytesFrom size 0 ids.val.length < 2^32)
    (sized_ : ∀ (i : Nat) s, ids.val[i]? = some s → ∃ z, section_size files s = ok z ∧ z.val < 2^32) :
    Gives (scan_reusing par files ids spare) fun r => ∀ g, r.1 = .Ok (some g) → ∃ lists, Grouping scans 0 ids.val.length lists g.groups.val ∧
      SumsOf (g.groups.val.flatMap (·.counts.val)) g.frag_start.val := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  unfold scan_reusing
  obtain ⟨sizes,long,at_size⟩ : ∃ sizes : List Std.U64, sizes.length = ids.val.length ∧ ∀ (i : Nat) s, ids.val[i]? = some s → ∃ z, section_size files s = ok z ∧ sizes[i]? = some z ∧ z.val < 2^32 := by
    choose! f hf using sized_
    exact ⟨ids.val.mapIdx f,by simp,fun i s at_ => ⟨f i s,(hf i s at_).1,by simp [at_],(hf i s at_).2⟩⟩
  have sums : (sizes.map (·.val)).sum ≤ ids.val.length * 2^32 := by
    have := List.sum_le_length_nsmul (sizes.map (·.val)) (2^32) fun x mx => by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
      obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mz
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨z',_,here,small⟩ := at_size i _ (List.getElem?_eq_getElem (by omega))
      rw [at_] at here
      cases here
      omega
    simpa [long] using this
  obtain ⟨bounds,run,cuts⟩ := group_bounds_sound files ids sizes (fun i s at_ => by obtain ⟨z,a,b,_⟩ := at_size i s at_; exact ⟨z,a,b⟩) (by have : 2^64 - 1 ≤ Std.U64.max := (by scalar_tac); omega) (by omega)
  simp only [run,bind_ok]
  have some_ : 0 < bounds.val.length := by obtain ⟨s,h,_⟩ := cuts.first; exact (List.getElem?_eq_some_iff.mp h).1
  have unit : (1#usize : Std.Usize).val = 1 := rfl
  obtain ⟨m,run,wraps,less⟩ := Straight.minusSize (alloc.vec.Vec.len bounds) 1#usize (by simp; omega)
  have less : m.val = bounds.val.length - 1 := by simpa using less
  simp only [run,wraps,lift,bind_ok]
  refine Gives.step fun spare1 resized => ?_
  have many : spare1.val.length = m.val := by
    simp only [alloc.vec.Vec.resize_with] at resized
    obtain ⟨xs,gen,rest⟩ := bound resized
    split at rest
    · have := (show _ = spare1 by simpa using rest)
      rw [← this]
      have := made xs gen
      simp
      omega
    · simp at rest
  obtain ⟨w,windows,eq_w⟩ : ∃ w, bald_par.Par.windows par (alloc.vec.Vec.deref bounds) 2#usize = ok w ∧ w = ⟨par,alloc.vec.Vec.deref bounds,2#usize⟩ := ⟨_,rfl,rfl⟩
  subst eq_w
  simp only [windows,bind_ok]
  refine Gives.step fun t taken => ?_
  obtain ⟨_,_,taken⟩ := bound taken
  obtain ⟨v,spare2⟩ := t
  obtain rfl : spare1 = v := by simp at taken; exact taken.1
  simp only [uncurry]
  have items : ParLaws.Gives (rayon.slice.windows.Windows.Insts.RayonIterParallelIteratorSharedDataSlice Std.Usize)
      (⟨par,alloc.vec.Vec.deref bounds,2#usize⟩ : rayon.slice.windows.Windows Std.Usize) (bald_par.windowsOf 2 (alloc.vec.Vec.deref bounds)) := ⟨_,rfl,ParLaws.of_all _ _⟩
  obtain ⟨par',zipped⟩ := ParLaws.zip_ok (left := rayon.slice.windows.Windows.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.Usize)
    (into := alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT (alloc.vec.Vec Rec)) (right := rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator (alloc.vec.Vec Rec))
    (z := spare1) (fun par => ⟨par,spare1⟩) items (fun _ => rfl)
  simp only [zipped,bind_ok]
  refine Gives.step fun m mapped => ?_
  obtain rfl := result_same mapped
  refine Gives.step fun r collected => ?_
  cases r with
  | Err e =>
    refine Gives.step fun cf branch => ?_
    obtain rfl := result_same branch
    refine Gives.step fun r1 from_ => Gives.ret fun g no => ?_
    obtain ⟨_,_,from_⟩ := bound from_
    have := result_same from_
    dsimp only at no
    rw [← this] at no
    cases no
  | Ok found =>
    refine Gives.step fun cf branch => ?_
    obtain rfl := result_same branch
    obtain ⟨size_,each_⟩ := each_at (ParLaws.collect_fine (ParLaws.gives_zip items (ParLaws.gives_vec par' spare1)) _ _ collected)
    refine Gives.step fun ii turned => ?_
    obtain rfl := result_same turned
    refine Gives.step fun o gathered => ?_
    have full : ∀ v, o = some v → v.val.map some = found.val := by
      simpa using all_some [] (core.iter.traits.iterator.Iterator.Yields.ofVec found) o (by
        obtain ⟨_,turned,gathered⟩ := bound gathered
        obtain rfl := result_same turned
        exact gathered)
    cases o with
    | none => exact Gives.ret fun g no => by cases no
    | some groups =>
      have full := full groups rfl
      have amount : bounds.val.length = groups.val.length + 1 := by
        have a := congrArg List.length full
        have b : (bald_par.windowsOf 2 (alloc.vec.Vec.deref bounds)).length = bounds.val.length - 1 := by simp [bald_par.windowsOf,alloc.vec.Vec.deref]
        simp only [List.length_map,List.length_zip,b,many,less] at a size_
        omega
      have end_ : ∀ e ∈ bounds.val, e.val ≤ ids.val.length := by
        intro e me
        obtain ⟨l,hl,vl⟩ := cuts.last
        obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp me
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
        rw [List.getLast?_eq_getElem?] at hl
        obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp hl
        rcases Nat.lt_or_ge i (bounds.val.length - 1) with less_ | more
        · have := (List.pairwise_iff_getElem.mp cuts.rising) i (bounds.val.length - 1) lt lt' less_
          rw [eq,eq'] at this
          omega
        · obtain rfl : i = bounds.val.length - 1 := by omega
          rw [← vl,← eq',eq]
      have group (j : Nat) (g : Group) (s e : Std.Usize) (hg : groups.val[j]? = some g) (hs : bounds.val[j]? = some s) (he : bounds.val[j+1]? = some e) :
          GroupOf scans s.val e.val g := by
        have lt := (List.getElem?_eq_some_iff.mp hg).1
        obtain ⟨records,hr⟩ : ∃ x, spare1.val[j]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
        have pair : ((alloc.vec.Vec.deref bounds).val.drop j).take 2 = [s,e] := by
          have a := (List.getElem?_eq_some_iff.mp hs)
          have b := (List.getElem?_eq_some_iff.mp he)
          obtain ⟨la,ea⟩ := a
          obtain ⟨lb,eb⟩ := b
          have same_ : (alloc.vec.Vec.deref bounds).val = bounds.val := by simp [alloc.vec.Vec.deref]
          rw [same_,List.drop_eq_getElem_cons la,List.drop_eq_getElem_cons lb,ea,eb]
          rfl
        obtain ⟨win,hw,vw⟩ : ∃ win, (bald_par.windowsOf 2 (alloc.vec.Vec.deref bounds))[j]? = some win ∧ win.val = [s,e] := by
          have lt_ : j < (alloc.vec.Vec.deref bounds).val.length + 1 - 2 := by simp [alloc.vec.Vec.deref]; omega
          have here := List.getElem?_eq_getElem (l := bald_par.windowsOf 2 (alloc.vec.Vec.deref bounds)) (i := j) (by simpa [bald_par.windowsOf] using lt_)
          refine ⟨_,here,?_⟩
          rw [← pair]
          simp [bald_par.windowsOf]
        obtain ⟨y,hy,ran⟩ := each_ j (win,records) (by rw [List.getElem?_zip_eq_some]; exact ⟨hw,hr⟩)
        have found_ : found.val[j]? = some (some g) := by rw [← full,List.getElem?_map,hg]; rfl
        rw [List.getElem?_map,found_] at hy
        cases hy
        have order : s.val ≤ e.val := by
          obtain ⟨la,ea⟩ := List.getElem?_eq_some_iff.mp hs
          obtain ⟨lb,eb⟩ := List.getElem?_eq_some_iff.mp he
          have := (List.pairwise_iff_getElem.mp cuts.rising) j (j+1) la lb (Nat.lt_succ_self j)
          rw [ea,eb] at this
          omega
        have within := end_ e (List.mem_of_getElem? he)
        have get0 : Slice.index_usize win 0#usize = ok s := by simp [Slice.index_usize,vw]
        have get1 : Slice.index_usize win 1#usize = ok e := by simp [Slice.index_usize,vw]
        have ran : scan_group files ids ⟨s,e⟩ records = ok (.Ok (some g)) := by
          have ran : (do let i ← Slice.index_usize win 0#usize; let i1 ← Slice.index_usize win 1#usize; scan_group files ids ⟨i,i1⟩ records) = ok (.Ok (some g)) := ran
          simpa only [get0,get1,bind_ok] using ran
        obtain ⟨r,run',o,is,post⟩ := scan_group_sound hashable files ids s e order (by omega) scans size (fun i _ lt => by
          obtain ⟨id,data,strings,unit,a,b,c,cut⟩ := known i (by omega)
          exact ⟨id,data,strings,unit,a,b,c,fun st other => cut_unique b.some_ other cut⟩)
          (Nat.lt_of_le_of_lt (bytes_within size (Nat.zero_le _) (by omega)) room) records
        rw [run'] at ran
        have := result_same ran
        rw [is] at this
        cases this
        obtain ⟨a,b,c⟩ := post g rfl
        exact ⟨order,a,b,c⟩
      obtain ⟨zero,hz,vz⟩ := cuts.first
      obtain ⟨last,hl,vl⟩ := cuts.last
      obtain ⟨rest,shape⟩ : ∃ rest, bounds.val = zero :: rest := by
        cases h : bounds.val with
        | nil => rw [h] at hz; cases hz
        | cons a l => rw [h] at hz; cases hz; exact ⟨l,rfl⟩
      obtain ⟨lists,_,grouping⟩ := grouping_of scans groups.val zero.val (rest.map (·.val)) (by rw [shape] at amount; simpa using amount) (fun j g s e hg hs he => by
        have at_ (i : Nat) (x : Nat) (h : (zero.val :: rest.map (·.val))[i]? = some x) : ∃ y, bounds.val[i]? = some y ∧ y.val = x := by
          rw [← List.map_cons,← shape,List.getElem?_map] at h
          exact Option.map_eq_some_iff.mp h
        obtain ⟨s',hs',rfl⟩ := at_ j s hs
        obtain ⟨e',he',rfl⟩ := at_ (j+1) e he
        exact group j g s' e' hg hs' he') last.val (by rw [← List.map_cons,← shape,List.getLast?_map,hl]; rfl)
      rw [vz,vl,Nat.sub_zero] at grouping
      have few : ((groups.val.flatMap (·.counts.val)).map (·.val)).sum ≤ bytesFrom size 0 ids.val.length := by
        have := counts_within size (groups.val.flatMap (·.counts.val)) 0 fun i c at_ => by
          rw [grouping.counts i c at_]
          have lt := (List.getElem?_eq_some_iff.mp at_).1
          rw [grouping.counted] at lt
          obtain ⟨_,_,_,_,_,_,c,cut⟩ := known (0 + i) (by omega)
          rw [← c]
          exact cut.few
        rwa [grouping.counted] at this
      have total : (alloc.vec.Vec.deref groups).val = groups.val := by simp [alloc.vec.Vec.deref]
      refine Gives.step fun g made_ => Gives.ret fun g' eq => ?_
      cases eq
      unfold Grouped.new at made_
      obtain ⟨starts,run',sums_⟩ := frag_starts_sound (alloc.vec.Vec.deref groups) (Slice.len ids) (by rw [total]; omega) (by rw [total,grouping.counted]; omega) (by simp; omega)
      rw [total] at sums_
      simp only [run',bind_ok] at made_
      have := result_same made_
      subst this
      exact ⟨lists,grouping,sums_⟩

#print axioms scan_reusing_sound
end bald_layout_bin_merge_dedup
