import PeQueueCases
import PeQueueWalk
import RunMore

/-! A small link that has everything that `walk_ok` asks for, and Bald's walk over it. An object defines `m` and needs `a` and `d`, and `d` may be `a`
instead. A library has `a` and `b` in a member that needs `c`, and the default library has an import of `c`. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection RunForward
namespace PeQueueRust
open PeQueueCases
-- The two overflow modes need other lemmas.
set_option linter.unusedSimpArgs false

/-- The names, whose numbers are their places here. -/
def called : List String := ["a","b","c","d","m","__imp_c"]
def bytesOf (id : Nat) : List Nat := (called[id]?.getD "").toList.map (·.toNat)

def parsed (defines needs : List Std.Usize) (h : defines.length ≤ 9 := by decide) (k : needs.length ≤ 9 := by decide) : bald_pe_extract_steps.Parsed :=
  { symbols := ⟨few defines h,few needs k,few [],⟨none⟩,false,false⟩, libraries := few [], alternates := few [], anti_dependencies := few []
    requests_unloaded := false, suppresses := few [] }

def wanting : bald_pe_extract_steps.Parsed :=
  {parsed [4#usize] [0#usize,3#usize] with alternates := few [((Array.make 1#usize [100#u8]).to_slice,(3#usize,0#usize))]}
def giving : bald_pe_extract_steps.Parsed := parsed [0#usize,1#usize] [2#usize]
def importing : bald_pe_extract_steps.Parsed := parsed [5#usize,2#usize] []

/-- The loader puts the name that a member is loaded for first. -/
def given_ (m : Std.Usize × Std.U64) (reason : Std.Usize) : Loaded :=
  ⟨if m.1 = 0#usize then parsed [reason,0#usize,1#usize] [2#usize] (by simp) else parsed [reason,5#usize,2#usize] [] (by simp),none⟩

def little : PeQueue.World :=
  { file := fun _ => readsOf wanting none, member := fun m => if m.1 = 0 then readsOf giving none else readsOf importing none
    index := fun l => if l = 0 then [(0,(0,8)),(1,(0,8))] else if l = 1 then [(5,(1,8)),(2,(1,8))] else [] }

def errand : List PeQueue.Job := [.file 0,.library 0]

def spot_ : Place := ⟨little,fun _ => none,bytesOf,newsOf little errand⟩

def fetcher : Load Unit Loaded := ⟨⟨fun l => ok l⟩,fun _ m reason _ => ok (.Ok (given_ m reason),()),fun _ _ _ => ok (few [],())⟩

def shelf : core.ops.function.Fn Unit Std.Usize (Option bald_pe_library_index.LibraryIndex) :=
  let look (l : Std.Usize) : Result (Option bald_pe_library_index.LibraryIndex) :=
    ok (if l = 0#usize then some ⟨few [(0#usize,(0#usize,8#u64)),(1#usize,(0#usize,8#u64))],few [],few []⟩
      else if l = 1#usize then some ⟨few [(5#usize,(1#usize,8#u64)),(2#usize,(1#usize,8#u64))],few [],few []⟩ else none)
  ⟨⟨⟨fun _ l => look l⟩,fun _ l => do let r ← look l; ok (r,())⟩,fun _ l => look l⟩

def errands : Walk :=
  { symbol_count := 6#usize, defined := few [], command_line := few [.Object wanting,.Library 0#usize], deferred_libraries := (Array.make 1#usize [1#usize]).to_slice
    stage_two := (Array.make 1#usize [0#usize]).to_slice, fallbacks := true, banned := ⟨[]⟩, late_exports := ⟨[]⟩ }

/-- Bald sorts what is banned, of which there is none here. -/
theorem banned_order : core.slice.Slice.SortOrder (Pair.Insts.CoreCmpOrd (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdU64) core.cmp.OrdUsize)
    fun x y => decide (x.1.1.val < y.1.1.val ∨ x.1.1.val = y.1.1.val ∧ (x.1.2.val < y.1.2.val ∨ x.1.2.val = y.1.2.val ∧ x.2.val < y.2.val)) := by
  refine ⟨?_,fun a b h => ?_,fun a b c h g => ?_⟩
  · rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
    have part (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (compare x.val y.val) := rfl
    have part' (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
    have less (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.lt x y = decide (x.val < y.val) := rfl
    rcases Nat.lt_trichotomy a.val x.val with h | h | h <;> rcases Nat.lt_trichotomy b.val y.val with k | k | k <;>
      rcases Nat.lt_trichotomy c.val z.val with m | m | m <;>
      simp [core.tuple.PartialOrdPair.lt,core.tuple.PartialOrdPair.partial_cmp,liftFun2,part,part',less,compare_less,compare_more,h,k,m,
        show ∀ a b : Nat, a < b → ¬ b < a from fun _ _ => Nat.lt_asymm,show ∀ a b : Nat, a < b → b ≠ a from fun _ _ h => (Nat.ne_of_lt h).symm]
  · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · simp only [decide_eq_false_iff_not] at *; omega

/-- The names that were missed on the way. -/
theorem missed_sort {h} : bald_par.sort.unstable (liftFun2 core.cmp.impls.OrdUsize.cmp) (Slice.from [0#usize,3#usize,2#usize] h) =
    ok (Slice.from [0#usize,2#usize,3#usize] h) := numbers_sort (by decide) (by simp)

set_option maxRecDepth 100000 in
/-- **Bald's walk, run**: it loads both members. -/
theorem brought : ∃ out point rest, walk_with_optional shelf spelling fetcher .alone errands (Array.make 1#usize [2#usize]).to_slice ((),()) () none none =
    ok (.Ok (out,point),rest) ∧ out.order.val.map plainly = [(0,8),(1,8)] := by
  unfold walk_with_optional
  forward [empty_sort banned_order,one_sort,missed_sort,wrapping_times,size_times,alloc.vec.Vec.set,halfBy,doubleBy,List.resize,List.replicate,
    bald_archive_extract.DEFINED,bald_archive_extract.REFERENCED,bald_pe_extract_fresh.Fresh.of_command_line.MIN_SYMBOLS,
    bald_pe_extract_fresh.first_entries.MIN_ENTRIES,bald_pe_extract_fresh.rounds.FEW,bald_pe_extract_level.JOB,
    bald_pe_extract_level.WIDTH_BITS,bald_pe_extract_level.providers.NONE,bald_pe_extract_level.providers.OFFSET_BITS,
    bald_pe_extract_level.providers.SETTLED,bald_pe_extract_level.providers.SPILLED,take_objects.MIN_OBJECTS,take_run,take_run.MIN_MEMBERS,
    divide,max32,more,core.num.Usize.saturating_add,bald_par.Items.of,bald_par.Par.cut,bald_par.Cut.runs,bald_par.Adapts.adapted,
    bald_par.Runs.mapRuns,bald_par.Runs.items,bald_par.Items.all,errands,parsed,few,wanting,giving,importing,given_,fetcher,shelf]
  exact ⟨rfl,rfl⟩

/-- **What `walk_ok` takes for granted is true of this link.** -/
theorem all_hold : spot_.w.True (fun _ => False) ∧ (∀ i m, spot_.whole i = some m → False) ∧ List.Forall₂ (Enters spot_) errand errands.command_line.val ∧
    errands.fallbacks = true ∧ Once errand ∧ spot_.news = newsOf spot_.w errand ∧
    ∀ d : Drain Unit Unit Unit, d.banned = errands.banned → d.late_exports = errands.late_exports →
      Supplied spot_ spot_.key fetcher shelf spelling (fun _ _ => True) d := by
  have lists : PeQueue.Lists little := by
    intro l x h
    by_cases zero : l = 0
    · subst zero
      simp [little] at h
      rcases h with rfl | rfl <;> simp [little,readsOf,names,giving,parsed,few]
    by_cases one : l = 1
    · subst one
      simp [little] at h
      rcases h with rfl | rfl <;> simp [little,readsOf,names,importing,parsed,few]
    · simp [little,zero,one] at h
  have right : ∀ s (m : Std.Usize × Std.U64) reason, reason.val ∈ (little.member (plainly m)).defines → Right spot_ s (plainly m) (given_ m reason) := by
    intro s m reason mine
    -- The name that it is loaded for comes twice, and the rest is what the file has.
    have twice {file : PeQueue.Reads} (is : little.member (plainly m) = file) {f : bald_pe_extract_steps.Parsed} (own : f.anti_dependencies.val = [] ∧ f.alternates.val = [])
        (reads : readsOf f none = {file with defines := reason.val :: file.defines}) : Right spot_ s (plainly m) ⟨f,none⟩ :=
      ⟨own.1,by rw [own.2]; exact fun _ h => absurd h List.not_mem_nil,by
        show PeQueue.News _ _ (little.member _) (readsOf f none)
        rw [reads,is]
        exact ⟨⟨fun a h => (List.mem_cons.mp h).elim (fun e => e ▸ is ▸ mine) id,fun a h => .inl (List.mem_cons_of_mem _ h)⟩,.refl _ _,rfl⟩⟩
    by_cases zero : m.1 = 0#usize
    · have there : (plainly m).1 = 0 := by simp [plainly,zero]
      simp only [given_,zero,ite_true]
      exact twice (file := readsOf giving none) (by simp only [little,there,ite_true]) ⟨rfl,rfl⟩ rfl
    · have there : (plainly m).1 ≠ 0 := fun h => zero (by simp only [plainly] at h; scalar_tac)
      simp only [given_,zero,ite_false]
      exact twice (file := readsOf importing none) (by simp only [little,there,ite_false]) ⟨rfl,rfl⟩ rfl
  refine ⟨?_,by simp [spot_],?_,rfl,?_,rfl,fun d banned late => ⟨by rw [banned]; rfl,by rw [late]; rfl,?_,?_⟩⟩
  · exact fun l x h => ⟨lists l x h,id⟩
  · refine .cons (.object ⟨rfl,rfl,?_⟩ rfl) (.cons (.library 0#usize) .nil)
    intro x h
    simp [wanting,few] at h
    subst h
    exact (by decide +kernel : [100] = bytesOf 3)
  · intro a b i ha hb
    match a, b with
    | 0, 0 => rfl
    | 0, 1 | 1, _ => simp [errand] at ha hb
    | 0, b + 2 => simp [errand] at hb
    | a + 2, _ => simp [errand] at ha
  · intro slot o h
    cases same h
    by_cases zero : slot = 0#usize
    · subst zero
      exact ⟨rfl,fun _ => rfl,fun no => absurd rfl no,fun no => absurd rfl no,by simp [few,spot_,show bytesOf 0 ≠ bytesOf 1 by decide +kernel,show bytesOf 1 ≠ bytesOf 0 by decide +kernel],fun no => absurd rfl no⟩
    by_cases one : slot = 1#usize
    · subst one
      exact ⟨rfl,fun _ => rfl,fun no => absurd rfl no,fun no => absurd rfl no,by simp [few,spot_,show bytesOf 5 ≠ bytesOf 2 by decide +kernel,show bytesOf 2 ≠ bytesOf 5 by decide +kernel],fun no => absurd rfl no⟩
    · have a : slot.val ≠ 0 := fun h => zero (by scalar_tac)
      have b : slot.val ≠ 1 := fun h => one (by scalar_tac)
      simp [zero,one,spot_,little,a,b]
  · refine ⟨lists,fun _ _ _ _ => trivial,?_,?_⟩
    · intro s q l l' m reason fetching frontier x _ _ mine _ _ h
      cases same h
      exact ⟨trivial,fun y h => by cases same h; exact right _ _ _ mine⟩
    · intro s l l' members stop loaded _ _ _ _ h
      cases same h
      exact ⟨trivial,by simp [few]⟩

/-- **The example for `walk_ok`.** -/
theorem walked (wide : System.Platform.numBits = 64) : ∃ r, Walks spot_.w spot_.key ⟨[1],[0],[2]⟩ (errand.foldl (enter spot_.whole) (opening [])) r ∧
    r.loaded.filterMap spot_.member = [(0,8),(1,8)] := by
  obtain ⟨true_,given,enters,fallbacks,once,news,supplied⟩ := all_hold
  obtain ⟨out,point,rest,run,order⟩ := brought
  obtain ⟨r,walks,same_⟩ := walk_ok wide true_ given enters fallbacks once news (fun d _ => supplied d) trivial run
  exact ⟨r,walks,same_.symm.trans order⟩

#print axioms walked
end PeQueueRust
