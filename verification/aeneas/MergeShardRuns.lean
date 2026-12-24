import MergeShardEnds
import MergeExactEnds
import MergeSections

/-! That all shards of the merged sections are filled, with one array of result
words. A store in the model says which word is there at the end, so the proof
first collects the words that the loops write and then runs them on the array
with these words. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

/-- The states of a run, and what each step leaves behind. -/
theorem trace {St W : Type} {Good : Nat → St → Prop} {Step : Nat → St → St → W → Prop}
    (next : ∀ k s, Good k s → ∃ s' w, Step k s s' w ∧ Good (k+1) s') (s : St) (good : Good 0 s) :
    ∃ (t : Nat → St) (w : Nat → W), t 0 = s ∧ ∀ k, Good k (t k) ∧ Step k (t k) (t (k+1)) (w k) := by
  choose f w step after using next
  let run (k : Nat) : {s // Good k s} := Nat.rec ⟨s,good⟩ (fun k p => ⟨f k p.1 p.2,after k p.1 p.2⟩) k
  exact ⟨fun k => (run k).1,fun k => w k (run k).1 (run k).2,rfl,fun k => ⟨(run k).2,step k (run k).1 (run k).2⟩⟩

/-- Windows that do not overlap can all be filled at once. -/
theorem fill_windows {ι α : Type} (blank : α) (count : Nat) (start : ι → Nat) (w : ι → List α)
    (apart : ∀ i j, w i ≠ [] → w j ≠ [] → i ≠ j → start i + (w i).length ≤ start j ∨ start j + (w j).length ≤ start i)
    (inside : ∀ i, w i ≠ [] → start i + (w i).length ≤ count) :
    ∃ l : List α, l.length = count ∧ ∀ i, w i ≠ [] → (l.drop (start i)).take (w i).length = w i := by
  classical
  refine ⟨(List.range count).map fun p =>
    if h : ∃ i, start i ≤ p ∧ p < start i + (w i).length then (w h.choose)[p - start h.choose]?.getD blank else blank,by simp,fun i some_ => ?_⟩
  have most := inside i some_
  refine List.ext_getElem (by simp only [List.length_take,List.length_drop,List.length_map,List.length_range]; omega) fun k one two => ?_
  rw [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range]
  have h : ∃ j, start j ≤ start i + k ∧ start i + k < start j + (w j).length := ⟨i,by omega,by omega⟩
  rw [dite_eq_left h]
  have same : h.choose = i := by
    by_contra ne
    obtain ⟨low,high⟩ := h.choose_spec
    have some' : w h.choose ≠ [] := fun no => by rw [no] at high; simp at high; omega
    rcases apart _ _ some' some_ ne with le | le <;> omega
  rw [same,Nat.add_sub_cancel_left,List.getElem?_eq_getElem two]
  rfl

/-- The merge of each table in one shard returns for the words of its window. -/
structure Fills {M α : Type} (make : Slice α → SectionMerge M) (count : Nat) (share : Nat → Share) (good : Nat → M × List Std.U64 → Prop) : Prop where
  merge : ∀ k < count, ∀ (m : M) (ends : List Std.U64), good k (m,ends) → (share k).own.val ≠ [] → ∃ (window : List α) (top top1 : Std.U64) (m1 : M),
    window.length = (share k).own.val.length ∧ ends[(share k).output]? = some top ∧ good (k+1) (m1,ends.set (share k).output top1) ∧
    ∀ (results : Slice α) (start slot : Std.Usize), start.val = (share k).start → slot.val = (share k).output →
      (share k).start + window.length ≤ results.val.length → (results.val.drop (share k).start).take window.length = window →
      (make results).merge m slot ((share k).own,(share k).long) (share k).section start (share k).align top = ok (top1,m1)
  skip : ∀ k < count, ∀ s, good k s → (share k).own.val = [] → good (k+1) s
  stop : ∀ k ≥ count, ∀ s, good k s → good (k+1) s

theorem shards_end {M α : Type} (blank : α) {n : Std.Usize} {make : Slice α → SectionMerge M} {i : ShardInputs n} {shards total : Nat}
    {share : Nat → Nat → Share} {good : Nat → Nat → M × List Std.U64 → Prop} (fills : ∀ sh < shards, Fills make i.tables.val.length (share sh) (good sh))
    (takes : ∀ sh : Std.Usize, sh.val < shards → ∀ j < i.tables.val.length, Takes i sh j (share sh.val j))
    (apart : ∀ sh < shards, ∀ sh' < shards, ∀ j < i.tables.val.length, ∀ j' < i.tables.val.length, (sh,j) ≠ (sh',j') →
      (share sh j).own.val ≠ [] → (share sh' j').own.val ≠ [] → (share sh j).start + (share sh j).own.val.length ≤ (share sh' j').start ∨
        (share sh' j').start + (share sh' j').own.val.length ≤ (share sh j).start)
    (inside : ∀ sh < shards, ∀ j < i.tables.val.length, (share sh j).start + (share sh j).own.val.length ≤ total) (small : total ≤ Std.Usize.max)
    (ends aligns : Nat → Slice Std.U64) (names : ∀ sh, (aligns sh).val.length = (ends sh).val.length)
    (named : ∀ sh < shards, ∀ j < i.tables.val.length, (share sh j).output < (ends sh).val.length)
    (m : Nat → M) (start : ∀ sh < shards, good sh 0 (m sh,(ends sh).val)) :
    ∃ results : Slice α, results.val.length = total ∧ ∀ sh : Std.Usize, sh.val < shards →
      Ends (merge_shard (make results) sh i (ends sh.val) (aligns sh.val) (m sh.val)) fun r => good sh.val i.tables.val.length (r.2.2,r.1.val) := by
  have run (sh : Nat) (lt : sh < shards) := trace (W := List α) (Good := good sh)
    (Step := fun k s s' w => k < i.tables.val.length → ((share sh k).own.val = [] ∧ w = [] ∧ s' = s) ∨ ((share sh k).own.val ≠ [] ∧
      w.length = (share sh k).own.val.length ∧ ∃ top top1, s.2[(share sh k).output]? = some top ∧ s'.2 = s.2.set (share sh k).output top1 ∧
        ∀ (results : Slice α) (start slot : Std.Usize), start.val = (share sh k).start → slot.val = (share sh k).output →
          (share sh k).start + w.length ≤ results.val.length → (results.val.drop (share sh k).start).take w.length = w →
          (make results).merge s.1 slot ((share sh k).own,(share sh k).long) (share sh k).section start (share sh k).align top = ok (top1,s'.1)))
    (fun k s here => by
      by_cases inside : k < i.tables.val.length
      · by_cases none_ : (share sh k).own.val = []
        · exact ⟨s,[],fun _ => .inl ⟨none_,rfl,rfl⟩,(fills sh lt).skip k inside s here none_⟩
        · obtain ⟨w,top,top1,m1,size,at_,after,ran⟩ := (fills sh lt).merge k inside s.1 s.2 here none_
          exact ⟨(m1,s.2.set (share sh k).output top1),w,fun _ => .inr ⟨none_,size,top,top1,at_,rfl,ran⟩,after⟩
      · exact ⟨s,[],fun lt => absurd lt inside,(fills sh lt).stop k (by omega) s here⟩) (m sh,(ends sh).val) (start sh lt)
  have : Nonempty M := ⟨m 0⟩
  choose! t w first each using run
  let used (p : Nat × Nat) : Prop := p.1 < shards ∧ p.2 < i.tables.val.length
  classical
  let words (p : Nat × Nat) : List α := if used p then w p.1 p.2 else []
  have is (p : Nat × Nat) (some_ : words p ≠ []) : used p ∧ words p = w p.1 p.2 ∧ (share p.1 p.2).own.val ≠ [] ∧
      (words p).length = (share p.1 p.2).own.val.length := by
    dsimp only [words] at some_ ⊢
    split at some_
    · rename_i u
      rw [ite_eq_left u]
      rcases (each p.1 u.1 p.2).2 u.2 with ⟨_,no,_⟩ | ⟨some',size,_⟩
      · exact absurd no some_
      · exact ⟨u,rfl,some',size⟩
    · exact absurd rfl some_
  obtain ⟨l,size,windows⟩ := fill_windows blank total (fun p : Nat × Nat => (share p.1 p.2).start) words
    (fun p q sp sq ne => by
      obtain ⟨u,_,a,b⟩ := is p sp
      obtain ⟨u',_,a',b'⟩ := is q sq
      rw [b,b']
      exact apart p.1 u.1 q.1 u'.1 p.2 u.2 q.2 u'.2 ne a a')
    (fun p sp => by
      obtain ⟨u,_,_,b⟩ := is p sp
      rw [b]
      exact inside p.1 u.1 p.2 u.2)
  obtain ⟨results,results_⟩ : ∃ results : Slice α, results.val = l := ⟨Slice.from l (by rw [size]; exact small),by simp⟩
  refine ⟨results,by rw [results_,size],fun sh lt => ?_⟩
  have ran := merge_shard_ends (inst := make results) (sh := sh) (i := i)
    (able := fun k m' ends' => k ≤ i.tables.val.length ∧ (m',ends') = t sh.val k) ⟨?_,?_⟩ (ends sh.val) (aligns sh.val) (names _)
    (fun j lt' => ⟨_,takes sh lt j lt',(Nat.le_add_right _ _).trans ((inside sh.val lt j lt').trans small),named sh.val lt j lt'⟩) (m sh.val)
    ⟨Nat.zero_le _,(first sh.val lt).symm⟩
  · obtain ⟨r,ran,_,same⟩ := ran
    exact ⟨r,ran,by dsimp only; rw [same]; exact (each sh.val lt _).1⟩
  · rintro k m' ends' x start slot top ⟨_,same⟩ tx some_ start_ slot_ top_
    have lt' : k < i.tables.val.length := by
      obtain ⟨id,_,_,_,at_,_⟩ := tx
      exact (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl := takes_same tx (takes sh lt k lt')
    rcases (each sh.val lt k).2 lt' with ⟨no,_⟩ | ⟨_,long,top',top1,at_,set_,go⟩
    · exact absurd no some_
    · rw [← same] at at_ set_ go
      dsimp only at at_ set_ go
      rw [← slot_,top_] at at_
      cases at_
      have u : used (sh.val,k) := ⟨lt,lt'⟩
      have window := windows (sh.val,k) (by
        dsimp only [words]
        rw [ite_eq_left u]
        intro no
        rw [no] at long
        exact some_ (List.length_eq_zero_iff.mp long.symm))
      dsimp only [words] at window
      rw [ite_eq_left u] at window
      refine ⟨_,go results start slot start_ slot_ (by rw [long,results_,size]; exact inside sh.val lt k lt') (by rw [results_]; exact window),lt',?_⟩
      dsimp only
      rw [slot_,← set_]
  · rintro k m' ends' x ⟨_,same⟩ tx none_
    have lt' : k < i.tables.val.length := by
      obtain ⟨id,_,_,_,at_,_⟩ := tx
      exact (List.getElem?_eq_some_iff.mp at_).1
    obtain rfl := takes_same tx (takes sh lt k lt')
    rcases (each sh.val lt k).2 lt' with ⟨_,_,stay⟩ | ⟨some_,_⟩
    · exact ⟨lt',by rw [stay]; exact same⟩
    · exact absurd none_ some_

/-! ## The two kinds of tables -/

/-- The sum of `f` over the tables from the k-th on. -/
def later (f : Nat → Nat) (count k : Nat) : Nat := (((List.range count).drop k).map f).sum

theorem later_step (f : Nat → Nat) {count k : Nat} (lt : k < count) : later f count k = f k + later f count (k+1) := by
  unfold later
  rw [List.drop_eq_getElem_cons (by simpa using lt)]
  simp

theorem later_stop (f : Nat → Nat) {count k : Nat} (ge : count ≤ k) : later f count k = 0 := by
  unfold later
  rw [List.drop_of_length_le (by simpa using ge)]
  rfl

/-- What the loops need of a share, whose fragments take at most `cost` bytes. -/
def Whole (data : Nat → Slice Std.U8) (x : Share) (cost : Nat) : Prop := (∃ k, x.align.val = 2^k) ∧ x.own.val.length + 8 ≤ Std.Usize.max ∧
  ∃ size : FragScan → Nat, Cuts (data x.section.val) x.long size x.own.val ∧ left_over size x.align.val x.own.val 0 ≤ cost

/-- Before table k, every output name has room for the fragments that are left. -/
def Unspent {T S : Type} (able : T → Nat → Prop) (open_ : S → Nat → Prop) (names count : Nat) (size cost : Nat → Nat) (k : Nat)
    (s : Tables T S × List Std.U64) : Prop :=
  s.2.length = names ∧ ∀ v < names, able (s.1.table v) (later size count k) ∧ open_ (s.1.sink v) (later size count k) ∧
    ∃ top, s.2[v]? = some top ∧ top.val + later cost count k < 2^63

theorem fewer {T : Type} {able : T → Nat → Prop} (down : ∀ t n, able t (n+1) → able t n) (t : T) {a : Nat} : ∀ d, able t (d + a) → able t a
  | 0, h => by simpa using h
  | d+1, h => fewer down t d (down _ _ (by rwa [Nat.add_right_comm] at h))

theorem window_ok {α : Type} (l : Slice α) (start count : Nat) (inside : start + count ≤ l.val.length) :
    ∃ w, window l start count = ok w ∧ w.val = (l.val.drop start).take count := by
  unfold window
  rw [ite_eq_left inside]
  exact ⟨_,rfl,by simp⟩

theorem not_one {align : Std.U64} (pow : ∃ k, align.val = 2^k) : (decide (align.val ≠ 1) = false → align.val = 1) ∧
    (decide (align.val ≠ 1) = true → 1 < align.val) := by
  obtain ⟨k,eq⟩ := pow
  have : 0 < align.val := by rw [eq]; positivity
  constructor
  · intro h; simpa using h
  · intro h; have : align.val ≠ 1 := by simpa using h
    omega

/-- One loop, as `Fills` needs it. -/
theorem roomy_fills {T S α : Type} {able : T → Nat → Prop} {open_ : S → Nat → Prop} (down : ∀ t n, able t (n+1) → able t n)
    (down' : ∀ s n, open_ s (n+1) → open_ s n) {names count : Nat} {share : Nat → Share} {cost : Nat → Nat} (named : ∀ k < count, (share k).output < names)
    {loop : Share → T → Slice α → Std.U64 → S → Result (T × Std.U64 × S)} {make : Slice α → SectionMerge (Tables T S)}
    (is : ∀ results m slot (x : Share) start top, (make results).merge m slot (x.own,x.long) x.section start x.align top = (do
      let out ← window results start.val x.own.val.length
      let (t,top1,s) ← loop x (m.table slot.val) out top (m.sink slot.val)
      ok (top1,m.put slot.val t s)))
    (runs : ∀ k < count, ∀ (t : T) (top : Std.U64) (s : S) (d : Nat), able t ((share k).own.val.length + d) → open_ s ((share k).own.val.length + d) →
      top.val + cost k < 2^63 → ∃ output : Slice α, output.val.length = (share k).own.val.length ∧
        Ends (loop (share k) t output top s) fun r => able r.1 d ∧ r.2.1.val ≤ top.val + cost k ∧ open_ r.2.2 d) :
    Fills make count share (Unspent able open_ names count (fun k => (share k).own.val.length) cost) := by
  refine ⟨fun k lt m ends good some_ => ?_,fun k lt s good none_ => ?_,fun k ge s good => ?_⟩
  · obtain ⟨long,good⟩ := good
    dsimp only at long good
    have out := named k lt
    obtain ⟨tab,more,top,at_,budget⟩ := good _ out
    have sizes := later_step (fun k => (share k).own.val.length) lt
    have costs := later_step cost lt
    rw [sizes] at tab more
    obtain ⟨output,size,⟨t1,top1,s1⟩,ran,tab1,most,more1⟩ := runs k lt _ top _ _ tab more (by omega)
    dsimp only at tab1 more1 most
    refine ⟨output.val,top,top1,m.put (share k).output t1 s1,size,at_,⟨by simpa using long,fun v inside => ?_⟩,
      fun results start slot start_ slot_ fits same => ?_⟩
    · by_cases eq : v = (share k).output
      · subst eq
        refine ⟨by simpa [Tables.put] using tab1,by simpa [Tables.put] using more1,top1,?_,by omega⟩
        dsimp only
        rw [List.getElem?_set_self (by omega)]
      · obtain ⟨tab,more,top,at_,budget⟩ := good v inside
        rw [sizes] at tab more
        refine ⟨by simpa [Tables.put,eq] using fewer down _ _ tab,by simpa [Tables.put,eq] using fewer down' _ _ more,top,?_,by omega⟩
        dsimp only
        rw [List.getElem?_set_ne (fun h => eq h.symm)]
        exact at_
    · rw [size] at fits same
      obtain ⟨out,got_,is_⟩ := window_ok results start.val (share k).own.val.length (by rw [start_]; exact fits)
      have : out = output := by
        apply Slice.ext
        show out.val = output.val
        rw [is_,start_,same]
      subst this
      rw [is,got_]
      simp only [bind_ok,slot_,ran]
      rfl
  · obtain ⟨long,good⟩ := good
    have sizes := later_step (fun k => (share k).own.val.length) lt
    have costs := later_step cost lt
    simp only [none_,List.length_nil,Nat.zero_add] at sizes
    refine ⟨long,fun v inside => ?_⟩
    obtain ⟨tab,more,top,at_,budget⟩ := good v inside
    rw [sizes] at tab more
    exact ⟨tab,more,top,at_,by omega⟩
  · obtain ⟨long,good⟩ := good
    have none_ (f : Nat → Nat) : later f count (k+1) = later f count k := by rw [later_stop f ge,later_stop f (by omega)]
    refine ⟨long,fun v inside => ?_⟩
    rw [none_,none_]
    exact good v inside

/-- The result words with these values. -/
def cells {W : Type} (ws : Slice W) : Slice (W × (W → W)) := Slice.from (ws.val.map fun w => (w,fun _ => w)) (by rw [List.length_map]; exact ws.property)

theorem cells_val {W : Type} (ws : Slice W) : (cells ws).val = ws.val.map fun w => (w,fun _ => w) := by simp [cells]

theorem cells_all {W : Type} (out : Slice (W × (W → W))) (all : Settled out.val) : ∃ ws : Slice W, cells ws = out ∧ ws.val.length = out.val.length := by
  refine ⟨Slice.from (out.val.map (·.1)) (by rw [List.length_map]; exact out.property),?_,by simp⟩
  apply Slice.ext
  show (cells _).val = out.val
  rw [cells_val]
  simp only [Slice.from_val,List.map_map]
  conv_rhs => rw [← List.map_id out.val]
  exact List.map_congr_left fun c mem => (all c mem).symm

theorem window_cells {W : Type} (ws : Slice W) (start count : Nat) : window (cells ws) start count = (do let w ← window ws start count; ok (cells w)) := by
  by_cases inside : start + count ≤ ws.val.length
  · obtain ⟨w,run,is⟩ := window_ok ws start count inside
    obtain ⟨w',run',is'⟩ := window_ok (cells ws) start count (by rw [cells_val,List.length_map]; exact inside)
    rw [run,run',bind_ok]
    congr 1
    apply Slice.ext
    show w'.val = (cells w).val
    rw [is',cells_val,cells_val,is,List.map_take,List.map_drop]
  · unfold window
    rw [ite_eq_right inside,ite_eq_right (by rw [cells_val,List.length_map]; exact inside)]
    simp

theorem exact_fills {T S : Type} (inst : ExactTable T) (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_)
    (data : Nat → Slice Std.U8) {able : T → Nat → Prop} (finds : ∀ sec, Finds inst (data sec) able) {names count : Nat} {share : Nat → Share}
    {cost : Nat → Nat} (named : ∀ k < count, (share k).output < names) (whole : ∀ k < count, Whole data (share k) (cost k)) :
    Fills (fun words : Slice Std.U64 => exactMerge inst sinks data (cells words)) count share (Unspent able open_ names count (fun k => (share k).own.val.length) cost) := by
  refine roomy_fills (finds 0).1 takes.1 named (loop := fun x t out top s =>
    dedup_exact (x.align.val ≠ 1) inst sinks (x.own,x.long) (data x.section.val) t (cells out) x.align top s) (fun results m slot x start top => by
      dsimp only [exactMerge,hashedMerge]
      rw [window_cells]
      cases window results start.val x.own.val.length <;> simp)
    fun k lt t top s d tab more budget => ?_
  obtain ⟨pow,_,size,cuts,cheap⟩ := whole k lt
  obtain ⟨one,some_⟩ := not_one pow
  obtain ⟨out,long,fixed,r,ran,a,b,c⟩ := dedup_exact_ends inst sinks takes (decide ((share k).align.val ≠ 1)) (share k).own (share k).long _ (finds _) t
    (share k).align top s size cuts pow one some_ d tab (by omega) more
  obtain ⟨output,rfl,size_⟩ := cells_all out fixed
  exact ⟨output,size_.trans long,r,ran,a,by omega,c⟩

theorem hashed_fills {S : Type} (sinks : Sink S) {open_ : S → Nat → Prop} (takes : Accepts sinks open_) (hashable : Hashable (σ := σ)) (hashed2 : Bool)
    (data : Nat → Slice Std.U8) {names count : Nat} {share : Nat → Share}
    {cost : Nat → Nat} (named : ∀ k < count, (share k).output < names) (whole : ∀ k < count, Whole data (share k) (cost k)) :
    Fills (fun words : Slice Std.U32 => hashedMerge sinks hashed2 data (cells words)) count share (Unspent Open open_ names count (fun k => (share k).own.val.length) cost) := by
  refine roomy_fills (fun t n h => ⟨h.sound,h.least,h.few,h.room,by have := h.limit; omega⟩) takes.1 named (loop := fun x t out top s =>
    dedup_hashed (x.align.val ≠ 1) hashed2 sinks (x.own,x.long) (data x.section.val) t (cells out) x.align top s) (fun results m slot x start top => by
      dsimp only [exactMerge,hashedMerge]
      rw [window_cells]
      cases window results start.val x.own.val.length <;> simp)
    fun k lt t top s d tab more budget => ?_
  obtain ⟨pow,many,size,cuts,cheap⟩ := whole k lt
  obtain ⟨one,some_⟩ := not_one pow
  obtain ⟨out,long,fixed,r,ran,a,b,c⟩ := dedup_hashed_ends sinks takes hashable (decide ((share k).align.val ≠ 1)) hashed2 (share k).own (share k).long _ t
    (share k).align top s size cuts pow one some_ many d tab (by omega) more
  obtain ⟨output,rfl,size_⟩ := cells_all out fixed
  exact ⟨output,size_.trans long,r,ran,a,by omega,c⟩

#print axioms shards_end
#print axioms exact_fills
#print axioms hashed_fills
end bald_layout_bin_merge_dedup
