import MachoLinkClaim
import MachoLinkChosen
import MachoLinkGrown

/-! What the Lean linker's choice of files begins with, for every command: files that offer what they define, and archives in the order of their places. -/
namespace MachoLink
open CoreLink

/-- Whatever this returns has the property. -/
def Yields {α : Type} (a : Snapshot α) (P : α → Prop) : Prop := ∀ files v, a.run files = .ok v → P v

theorem Yields.bind {α β : Type} {a : Snapshot α} {f : α → Snapshot β} {P : α → Prop} {Q : β → Prop} (h : Yields a P) (k : ∀ v, P v → Yields (f v) Q) : Yields (a >>= f) Q := fun files v ok => by
  obtain ⟨x,first,rest⟩ := bind_ok.mp ok
  exact k x (h _ _ first) _ _ rest

theorem Yields.after {α β : Type} {a : Snapshot α} {f : α → Snapshot β} {Q : β → Prop} (k : ∀ v, Yields (f v) Q) : Yields (a >>= f) Q := Yields.bind (P := fun _ => True) (fun _ _ _ => trivial) fun v _ => k v

theorem Yields.pure {α : Type} {x : α} {P : α → Prop} (h : P x) : Yields (Pure.pure x : Snapshot α) P := fun _ _ ok => by cases ok; exact h

theorem Yields.fail {α : Type} {e : String} {P : α → Prop} : Yields (Disk.fail e) P := fun _ _ ok => by cases ok

theorem Yields.lift {α : Type} {a : Result α} {P : α → Prop} (h : ∀ v, a = .ok v → P v) : Yields (Disk.lift a) P := fun files v ok => by
  cases a with
  | error => cases ok
  | ok y => cases ok; exact h _ rfl

theorem Yields.loop {α β : Type} {P : β → Prop} {f : α → β → Snapshot (ForInStep β)} (one : ∀ a b, P b → Yields (f a b) fun s => P s.value) : ∀ (l : List α) (b : β), P b → Yields (forIn l b f) P
  | [], _, h => by rw [List.forIn_nil]; exact .pure h
  | a :: l, b, h => by
    rw [List.forIn_cons]
    refine (one a b h).bind fun s hs => ?_
    cases s with
    | done b => exact .pure hs
    | yield b => exact Yields.loop one l b hs

namespace Inputs

/-- All files and archive members, in the order in which they are searched. -/
def all (x : Inputs) : List Candidate := x.pools.toList.flatMap (·.2)

structure Tidy (x : Inputs) : Prop where
  honest : ∀ c ∈ x.all, c.Honest
  sorted : (x.all.filter fun c => !c.always).Pairwise fun a b => a.position ≤ b.position
  low : ∀ c ∈ x.all, c.always = false → c.position < x.asks

theorem empty_tidy : ({} : Inputs).Tidy := ⟨by simp [all],by simp [all],by simp [all]⟩

/-- Libraries have no part in this. -/
theorem Tidy.same {x y : Inputs} (h : x.Tidy) (pools : y.pools = x.pools) (asks : x.asks ≤ y.asks) : y.Tidy := by
  have all : y.all = x.all := by unfold Inputs.all; rw [pools]
  exact ⟨by rw [all]; exact h.honest,by rw [all]; exact h.sorted,fun c hc a => Nat.lt_of_lt_of_le (h.low c (all ▸ hc) a) asks⟩

/-- More files, with a later place. -/
theorem Tidy.push {x y : Inputs} (h : x.Tidy) {path : String} {cs : List Candidate} (pools : y.pools = x.pools.push (path,cs)) (asks : y.asks = x.asks+1) (honest : ∀ c ∈ cs, c.Honest)
    (place : ∀ c ∈ cs, c.always = false → c.position = x.asks) : y.Tidy := by
  have all : y.all = x.all ++ cs := by unfold Inputs.all; rw [pools]; simp
  refine ⟨fun c hc => ?_,?_,fun c hc a => ?_⟩
  · rw [all] at hc; exact (List.mem_append.mp hc).elim (h.honest c) (honest c)
  · rw [all,List.filter_append]
    refine List.pairwise_append.mpr ⟨h.sorted,?_,fun a ha b hb => ?_⟩
    · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
      obtain ⟨ha,a_⟩ := List.mem_filter.mp ha
      obtain ⟨hb,b_⟩ := List.mem_filter.mp hb
      rw [place a ha (by simpa using a_),place b hb (by simpa using b_)]; exact Nat.le_refl _
    · obtain ⟨ha,a_⟩ := List.mem_filter.mp ha
      obtain ⟨hb,b_⟩ := List.mem_filter.mp hb
      rw [place b hb (by simpa using b_)]; exact Nat.le_of_lt (h.low a ha (by simpa using a_))
  · rw [asks]
    rw [all] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Nat.lt_succ_of_lt (h.low c hc a)
    · rw [place c hc a]; exact Nat.lt_succ_self _

theorem link_pools (x : Inputs) (l : Linked) : (x.link l).pools = x.pools ∧ (x.link l).asks = x.asks := by
  unfold link; split <;> exact ⟨rfl,rfl⟩

theorem linkWhole_pools (x : Inputs) (l : Linked) (older : List Library) : (x.linkWhole l older).pools = x.pools ∧ (x.linkWhole l older).asks = x.asks := by
  have folds : ∀ (ys : List Library) (x : Inputs) (g : Library → Linked), (ys.foldl (fun x y => x.link (g y)) x).pools = x.pools ∧ (ys.foldl (fun x y => x.link (g y)) x).asks = x.asks := by
    intro ys
    induction ys with
    | nil => intro x _; exact ⟨rfl,rfl⟩
    | cons y ys ih =>
      intro x g
      rw [List.foldl_cons]
      exact ⟨(ih _ g).1.trans (link_pools _ _).1,(ih _ g).2.trans (link_pools _ _).2⟩
  unfold linkWhole
  simp only
  split
  · exact link_pools _ _
  · exact ⟨(link_pools _ _).1.trans (folds older x _).1,(link_pools _ _).2.trans (folds older x _).2⟩

theorem addLibrary_pools {o p want} {x : Inputs} {position ls loading implicit} :
    Yields (addLibrary (m := Snapshot) o p want x position ls loading implicit) fun y => y.pools = x.pools ∧ y.asks = x.asks := by
  have folds : ∀ (ys : List (Library × List Library × Array LibraryExport)) (x : Inputs) (g : Library × List Library × Array LibraryExport → Linked),
      (ys.foldl (fun x y => x.linkWhole (g y) y.2.1) x).pools = x.pools ∧ (ys.foldl (fun x y => x.linkWhole (g y) y.2.1) x).asks = x.asks := by
    intro ys
    induction ys with
    | nil => intro x _; exact ⟨rfl,rfl⟩
    | cons y ys ih =>
      intro x g
      rw [List.foldl_cons]
      exact ⟨(ih _ g).1.trans (linkWhole_pools _ _ _).1,(ih _ g).2.trans (linkWhole_pools _ _ _).2⟩
  unfold addLibrary
  split
  · refine .after fun _ => .after fun ls' => ?_
    split
    · refine .after fun y => .pure ?_
      rw [← Array.foldl_toList]
      exact ⟨(folds _ _ _).1.trans (linkWhole_pools _ _ _).1,(folds _ _ _).2.trans (linkWhole_pools _ _ _).2⟩
    · exact .fail
  · exact .fail

/-- An archive that is there is now loaded whole. -/
theorem Tidy.wholly {x : Inputs} (h : x.Tidy) (path : String) :
    ({ x with pools := x.pools.map fun (q,cs) => if q == path then (q,cs.map fun c : Candidate => { c with always := true }) else (q,cs), asks := x.asks+1 } : Inputs).Tidy := by
  have parts : ∀ l : List (String × List Candidate), let l' := (l.map fun (q,cs) => if q == path then (q,cs.map fun c : Candidate => { c with always := true }) else (q,cs)).flatMap (·.2)
      (∀ c ∈ l', ∃ d ∈ l.flatMap (·.2), c = d ∨ c = { d with always := true }) ∧ (l'.filter fun c => !c.always).Sublist ((l.flatMap (·.2)).filter fun c => !c.always) := by
    intro l
    induction l with
    | nil => exact ⟨by simp,.refl _⟩
    | cons p l ih =>
      obtain ⟨q,cs⟩ := p
      simp only [List.map_cons,List.flatMap_cons,List.filter_append] at ih ⊢
      by_cases e : (q == path) = true
      · simp only [e,ite_true]
        refine ⟨fun c hc => ?_,?_⟩
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc; exact ⟨d,List.mem_append_left _ hd,.inr rfl⟩
          · obtain ⟨d,hd,e⟩ := ih.1 c hc; exact ⟨d,List.mem_append_right _ hd,e⟩
        · refine .append ?_ ih.2
          rw [List.filter_eq_nil_iff.mpr (by simp)]; exact List.nil_sublist _
      · simp only [e,Bool.false_eq_true,ite_false]
        refine ⟨fun c hc => ?_,.append (.refl _) ih.2⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact ⟨c,List.mem_append_left _ hc,.inl rfl⟩
        · obtain ⟨d,hd,e⟩ := ih.1 c hc; exact ⟨d,List.mem_append_right _ hd,e⟩
  obtain ⟨from_,part⟩ := parts x.pools.toList
  refine ⟨fun c hc => ?_,?_,fun c hc a => ?_⟩
  · obtain ⟨d,hd,e⟩ := from_ c (by simpa [Inputs.all] using hc)
    rcases e with rfl | rfl
    · exact h.honest _ hd
    · exact h.honest d hd
  · refine h.sorted.sublist ?_
    unfold Inputs.all
    simpa using part
  · obtain ⟨d,hd,e⟩ := from_ c (by simpa [Inputs.all] using hc)
    rcases e with rfl | rfl
    · exact Nat.lt_succ_of_lt (h.low _ hd a)
    · cases a

/-- One more request. -/
theorem add_tidy {o p want optional} {x : Inputs} {r : Request} (h : x.Tidy) : Yields (add (m := Snapshot) o p want optional x r) Tidy := by
  unfold add
  rcases r with _ | _ | _
  all_goals
    refine .after fun path => ?_
    split
    · dsimp only
      split
      · split
        · exact .pure (h.same rfl (Nat.le_succ _))
        · exact .pure (h.wholly _)
      · refine .after fun _ => .after fun read => ?_
        split
        · refine .after fun f => .pure ?_
          exact h.push rfl rfl (by simp [Candidate.new_honest]) (by simp [Candidate.new])
        · exact fun files v ok => by
            obtain ⟨pools,asks⟩ := addLibrary_pools files v ok
            exact h.same pools (by rw [asks]; exact Nat.le_succ _)
        · refine .after fun members => .pure ?_
          have made : ∀ (ys : List (Candidate × Bool)) (b : Bool) c, c ∈ ((if b then ys.partition (·.2) else (ys,[])).1 ++ (if b then ys.partition (·.2) else (ys,[])).2).map (·.1) → ∃ y ∈ ys, y.1 = c := by
            intro ys b c hc
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
            refine ⟨y,?_,rfl⟩
            cases b with
            | false => simpa using hy
            | true =>
              simp only [ite_true,List.partition_eq_filter_filter,List.mem_append,List.mem_filter] at hy
              exact hy.elim (·.1) (·.1)
          refine h.push rfl rfl (fun c hc => ?_) (fun c hc _ => ?_)
          · obtain ⟨y,hy,rfl⟩ := made _ _ _ hc
            obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
            exact Candidate.new_honest _ _ _ _
          · obtain ⟨y,hy,rfl⟩ := made _ _ _ hc
            obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
            rfl
    · split
      · exact .pure h
      · exact .fail

theorem arrange_pools (x : Inputs) (rules : Rules) : (x.arrange rules).pools = x.pools ∧ (x.arrange rules).asks = x.asks := by
  unfold arrange; split <;> exact ⟨rfl,rfl⟩

theorem close_tidy {x : Inputs} (h : x.Tidy) : x.close.Tidy := h.same rfl (Nat.le_succ _)

theorem grow_tidy {o p want done files} {x : Inputs} (h : x.Tidy) : Yields (grow (m := Snapshot) o p want x done files) fun r => r.1.Tidy := by
  unfold grow
  refine .after fun _ => Yields.bind (P := Tidy) (Yields.loop (P := Tidy) (fun r y hy => ?_) _ _ h) fun y hy => .pure (close_tidy hy)
  exact Yields.bind (add_tidy hy) fun z hz => .pure hz

theorem eager_tidy {o p want last} : ∀ {fuel : Nat} {x : Inputs} {done}, x.Tidy → Yields (eager (m := Snapshot) o p want last fuel x done) fun r => r.1.Tidy
  | 0, _, _, _ => .fail
  | fuel+1, x, done, h => by
    unfold eager
    split
    · exact .pure h
    · refine Yields.bind (grow_tidy h) fun r hr => ?_
      simp only
      split
      · exact eager_tidy hr
      · exact .pure hr

/-- The file for selector stubs asks only for `_objc_msgSend`. -/
theorem stubs_ask {o want} {x : Inputs} {needs : Objc.Needs} {last : List (List Candidate)} (ok : stubs o want x needs = .ok last) :
    (needs = {} ∧ last = []) ∨ ∃ c, needs ≠ {} ∧ last = [[c]] ∧ c.always = true ∧ c.Honest ∧ ∀ d ∈ c.summary.demands.toList, d.name = Objc.dispatcher := by
  unfold stubs at ok
  split at ok
  · rename_i none_
    cases ok; exact .inl ⟨by simpa using none_,rfl⟩
  · rename_i some_
    obtain ⟨f,made,ok⟩ := bind_ok.mp ok
    cases ok
    refine .inr ⟨_,by simpa using some_,rfl,rfl,Candidate.new_honest _ _ _ _,fun d hd => ?_⟩
    change d ∈ f.summary.demands.toList at hd
    obtain ⟨s,hs,target⟩ : ∃ s ∈ f.symbols.toList, (s.location = .undefined ∧ d.name = s.name) ∨ ∃ t, s.location = .alias t := by
      unfold ObjectFile.summary at hd
      simp only [Array.toList_filterMap,Array.toList_mapIdx,List.mem_filterMap,List.mem_mapIdx,id] at hd
      obtain ⟨_,⟨i,lt,rfl⟩,hd⟩ := hd
      refine ⟨_,List.getElem_mem lt,?_⟩
      split at hd
      · rename_i loc
        split at hd
        · cases hd; exact .inl ⟨loc,rfl⟩
        · cases hd
      · rename_i t loc; exact .inr ⟨t,loc⟩
      · cases hd
    -- Of the file's symbols, only one is undefined.
    unfold Objc.object at made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    dsimp only at made
    generalize eq : ((needs.selectors.zip _).zipIdx.flatMap _) = own at made
    have inside : ∀ s ∈ own, ∃ k, s.location = .inside k := by
      intro s hs
      rw [← eq] at hs
      obtain ⟨⟨⟨_,_⟩,_⟩,_,hs⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact ⟨_,rfl⟩
    have called : f.symbols = own.toArray ∨ f.symbols = (own ++ [({ name := Objc.dispatcher, location := .undefined, value := 0, external := true, hidden := false, desc := 0 } : Symbol)]).toArray := by
      clear eq hs hd target
      repeat' split at made
      all_goals first
        | (have := Except.ok.inj made; first | (left; rw [← this]; simp; done) | (right; rw [← this]; done))
        | cases (show Except.error _ = Except.ok f from made)
    have mem : s ∈ own ∨ s = ({ name := Objc.dispatcher, location := .undefined, value := 0, external := true, hidden := false, desc := 0 } : Symbol) := by
      rcases called with e | e <;> rw [e] at hs
      · exact .inl hs
      · simpa using hs
    rcases mem with h | rfl
    · obtain ⟨k,loc⟩ := inside s h
      rcases target with ⟨e,_⟩ | ⟨t,e⟩ <;> rw [loc] at e <;> cases e
    · rcases target with ⟨_,e⟩ | ⟨t,e⟩
      · exact e
      · cases e

end Inputs

/-- **What the Lean linker's choice of files ends with:** one run on all files that it has found by then (`pools`), and on one that it makes itself (`last`), if it makes any. -/
structure Chose (rules : Rules) (names : List String) (r start chosen : Resolved) (pools last : List (List Candidate)) (needs : Objc.Needs) : Prop where
  run : Resolved.run start (pools ++ last) names rules = .ok chosen
  owned : r = Inputs.owned chosen needs
  table : start.table = {}
  files : start.files = #[]
  honest : ∀ c ∈ pools.flatten, c.Honest
  /-- Archives come in the order of their places. -/
  sorted : (pools.flatten.filter fun c => !c.always).Pairwise fun a b => a.position ≤ b.position
  last : (needs = {} ∧ last = []) ∨ ∃ c, needs ≠ {} ∧ last = [[c]] ∧ c.always = true ∧ c.Honest ∧ ∀ d ∈ c.summary.demands.toList, d.name = Objc.dispatcher

namespace Inputs

theorem settle_ends {o p want loader names} {rules : Rules} : ∀ {fuel : Nat} {x : Inputs} {done needs}, x.Tidy →
    Yields (settle (m := Snapshot) o p want loader names rules fuel x done needs) fun r => ∃ start chosen pools last needs, Chose rules names r.2 start chosen pools last needs
  | 0, _, _, _, _ => .fail
  | fuel+1, x, done, needs, h => by
    unfold settle
    have h : (x.arrange rules).Tidy := h.same (arrange_pools x rules).1 (Nat.le_of_eq (arrange_pools x rules).2.symm)
    dsimp only
    refine Yields.bind (Yields.lift (P := fun last => stubs o want (x.arrange rules) needs = .ok last) fun _ h => h) fun last made => ?_
    refine Yields.bind (Yields.lift (P := fun r => Resolved.run _ _ _ _ = .ok r) fun _ h => h) fun r run => ?_
    refine Yields.bind (grow_tidy h) fun s hs => .after fun next => ?_
    split
    · exact settle_ends hs
    · refine .pure ⟨_,r,_,last,needs,run,rfl,rfl,rfl,?_,?_,stubs_ask made⟩
      · intro c hc; exact h.honest c (by unfold Inputs.all; rw [List.flatMap_def]; exact hc)
      · have := h.sorted; unfold Inputs.all at this; rw [List.flatMap_def] at this; exact this

/-- Files that are always loaded have no part in the order of archives. -/
theorem Tidy.more {x y : Inputs} (h : x.Tidy) {own : List Candidate} (all : y.all = own ++ x.all ∨ y.all = x.all ++ own) (asks : y.asks = x.asks) (honest : ∀ c ∈ own, c.Honest ∧ c.always = true) : y.Tidy := by
  have none_ : own.filter (fun c => !c.always) = [] := List.filter_eq_nil_iff.mpr fun c hc => by simp [(honest c hc).2]
  have mem : ∀ c ∈ y.all, c ∈ own ∨ c ∈ x.all := fun c hc => by
    rcases all with e | e
    · rw [e] at hc; exact List.mem_append.mp hc
    · rw [e] at hc; exact (List.mem_append.mp hc).symm
  refine ⟨fun c hc => (mem c hc).elim (fun h => (honest c h).1) (h.honest c),?_,fun c hc a => ?_⟩
  · rcases all with e | e <;> rw [e,List.filter_append,none_]
    · exact h.sorted
    · rw [List.append_nil]; exact h.sorted
  · rcases mem c hc with m | m
    · rw [(honest c m).2] at a; cases a
    · rw [asks]; exact h.low c m a

end Inputs

theorem Job.named_tidy {o : Options} {rules : Rules} : Yields (Job.named (m := Snapshot) o rules) fun n => n.inputs.Tidy := by
  unfold Job.named
  split
  · split
    · refine .after fun _ => .after fun _ => .after fun _ => .after fun _ => ?_
      dsimp only
      split
      all_goals
        refine .after fun loader => ?_
        refine Yields.bind (P := Inputs.Tidy) (by
          rw [← Array.forIn_toList]
          exact Yields.loop (P := Inputs.Tidy) (fun r y hy => Yields.bind (Inputs.add_tidy hy) fun z hz => Yields.pure (x := ForInStep.yield z) hz) _ _ Inputs.empty_tidy) fun x hx => .after fun _ => ?_
        split
        · refine .pure ?_
          dsimp only
          split
          · exact hx.more (own := [_]) (.inl (by simp only [Inputs.all,Array.toList_append]; rfl)) rfl (fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Candidate.new_honest _ _ _ _,rfl⟩)
          · exact hx.more (own := [_]) (.inr (by simp only [Inputs.all,Array.toList_push,List.flatMap_append]; rfl)) rfl (fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Candidate.new_honest _ _ _ _,rfl⟩)
        · exact .pure hx
    · exact .fail
  · exact .fail

theorem Job.without_tidy {x : Inputs} (h : x.Tidy) (gone : List (String × String)) :
    ({ x with pools := x.pools.map fun p => (p.1,p.2.map (·.without gone)) } : Inputs).Tidy := by
  have all : ({ x with pools := x.pools.map fun p => (p.1,p.2.map (·.without gone)) } : Inputs).all = x.all.map (·.without gone) := by
    unfold Inputs.all
    simp only [Array.toList_map,List.flatMap_map,List.map_flatMap]
  refine ⟨?_,?_,?_⟩
  · rw [all]
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    intro f hf
    unfold Candidate.without at hf ⊢
    dsimp only at hf ⊢
    rw [hf]
  · rw [all,List.filter_map]
    exact List.pairwise_map.mpr h.sorted
  · rw [all]
    intro c hc a
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact h.low d hd a

theorem Job.choose_ends {n : Job.Named} {rules : Rules} {gone} (hn : n.inputs.Tidy) : Yields (n.choose (m := Snapshot) rules gone) fun j => ∃ names r start chosen pools last needs,
    Chose rules names r start chosen pools last needs ∧ r.files.mapM ObjectFile.explicit = .ok j.resolved.files ∧ j.resolved = { r with files := j.resolved.files } := by
  unfold Job.Named.choose
  have hn : (if gone.isEmpty then n.inputs else { n.inputs with pools := n.inputs.pools.map fun p => (p.1,p.2.map (·.without gone)) }).Tidy := by
    split
    · exact hn
    · exact Job.without_tidy hn gone
  refine Yields.bind (Inputs.eager_tidy (Inputs.close_tidy hn)) fun s hs => ?_
  refine Yields.bind (Inputs.settle_ends hs) fun s' ⟨start,chosen,pools,last,needs,h⟩ => ?_
  dsimp only
  refine Yields.bind (Yields.lift (P := fun files => s'.2.files.mapM ObjectFile.explicit = .ok files) fun _ h => h) fun files run => .pure ?_
  exact ⟨_,_,_,_,_,_,_,h,run,rfl⟩

/-- **The files of every link.** They are those of `r`, but with relocations for unwind records (`explicit`). -/
theorem Job.read_ends {o : Options} {rules : Rules} : Yields (Job.read (m := Snapshot) o rules) fun j => ∃ names r start chosen pools last needs,
    Chose rules names r start chosen pools last needs ∧ r.files.mapM ObjectFile.explicit = .ok j.resolved.files ∧ j.resolved = { r with files := j.resolved.files } := by
  unfold Job.read
  refine Yields.bind Job.named_tidy fun n hn => ?_
  split
  · exact Job.choose_ends hn
  · exact .after fun _ => Job.choose_ends hn

theorem jobOf_ends {rules : Rules} {files : Files} {args : List String} {j : Job} (ok : Meaning.jobOf rules files args = .ok j) : ∃ names r start chosen pools last needs,
    Chose rules names r start chosen pools last needs ∧ r.files.mapM ObjectFile.explicit = .ok j.resolved.files ∧ j.resolved = { r with files := j.resolved.files } := by
  unfold Meaning.jobOf Meaning.readJob at ok
  exact Yields.after (fun _ => Yields.after fun _ => Job.read_ends) files j ok

#print axioms jobOf_ends
end MachoLink
