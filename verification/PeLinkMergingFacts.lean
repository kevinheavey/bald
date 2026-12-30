import PeLinkMerging

/-! What the rules of PeLinkMerging leave for one name. The proofs about Bald compare its maps with these. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Link
open CoreLink
variable {α : Type} (view : α → Wish)

/-- The request that a list has for a name. -/
def standing (n : String) (l : List α) : Option α := l.find? fun a => (view a).name == n

/-- The names are different. -/
def Single (l : List α) : Prop := l.Pairwise fun a b => (view a).name ≠ (view b).name

/-- One more request for the name that `s` has. -/
def settle (s : Option α) (a : α) : Option α := match s with
  | none => some a
  | some b => if (view a).beats (view b) then some a else some b

theorem standing_iff {l : List α} (h : Single view l) {n : String} {a : α} :
    standing view n l = some a ↔ a ∈ l ∧ (view a).name = n := by
  constructor
  · intro found
    exact ⟨List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩
  · rintro ⟨mem,rfl⟩
    induction h with
    | nil => cases mem
    | cons first _ ih =>
      rcases List.mem_cons.mp mem with rfl | later
      · simp [standing]
      · simpa [standing,List.find?_cons,first a later] using ih later

private theorem ahead {c : α} {l : List α} {n : String} (is : (view c).name = n) : standing view n (c :: l) = some c :=
  List.find?_cons_of_pos (by simpa using is)

private theorem behind {c : α} {l : List α} {n : String} (is : (view c).name ≠ n) : standing view n (c :: l) = standing view n l :=
  List.find?_cons_of_neg (by simpa using is)

private theorem swapped (l : List α) (a : α) (n : String) :
    standing view n (l.map fun c => if (view c).name == (view a).name then a else c) =
      if n = (view a).name then (standing view n l).map (fun _ => a) else standing view n l := by
  induction l with
  | nil => simp [standing]
  | cons c l ih =>
    rw [List.map_cons]
    by_cases same : (view c).name = (view a).name
    · rw [ite_eq_left (by simpa using same)]
      by_cases eq : (view a).name = n
      · rw [ahead view eq,ahead view (same.trans eq)]
        simp [eq]
      · rw [behind view eq,behind view (fun h => eq (same.symm.trans h)),ih]
    · rw [ite_eq_right (by simpa using same)]
      by_cases is : (view c).name = n
      · rw [ahead view is,ahead view is,ite_eq_right fun h => same (is.trans h)]
      · rw [behind view is,behind view is,ih]

theorem add_standing (m : Merged α) (a : α) (n : String) :
    standing view n (m.add view a).chosen = if n = (view a).name then settle view (standing view n m.chosen) a else standing view n m.chosen := by
  unfold Merged.add
  dsimp only
  cases there : m.chosen.find? fun b => (view b).name == (view a).name with
  | none =>
    dsimp only
    simp only [standing,List.find?_append]
    by_cases eq : n = (view a).name
    · simp [eq,there,settle]
    · have : (view a).name ≠ n := fun h => eq h.symm
      simp [eq,this]
  | some b =>
    have here : standing view (view a).name m.chosen = some b := there
    dsimp only
    by_cases wins : (view a).beats (view b) = true
    · simp only [wins,ite_true,swapped]
      by_cases eq : n = (view a).name
      · simp [eq,here,settle,wins]
      · simp [eq]
    · have same : standing view n m.chosen = if n = (view a).name then settle view (standing view n m.chosen) a else standing view n m.chosen := by
        by_cases eq : n = (view a).name
        · simp [eq,here,settle,wins]
        · simp [eq]
      rw [ite_eq_right wins]
      split <;> exact same

theorem add_single (m : Merged α) (a : α) (h : Single view m.chosen) : Single view (m.add view a).chosen := by
  unfold Merged.add
  dsimp only
  cases there : m.chosen.find? fun b => (view b).name == (view a).name with
  | none =>
    refine List.pairwise_append.mpr ⟨h,by simp,fun b mem c is => ?_⟩
    rw [List.mem_singleton.mp is]
    simpa using List.find?_eq_none.mp there b mem
  | some b =>
    dsimp only
    split
    · refine List.pairwise_map.mpr (h.imp fun {b c} differ => ?_)
      have named : ∀ c, (view (if (view c).name == (view a).name then a else c)).name = (view c).name := by
        intro c
        split <;> simp_all
      rwa [named,named]
    · split <;> exact h

theorem adds (l : List α) (m : Merged α) (h : Single view m.chosen) : Single view (l.foldl (Merged.add view) m).chosen ∧
    ∀ n, standing view n (l.foldl (Merged.add view) m).chosen = (l.filter fun a => (view a).name == n).foldl (settle view) (standing view n m.chosen) := by
  induction l generalizing m with
  | nil => exact ⟨h,fun n => rfl⟩
  | cons a l ih =>
    obtain ⟨one,two⟩ := ih (m.add view a) (add_single view m a h)
    refine ⟨one,fun n => ?_⟩
    rw [List.foldl_cons,two n,add_standing]
    by_cases eq : (view a).name = n
    · simp [eq]
    · have : n ≠ (view a).name := fun h => eq h.symm
      simp [eq,this]

/-- **What LLD's rules leave for a name.** -/
theorem windows_standing (own : α → α) (all : List α) (named : ∀ a, (view (own a)).name = (view a).name) :
    Single view (mergeWindows view own all).chosen ∧ ∀ n, standing view n (mergeWindows view own all).chosen =
      ((((all.partition fun a => (view a).directive).1 ++ (all.partition fun a => (view a).directive).2).filter fun a => (view a).name == n).foldl
        (settle view) none).map fun a => if ∃ b ∈ all, (view b).directive = false ∧ (view b).name = n then own a else a := by
  unfold mergeWindows
  dsimp only
  obtain ⟨one,two⟩ := adds view ((all.partition fun a => (view a).directive).1 ++ (all.partition fun a => (view a).directive).2) {} .nil
  generalize (List.foldl (Merged.add view) {} _) = m at one two
  have same : ∀ a, (view (if (Std.HashSet.ofList ((all.partition fun a => (view a).directive).2.map fun a => (view a).name)).contains (view a).name
      then own a else a)).name = (view a).name := by
    intro a
    split <;> simp [named]
  refine ⟨List.pairwise_map.mpr (one.imp fun differ => by rwa [same,same]),fun n => ?_⟩
  have empty : standing view n ([] : List α) = none := rfl
  have := two n
  rw [empty] at this
  rw [← this]
  simp only [standing,List.find?_map,Function.comp_def,same]
  cases found : m.chosen.find? fun a => (view a).name == n with
  | none => rfl
  | some a =>
    have is : (view a).name = n := by simpa using List.find?_some found
    simp only [Option.map_some,is,Std.HashSet.contains_ofList]
    congr 1
    have same : (((all.partition fun a => (view a).directive).2.map fun a => (view a).name).contains n = true) =
        ∃ b ∈ all, (view b).directive = false ∧ (view b).name = n := by
      simp [List.partition_eq_filter_filter,and_assoc]
    simp only [same]

/-- Only the wishes matter. -/
theorem windows_wishes (own : α → α) (strip : Wish → Wish) (all : List α) (same : ∀ a, view (own a) = strip (view a)) :
    (mergeWindows view own all).chosen.map view = (mergeWindows id strip (all.map view)).chosen := by
  have one (m : Merged α) (n : Merged Wish) (a : α) (h : m.chosen.map view = n.chosen) :
      (m.add view a).chosen.map view = (n.add id (view a)).chosen := by
    unfold Merged.add
    dsimp only [id]
    rw [← h,List.find?_map]
    simp only [Function.comp_def]
    cases m.chosen.find? fun b => (view b).name == (view a).name with
    | none => simp
    | some b =>
      simp only [Option.map_some]
      split
      · simp only [List.map_map]
        refine List.map_congr_left fun c _ => ?_
        simp only [Function.comp]
        split <;> rfl
      · split <;> first | rfl | exact h
  have fold (l : List α) : ∀ (m : Merged α) (n : Merged Wish), m.chosen.map view = n.chosen →
      (l.foldl (Merged.add view) m).chosen.map view = ((l.map view).foldl (Merged.add id) n).chosen := by
    induction l with
    | nil => exact fun _ _ h => h
    | cons a l ih => exact fun m n h => ih _ _ (one m n a h)
  have := fold ((all.partition fun a => (view a).directive).1 ++ (all.partition fun a => (view a).directive).2) {} {} rfl
  unfold mergeWindows
  dsimp only [id]
  have parts : (all.map view).partition (fun a => a.directive) =
      ((all.partition fun a => (view a).directive).1.map view,(all.partition fun a => (view a).directive).2.map view) := by
    simp [List.partition_eq_filter_filter,List.filter_map,Function.comp_def]
  rw [parts]
  dsimp only
  rw [← List.map_append,← this]
  simp only [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_def]
  split <;> simp [same]

/-- The step of `mergeGnu`. -/
def step (view : α → Wish) (join : α → α → α) (out : List α) (a : α) : List α := match out with
  | b :: rest => if (view b).name == (view a).name then join b a :: rest else a :: out
  | [] => [a]

private theorem firsts_map {β : Type} {view : α → Wish} {view' : β → Wish} (f : α → β) (same : ∀ a, (view' (f a)).key = (view a).key) (l : List α) :
    (firsts view l).map f = firsts view' (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [firsts,List.map_cons,← ih,List.filter_map,Function.comp_def,same]

/-- The same for GNU ld's rules, which do not look at the marks either. -/
theorem gnu_wishes (join : α → Wish → α) (all : List α) (same : ∀ a w, (view (join a w)) = {view a with ordinal := w.ordinal, nameless := w.nameless}) :
    (mergeGnu view join all).chosen.map (fun a => {view a with marks := []}) =
      (mergeGnu id (fun _ w => w) (all.map fun a => {view a with marks := []})).chosen := by
  have parts : (all.map fun a => {view a with marks := []}).partition (fun a => (id a).directive) =
      ((all.partition fun a => (view a).directive).1.map (fun a => {view a with marks := []}),
        (all.partition fun a => (view a).directive).2.map fun a => {view a with marks := []}) := by
    simp [List.partition_eq_filter_filter,List.filter_map,Function.comp_def]
  unfold mergeGnu
  rw [parts]
  dsimp only
  rw [← List.map_append,← firsts_map (view := view) (view' := id) (fun a => {view a with marks := []}) fun _ => rfl,
    ← List.map_mergeSort (r := fun a b => (view a).upTo (view b)) (s := fun a b => (id a : Wish).upTo (id b))
      (f := fun a => {view a with marks := []}) fun _ _ _ _ => rfl]
  generalize (firsts view _).mergeSort _ = l
  rw [List.map_reverse]
  congr 1
  change (l.foldl (step view fun a b => join a ((view a).joined (view b))) []).map _ = (l.map _).foldl (step id fun a b => a.joined b) []
  have fold : ∀ (l : List α) (out : List α), (l.foldl (step view fun a b => join a ((view a).joined (view b))) out).map (fun a => {view a with marks := []}) =
      (l.map fun a => {view a with marks := []}).foldl (step id fun a b => a.joined b) (out.map fun a => {view a with marks := []}) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro out
      rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih]
      congr 1
      cases out with
      | nil => rfl
      | cons b rest =>
        simp only [step,List.map_cons,id]
        split <;> simp [same,Wish.joined]
  exact fold l []

/-! ## Repeats of objects

LLD forgets a request of an object that says the same as an earlier one. That one would change nothing anyway. -/

/-- `d` would change nothing. -/
def Settled (s : Option α) (d : α) : Prop := settle view s d = s

private theorem beaten {r p : Wish} (h : r.directive = true) : r.beats p = (r.forward && !p.forward) := by simp [Wish.beats,h]

theorem settled_self (s : Option α) (d : α) (h : (view d).directive = true) : Settled view (settle view s d) d := by
  unfold Settled settle
  cases s with
  | none => simp [beaten h]
  | some b =>
    dsimp only
    by_cases wins : (view d).beats (view b) = true
    · simp [wins,beaten h]
    · simp [wins]

theorem settled_later {s : Option α} {d e : α} (hd : (view d).directive = true) (he : (view e).directive = true) (there : s ≠ none)
    (h : Settled view s d) : Settled view (settle view s e) d := by
  unfold Settled settle at *
  cases s with
  | none => exact absurd rfl there
  | some b =>
    dsimp only at h ⊢
    by_cases wins : (view e).beats (view b) = true
    · rw [beaten he] at wins
      simp only [Bool.and_eq_true] at wins
      simp [beaten he,beaten hd,wins.1,wins.2]
    · simp only [wins]
      exact h

/-- Requests of objects without those that say the same as an earlier one of the list or of `seen`. -/
def distinct [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | d :: l => if d ∈ seen then distinct seen l else d :: distinct (d :: seen) l

theorem distinct_mem [DecidableEq α] {a : α} {l : List α} : ∀ {seen}, a ∈ distinct seen l → a ∈ l := by
  induction l with
  | nil => exact fun h => h
  | cons d l ih =>
    intro seen h
    unfold distinct at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

/-- **Repeats of objects change nothing.** -/
theorem distinct_settles [DecidableEq α] {l : List α} (all : ∀ d ∈ l, (view d).directive = true) (seen : List α) (s : Option α)
    (settled : ∀ d ∈ seen, (view d).directive = true ∧ Settled view s d) (some_ : seen ≠ [] → s ≠ none) :
    (distinct seen l).foldl (settle view) s = l.foldl (settle view) s := by
  induction l generalizing seen s with
  | nil => rfl
  | cons d l ih =>
    have hd := all d (by simp)
    have rest := fun e mem => all e (List.mem_cons_of_mem d mem)
    unfold distinct
    split
    · rename_i mem
      rw [List.foldl_cons,(settled d mem).2]
      exact ih rest seen s settled some_
    · rw [List.foldl_cons,List.foldl_cons]
      have filled : settle view s d ≠ none := by
        unfold settle
        cases s with
        | none => simp
        | some b => dsimp only; split <;> simp
      refine ih rest _ _ (fun e mem => ?_) fun _ => filled
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨hd,settled_self view s e hd⟩
      · have he := settled e mem
        exact ⟨he.1,settled_later view he.1 hd (some_ (List.ne_nil_of_mem mem)) he.2⟩

private theorem distinct_cons [DecidableEq α] (seen : List α) (d : α) (l : List α) :
    distinct seen (d :: l) = if d ∈ seen then distinct seen l else d :: distinct (d :: seen) l := rfl

theorem distinct_filter [DecidableEq α] (l : List α) (p : α → Bool) : ∀ seen, (distinct seen l).filter p = distinct (seen.filter p) (l.filter p) := by
  induction l with
  | nil => intro seen; rfl
  | cons d l ih =>
    intro seen
    rw [distinct_cons]
    by_cases keep : p d = true
    · rw [List.filter_cons_of_pos keep,distinct_cons]
      by_cases mem : d ∈ seen
      · rw [ite_eq_left mem,ite_eq_left (List.mem_filter.mpr ⟨mem,keep⟩),ih]
      · rw [ite_eq_right mem,ite_eq_right fun h => mem (List.mem_filter.mp h).1,List.filter_cons_of_pos keep,ih,List.filter_cons_of_pos keep]
    · rw [List.filter_cons_of_neg keep]
      split
      · exact ih _
      · rw [List.filter_cons_of_neg keep,ih,List.filter_cons_of_neg keep]

/-! ## Names that are cut -/

private theorem firstNamed_go (a : α) : ∀ (l out : List α) (seen : Std.HashSet String),
    a ∈ (l.foldl (init := (out,seen)) fun (out,seen) a =>
      if seen.contains (view a).name then (out,seen) else (a :: out,seen.insert (view a).name)).1 ↔
      a ∈ out ∨ seen.contains (view a).name = false ∧ standing view (view a).name l = some a := by
  intro l
  induction l with
  | nil => simp [standing]
  | cons b l ih =>
    intro out seen
    rw [List.foldl_cons]
    by_cases old : seen.contains (view b).name = true
    · simp only [old,ite_true]
      rw [ih]
      by_cases same : (view b).name = (view a).name
      · rw [same] at old
        simp [old]
      · rw [behind view same]
    · simp only [old,ite_false,Bool.false_eq_true]
      rw [ih]
      by_cases same : (view b).name = (view a).name
      · rw [ahead view same,← same]
        have : (seen.insert (view b).name).contains (view b).name = true := by simp
        simp only [this,Bool.true_eq_false,false_and,or_false,List.mem_cons,Option.some.injEq]
        have old : seen.contains (view b).name = false := by simpa using old
        simp only [old,true_and]
        exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl,fun h => h.elim .inr fun h => .inl h.symm⟩
      · rw [behind view same]
        have : (seen.insert (view b).name).contains (view a).name = seen.contains (view a).name := by
          rw [Std.HashSet.contains_insert]
          simp [same]
        rw [this,List.mem_cons]
        have : a ≠ b := fun h => same (by rw [h])
        simp [this]

/-- What is left are those that come first with their name. -/
theorem firstNamed_mem {l : List α} {a : α} : a ∈ firstNamed view l ↔ standing view (view a).name l = some a := by
  unfold firstNamed
  rw [List.mem_reverse,firstNamed_go]
  simp

/-- **Of several with one cut name the least name before counts**, if a name says all. -/
theorem cutNamed_mem {rename : α → α} {l : List α} (single : ∀ a ∈ l, ∀ b ∈ l, (view a).name = (view b).name → a = b) {w : α} :
    w ∈ cutNamed view rename l ↔ ∃ v ∈ l, w = rename v ∧ ∀ u ∈ l, (view (rename u)).name = (view (rename v)).name → (view v).name ≤ (view u).name := by
  unfold cutNamed
  rw [firstNamed_mem]
  have sorted : (l.mergeSort fun a b => decide ((view a).name ≤ (view b).name)).Pairwise fun a b => (view a).name ≤ (view b).name :=
    (List.pairwise_mergeSort (le := fun a b => decide ((view a).name ≤ (view b).name)) (fun a b c h k => by simpa using Std.le_trans (by simpa using h) (by simpa using k))
      (fun a b => by simpa using Std.le_total (a := (view a).name) (b := (view b).name)) l).imp fun h => by simpa using h
  have mem (a : α) : a ∈ (l.mergeSort fun a b => decide ((view a).name ≤ (view b).name)) ↔ a ∈ l := List.mem_mergeSort
  generalize (l.mergeSort fun a b => decide ((view a).name ≤ (view b).name)) = s at sorted mem
  -- The first in the sorted list is the least.
  have least : ∀ {s : List α}, s.Pairwise (fun a b => (view a).name ≤ (view b).name) → ∀ {n : String} {w : α}, standing view n (s.map rename) = some w →
      ∃ v ∈ s, w = rename v ∧ (view w).name = n ∧ ∀ u ∈ s, (view (rename u)).name = n → (view v).name ≤ (view u).name := by
    intro s h
    induction h with
    | nil => intro n w found; cases found
    | @cons a s first rest ih =>
      intro n w found
      rw [List.map_cons] at found
      by_cases same : (view (rename a)).name = n
      · rw [ahead view same,Option.some.injEq] at found
        subst found
        refine ⟨a,List.mem_cons_self,rfl,same,fun u mu _ => ?_⟩
        rcases List.mem_cons.mp mu with rfl | mu
        · exact Std.le_refl _
        · exact first u mu
      · rw [behind view same] at found
        obtain ⟨v,mv,is,at_,low⟩ := ih found
        refine ⟨v,List.mem_cons_of_mem _ mv,is,at_,fun u mu e => ?_⟩
        rcases List.mem_cons.mp mu with rfl | mu
        · exact absurd e same
        · exact low u mu e
  constructor
  · intro found
    obtain ⟨v,mv,is,_,low⟩ := least sorted found
    exact ⟨v,(mem v).mp mv,is,fun u mu e => low u ((mem u).mpr mu) (by rw [e,is])⟩
  · rintro ⟨v,mv,rfl,low⟩
    cases found : standing view (view (rename v)).name (s.map rename) with
    | none =>
      unfold standing at found
      rw [List.find?_eq_none] at found
      exact absurd (by simp) (found _ (List.mem_map_of_mem ((mem v).mpr mv)))
    | some w =>
      obtain ⟨v',mv',rfl,at_,low'⟩ := least sorted found
      have one := low v' ((mem v').mp mv') at_
      have two := low' v ((mem v).mpr mv) rfl
      rw [single v' ((mem v').mp mv') v mv (Std.le_antisymm two one)]

theorem cutNamed_sub {rename : α → α} {l : List α} {w : α} (h : w ∈ cutNamed view rename l) : ∃ v ∈ l, w = rename v := by
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ((firstNamed_mem view).mp h))
  exact ⟨v,List.mem_mergeSort.mp mem,rfl⟩

/-- Cutting looks at nothing but names. -/
theorem cutNamed_map {β : Type} {view' : β → Wish} {rename : α → α} {rename' : β → β} {l : List α} (f : α → β) (called : ∀ a, (view' (f a)).name = (view a).name)
    (same : ∀ a, f (rename a) = rename' (f a)) : (cutNamed view rename l).map f = cutNamed view' rename' (l.map f) := by
  have go : ∀ (l out : List α) (seen : Std.HashSet String),
      (l.foldl (init := (out,seen)) fun (out,seen) a =>
        if seen.contains (view a).name then (out,seen) else (a :: out,seen.insert (view a).name)).1.map f =
      ((l.map f).foldl (init := (out.map f,seen)) fun (out,seen) (a : β) =>
        if seen.contains (view' a).name then (out,seen) else (a :: out,seen.insert (view' a).name)).1 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro out seen
      rw [List.map_cons,List.foldl_cons,List.foldl_cons]
      dsimp only
      rw [called]
      split
      · exact ih _ _
      · exact ih _ _
  unfold cutNamed firstNamed
  rw [List.map_reverse,go]
  congr 2
  rw [List.map_nil,List.map_map]
  have : f ∘ rename = rename' ∘ f := funext same
  rw [this,← List.map_map,List.map_mergeSort (r := fun a b => decide ((view a).name ≤ (view b).name)) (s := fun a b => decide ((view' a).name ≤ (view' b).name)) (f := f)
      fun _ _ _ _ => by rw [called,called]]

/-- A wish with a cut name. -/
def Wish.cut (last : Bool) (w : Wish) : Wish := {w with name := PeLink.Link.cut last w.name}

end PeLink.Link
