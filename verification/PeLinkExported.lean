import PeLinkStages
import PeLinkRows
import PeLinkMergingFacts

/-! When an export table is the one that the command asks for (`Exported` in PeLinkStages), in terms of the rows that a linker plans.
See clanker-docs/pe-link-claim.md.

A `Row` is one export of the plan, with a name, a number and what it leads to. `Row.Answers` says that it is what some `Ask` wants. Bald's
planner is proved to return such rows, and its writer to store them, so the two meet in `exported_rows`. -/
namespace PeLink.Meaning
open CoreLink
open PeLink.Link (mergeWindows mergeGnu windows_wishes gnu_wishes cutNamed firstNamed cutNamed_map cutNamed_mem Wish.cut)

/-- A row is what `a` asks for. -/
structure Row.Answers (r : Row) (a : Ask) : Prop where
  name : a.nameless = true ∨ r.nameless = false ∧ a.name = r.name
  nameless : r.nameless = true → a.nameless = true
  ordinal : a.ordinal.all (· == r.ordinal) = true
  target : match r.target with
    | .inl t => a.target = .inl (.forward t)
    | .inr s => a.target = .inr s

/-- **The rows are the ones that the command asks for.** -/
structure Planned (l : Link) (rows : List Row) : Prop where
  all : ∀ a ∈ l.asked, ∃ r ∈ rows, r.Answers a
  only : ∀ r ∈ rows, ∃ a ∈ l.asked, r.Answers a ∧ (r.nameless = false → a.name = r.name)

/-- A row that grants what an `Ask` wishes is an answer to it. An `Ask` never has an address. -/
theorem Row.Grants.answers {r : Row} {a : Ask} (h : r.Grants a.wish) (named : ∀ n, a.target ≠ .inl (.address n)) : r.Answers a := by
  obtain ⟨called,nameless,ordinal,target⟩ := h
  obtain ⟨n,t,o,less,d,m,by_⟩ := a
  obtain ⟨rn,rl,ro,rt⟩ := r
  refine ⟨?_,?_,ordinal,?_⟩
  · dsimp only [Ask.wish] at called nameless ⊢
    cases rl <;> simp_all
  · dsimp only [Ask.wish] at nameless ⊢
    intro h
    rw [← nameless,h]
  · rcases t with (_ | t) | t
    · exact absurd rfl (named _)
    all_goals
      dsimp only [Ask.wish] at target
      cases rt <;> simp_all

/-- Rows for exactly the wishes that are left are the ones that the command asks for. -/
theorem planned_grants {l : Link} {rows : List Row} (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (all : ∀ w ∈ l.asked.map Ask.wish, ∃ r ∈ rows, r.Grants w) (only : ∀ r ∈ rows, ∃ w ∈ l.asked.map Ask.wish, r.Grants w) : Planned l rows where
  all a mem := by
    obtain ⟨r,there,grants⟩ := all _ (List.mem_map_of_mem mem)
    exact ⟨r,there,grants.answers (named a mem)⟩
  only r mem := by
    obtain ⟨w,there,grants⟩ := only r mem
    obtain ⟨a,asked,rfl⟩ := List.mem_map.mp there
    exact ⟨a,asked,grants.answers (named a asked),fun _ => grants.name.symm⟩

/-- The rules of LLD for the requests `asks`, if a linker follows them. -/
theorem planned_windows {l : Link} {rows : List Row} {asks : List Ask} (is : l.asked = (mergeWindows Ask.wish ({· with directive := false}) asks).chosen)
    (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (all : ∀ w ∈ (mergeWindows id ({· with directive := false}) (asks.map Ask.wish)).chosen, ∃ r ∈ rows, r.Grants {w with directive := false})
    (only : ∀ r ∈ rows, ∃ w ∈ (mergeWindows id ({· with directive := false}) (asks.map Ask.wish)).chosen, r.Grants {w with directive := false}) :
    Planned l rows := by
  rw [← windows_wishes Ask.wish ({· with directive := false}) ({· with directive := false}) asks fun _ => rfl,← is] at all only
  refine planned_grants named (fun w mem => ?_) fun r mem => ?_
  · obtain ⟨r,there,grants⟩ := all w mem
    exact ⟨r,there,grants.name,grants.nameless,grants.ordinal,grants.target⟩
  · obtain ⟨w,there,grants⟩ := only r mem
    exact ⟨w,there,grants.name,grants.nameless,grants.ordinal,grants.target⟩

/-- The rules of GNU ld. -/
theorem planned_gnu {l : Link} {rows : List Row} {asks : List Ask}
    (is : l.asked = (mergeGnu Ask.wish (fun a r => {a with ordinal := r.ordinal, nameless := r.nameless}) asks).chosen)
    (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (all : ∀ w ∈ (mergeGnu id (fun _ w => w) (asks.map fun a => {a.wish with marks := []})).chosen, ∃ r ∈ rows, r.Grants {w with directive := false})
    (only : ∀ r ∈ rows, ∃ w ∈ (mergeGnu id (fun _ w => w) (asks.map fun a => {a.wish with marks := []})).chosen, r.Grants {w with directive := false}) :
    Planned l rows := by
  rw [← gnu_wishes Ask.wish (fun a r => {a with ordinal := r.ordinal, nameless := r.nameless}) asks fun a w => by simp [Ask.wish],← is] at all only
  refine planned_grants named (fun w mem => ?_) fun r mem => ?_
  · obtain ⟨a,asked,rfl⟩ := List.mem_map.mp mem
    obtain ⟨r,there,grants⟩ := all _ (List.mem_map_of_mem asked)
    exact ⟨r,there,grants.name,grants.nameless,grants.ordinal,grants.target⟩
  · obtain ⟨w,there,grants⟩ := only r mem
    obtain ⟨a,asked,rfl⟩ := List.mem_map.mp there
    exact ⟨_,List.mem_map_of_mem asked,grants.name,grants.nameless,grants.ordinal,grants.target⟩

/-- Without `--export-all-symbols` the command asks for what the options and the objects say. -/
theorem wanting_plain {l : Link} (h : l.exportsAll = false) : l.wanting = l.options.exports := by
  have none_ : l.automatic = [] := by unfold Link.automatic; split <;> simp [Link.definitions,h,cutNamed,firstNamed]
  simp [Link.wanting,none_]

/-- Unless GNU ld cuts names, that is all. -/
theorem asked_whole {l : Link} (h : (l.options.bfd && l.options.job.killAt) = false) : l.asked = l.wanting := by simp [Link.asked,h]

/-- What a DLL is asked for if it exports definitions that nobody named. -/
theorem asked_wishes (l : Link) : l.wanting.map Ask.wish = joined (!l.options.bfd) (l.options.exports.map Ask.wish) (l.automatic.map Ask.wish) := by
  have named (b : List Ask) (n : String) : (Std.HashSet.ofList (b.map (·.name))).contains n = (b.map Ask.wish).any (·.name == n) := by
    rw [Std.HashSet.contains_ofList]
    exact Bool.eq_iff_iff.mpr (by simp [Ask.wish])
  unfold Link.wanting joined
  dsimp only
  have kept : (l.options.exports.filter fun a => !(a.directive && (if l.options.bfd then ∅ else Std.HashSet.ofList (l.automatic.map (·.name))).contains a.name)).map Ask.wish =
      (l.options.exports.map Ask.wish).filter fun w => !(!l.options.bfd && w.directive && (l.automatic.map Ask.wish).any (·.name == w.name)) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun a _ => ?_
    simp only [Function.comp_apply,← named]
    cases l.options.bfd <;> simp [Ask.wish]
  rw [List.map_append,kept]
  congr 1
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun a _ => ?_
  simp only [Function.comp_apply,named,kept]
  rfl

/-- Lists that say the same say the same of cut names too. -/
theorem cut_same {last : Bool} {A B : List Link.Wish} (single : ∀ a ∈ A.map unmarked, ∀ b ∈ A.map unmarked, a.name = b.name → a = b)
    (same : ∀ w, w ∈ A.map unmarked ↔ w ∈ B.map unmarked) (w : Link.Wish) :
    w ∈ (cutNamed id (Wish.cut last) A).map unmarked ↔ w ∈ (cutNamed id (Wish.cut last) B).map unmarked := by
  rw [cutNamed_map (view' := id) (rename' := Wish.cut last) id unmarked (fun _ => rfl) (fun _ => rfl),
    cutNamed_map (view' := id) (rename' := Wish.cut last) id unmarked (fun _ => rfl) (fun _ => rfl),cutNamed_mem id single,
    cutNamed_mem id fun a ma b mb => single a ((same a).mpr ma) b ((same b).mpr mb)]
  simp only [same]

/-- The names of definitions after LLD cut them. -/
theorem automatic_cut {l : Link} (cuts : l.options.cuts = true) : l.automatic.map Ask.wish = cutNamed id (Wish.cut false) (l.definitions.map Ask.wish) := by
  unfold Link.automatic
  rw [ite_eq_left cuts]
  exact cutNamed_map _ _ (fun _ => rfl) fun _ => rfl

private theorem planned_same {l : Link} {rows : List Row} {W : List Link.Wish} (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (same : ∀ w, w ∈ W.map unmarked ↔ w ∈ (l.asked.map Ask.wish).map unmarked)
    (all : ∀ w ∈ W, ∃ r ∈ rows, r.Grants {w with directive := false}) (only : ∀ r ∈ rows, ∃ w ∈ W, r.Grants {w with directive := false}) : Planned l rows := by
  refine planned_grants named (fun w mem => ?_) fun r mem => ?_
  · obtain ⟨v,mv,is⟩ := List.mem_map.mp ((same _).mpr (List.mem_map_of_mem mem))
    simp only [unmarked,Link.Wish.mk.injEq] at is
    obtain ⟨one,two,three,four,five,_⟩ := is
    obtain ⟨r,there,grants⟩ := all v mv
    refine ⟨r,there,grants.name.trans one,grants.nameless.trans five,four ▸ grants.ordinal,?_⟩
    rw [← two,← three]
    exact grants.target
  · obtain ⟨v,mv,grants⟩ := only r mem
    obtain ⟨w,mw,is⟩ := List.mem_map.mp ((same _).mp (List.mem_map_of_mem mv))
    simp only [unmarked,Link.Wish.mk.injEq] at is
    obtain ⟨one,two,three,four,five,_⟩ := is
    refine ⟨w,mw,grants.name.trans one.symm,grants.nameless.trans five.symm,four ▸ grants.ordinal,?_⟩
    rw [two,three]
    exact grants.target

private theorem wanting_same {l : Link} {chosen own : List Link.Wish}
    (merged : ∀ w, w ∈ chosen.map unmarked ↔ w ∈ (l.options.exports.map Ask.wish).map unmarked)
    (listed : ∀ w, w ∈ own.map unmarked ↔ w ∈ (l.automatic.map Ask.wish).map unmarked) (w : Link.Wish) :
    w ∈ (joined (!l.options.bfd) chosen own).map unmarked ↔ w ∈ (l.wanting.map Ask.wish).map unmarked := by
  rw [asked_wishes,joined_unmarked,joined_unmarked]
  simp only [joined,List.mem_append,List.mem_filter,merged,listed,Bool.not_eq_true',List.any_eq_false,Bool.and_eq_false_iff]

/-- **A DLL that exports every definition**: rows for the requests that are left and for the definitions that the claim lists, whatever their order,
are what the command asks for. -/
theorem planned_all {l : Link} {rows : List Row} {chosen own : List Link.Wish} (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (whole : (l.options.bfd && l.options.job.killAt) = false)
    (merged : ∀ w, w ∈ chosen.map unmarked ↔ w ∈ (l.options.exports.map Ask.wish).map unmarked)
    (listed : ∀ w, w ∈ own.map unmarked ↔ w ∈ (l.automatic.map Ask.wish).map unmarked)
    (all : ∀ w ∈ joined (!l.options.bfd) chosen own, ∃ r ∈ rows, r.Grants {w with directive := false})
    (only : ∀ r ∈ rows, ∃ w ∈ joined (!l.options.bfd) chosen own, r.Grants {w with directive := false}) : Planned l rows :=
  planned_same named (fun w => by rw [asked_whole whole]; exact wanting_same merged listed w) all only

/-- **The same if GNU ld cuts the names.** -/
theorem planned_cut {l : Link} {rows : List Row} {chosen own : List Link.Wish} (named : ∀ a ∈ l.asked, ∀ n, a.target ≠ .inl (.address n))
    (cuts : (l.options.bfd && l.options.job.killAt) = true)
    (single : ∀ a ∈ (joined false chosen own).map unmarked, ∀ b ∈ (joined false chosen own).map unmarked, a.name = b.name → a = b)
    (merged : ∀ w, w ∈ chosen.map unmarked ↔ w ∈ (l.options.exports.map Ask.wish).map unmarked)
    (listed : ∀ w, w ∈ own.map unmarked ↔ w ∈ (l.automatic.map Ask.wish).map unmarked)
    (all : ∀ w ∈ cutNamed id (Wish.cut true) (joined false chosen own), ∃ r ∈ rows, r.Grants {w with directive := false})
    (only : ∀ r ∈ rows, ∃ w ∈ cutNamed id (Wish.cut true) (joined false chosen own), r.Grants {w with directive := false}) : Planned l rows := by
  have bfd : (!l.options.bfd) = false := by simp only [Bool.and_eq_true] at cuts; simp [cuts.1]
  refine planned_same named (fun w => ?_) all only
  have : l.asked.map Ask.wish = cutNamed id (Wish.cut true) (l.wanting.map Ask.wish) := by
    unfold Link.asked
    rw [ite_eq_left cuts]
    exact cutNamed_map _ _ (fun _ => rfl) fun _ => rfl
  rw [this]
  exact cut_same single (fun w => by have := wanting_same merged listed w; rwa [bfd] at this) w

/-- The addresses of the symbols that rows lead to are those of the definitions. -/
def Reached (l : Link) (im : Image) (rows : List Row) (place : String → Nat) : Prop :=
  ∀ r ∈ rows, ∀ s, r.target = .inr s → ∃ t offset, l.named s = .ok (.place t offset) ∧ im.reach t offset = some (place s)

theorem Row.Answers.serves {l : Link} {im : Image} {rows : List Row} {place : String → Nat} {r : Row} {a : Ask}
    (h : r.Answers a) (mem : r ∈ rows) (reached : Reached l im rows place) : l.Serves im (r.shown place) a := by
  have name : a.nameless = true ∨ a.name ∈ (r.shown place).names := by
    rcases h.name with h | ⟨named,same⟩
    · exact .inl h
    · exact .inr (by simp [shown,named,same])
  refine ⟨name,h.ordinal,?_⟩
  have target := h.target
  cases is : r.target with
  | inl t =>
    simp only [is] at target
    rw [target]
    simp [shown,is]
  | inr s =>
    simp only [is] at target
    obtain ⟨t,offset,named,at_⟩ := reached r mem s is
    rw [target]
    simp [shown,is,named,at_]

/-- **The export stage.** If the loader finds the planned rows, they are what was asked for, and lead where they should. -/
theorem exported_rows {l : Link} {x : Output} {im : Image} {rows : List Row} {place : String → Nat} (planned : Planned l rows)
    (reached : Reached l im rows place) (found : ∀ e, e ∈ x.view.exports.toList ↔ ∃ r ∈ rows, r.shown place = e)
    (titled : l.Titled x) : Exported l x im where
  all a mem := by
    obtain ⟨r,there,answers⟩ := planned.all a mem
    exact ⟨_,(found _).mpr ⟨r,there,rfl⟩,answers.serves there reached⟩
  only e mem := by
    obtain ⟨r,there,rfl⟩ := (found e).mp mem
    obtain ⟨a,asked,answers,named⟩ := planned.only r there
    have serves := answers.serves there reached
    refine ⟨fun none_ => ⟨a,asked,?_,serves⟩,fun n mem => ?_⟩
    · cases is : r.nameless with
      | true => exact answers.nameless is
      | false => simp [Row.shown,is] at none_
    · cases is : r.nameless with
      | true => simp [Row.shown,is] at mem
      | false =>
        simp only [Row.shown,is,Bool.false_eq_true,ite_false,List.mem_singleton] at mem
        exact ⟨a,asked,(named is).trans mem.symm,serves⟩
  titled := titled

end PeLink.Meaning
