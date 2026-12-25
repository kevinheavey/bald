import SameLibrary

/-! An example for `owner_first` and `owner_open`, so that their assumptions can hold together: a link of one library with the symbol `f`. The reference takes `f`
from it, and leaves `g` open. -/
open SystemLink
namespace bald_resolve_bind_undefined.OwnerExample

def symbol : SharedSymbol where
  «name» := "f"
  version := none
  hidden := false
  binding := 1
  kind := 1
  visibility := 0
  defined := true
  absolute := true
  value := 7
  size := 4

/-- A library with this symbol. -/
def lib : SharedFile := {(default : SharedFile) with path := "l.so", machine := .x86, soname := "l.so", symbols := #[symbol]}

/-- What the layout gives by itself, which isn't `f`. -/
abbrev given : Outlook := ({} : Request).supplied

private theorem free : given.supplied.contains "f" = false := by
  unfold given Request.supplied
  rw [Std.HashSet.contains_ofList]
  decide +kernel

private theorem gnu : given.lld = false := rfl

private theorem summary : lib.summary given = ⟨"l.so",#[⟨"f",0,.shared (symbol.meets false)⟩],#[]⟩ := by
  have := free
  have := gnu
  simp_all [SharedFile.summary,lib,symbol,List.range'_succ]

private theorem assigned : ({} : Request).assigned = [] := by decide +kernel

/-- The link that has read the library, and nothing else. -/
theorem chosen : ∃ c, ({} : Request).Chooses [.shared lib false] c [.shared lib (lib.summary given)] := by
  obtain ⟨c,start⟩ : ∃ c, ({} : Request).begin_ = .ok c := ⟨_,rfl⟩
  obtain ⟨history,multiple,machine⟩ := Request.begin_history start
  obtain ⟨c',load⟩ : ∃ c', c.load (.shared lib true (lib.summary given)) = .ok c' := by
    cases start
    rw [summary]
    simp [Choosing.load,Choosing.split,CoreLink.Table.add,CoreLink.Table.put,CoreLink.Table.need,CoreLink.Table.define,lib,require]
    exact ⟨_,rfl⟩
  have honest : (Candidate.shared lib true (lib.summary given)).Honest ({} : Request).supplied := rfl
  have has : (Input.shared lib false).Has ({} : Request).supplied (.shared lib true (lib.summary given)) := .shared lib false
  obtain ⟨e,enters,past,multiple',machine'⟩ := Choosing.load_history (supplied := ({} : Request).supplied) history honest load
  cases e with
  | object => cases enters
  | shared k s =>
    obtain ⟨rfl,rfl⟩ := enters
    refine ⟨c',past,⟨multiple'.trans multiple,machine'.trans machine⟩,fun before e after eq => ?_⟩
    obtain ⟨rfl,rfl,rfl⟩ : before = [] ∧ e = .shared lib (lib.summary given) ∧ after = [] := by
      cases before with
      | nil => cases eq; exact ⟨rfl,rfl,rfl⟩
      | cons _ before => simp at eq
    refine ⟨_,List.mem_cons_self,_,has,⟨rfl,rfl⟩,.inr ?_⟩
    simp [Choosing.Reason]

private theorem objects (n : String) : ∀ a b lost, Entered.object a b lost ∈ [Entered.shared lib (lib.summary given)] → ∀ o ∈ (a.summary lost).offers, o.name ≠ n := by
  intro a b lost mem; simp at mem

/-- **The assumptions of `owner_first` and `owner_open` hold together.** -/
theorem owner_holds : ∃ c, ({} : Request).Chooses [.shared lib false] c [.shared lib (lib.summary given)] ∧
    (∃ j, c.libraries[j]? = some lib ∧ c.owner "f" = (.shared j 0,false)) ∧ c.owner "g" = (.undefined,false) := by
  obtain ⟨c,chosen⟩ := chosen
  refine ⟨c,chosen,owner_first chosen (k := 0) (by simp [assigned]) (objects _) rfl (by simp) ?_,
    owner_open chosen (by simp [assigned]) (objects _) fun file mem => ?_⟩
  · have := free
    simp_all [SharedFile.supplier,SharedFile.answersTo,lib,symbol]
  · obtain rfl : file = lib := by simpa [libraries] using mem
    simp [SharedFile.supplier,SharedFile.answersTo,lib,symbol]

#print axioms owner_holds
end bald_resolve_bind_undefined.OwnerExample
