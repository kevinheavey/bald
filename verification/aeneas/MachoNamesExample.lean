import MachoNamesFit
import MachoSmallNames

/-! `_al2` stands for `_al`, and that for `_t`. Bald reads `_al2` first, which has to wait. Then the names of `MachoSmallNames` mean the right things. -/
open Aeneas Aeneas.Std Result bald_macho_aliases
open MachoLink MachoLink.Bald MachoLink.Meaning
open MachoAliasChains MachoSmallNames
namespace MachoNamesExample

def meanings : settle.Meanings (String → Option Sense) String where
  follow w a r := match w r with | some m => ok (true,Function.update w a (some m)) | none => ok (false,w)

def waiting : settle.Waiting (String → List Std.Usize) String where
  wait w r i := ok (Function.update w r (w r ++ [i]))
  resume w n q := if room : (q.val ++ w n).length ≤ Std.Usize.max then ok (Function.update w n [],.from (q.val ++ w n) room) else fail .panic

theorem follows_ : Follows meanings id := by
  intro w a r
  cases h : w r with
  | none => simp only [id,h]; exact ⟨w,by simp [meanings,h],rfl⟩
  | some m => simp only [id,h]; exact ⟨_,by simp only [meanings,h],rfl⟩

theorem parks : Parks waiting fun w n => (w n).map (·.val) where
  wait w r i _ := ⟨_,rfl,by funext n; by_cases c : n = r <;> simp [c]⟩
  resume w n q room := by
    have room : (q.val ++ w n).length ≤ Std.Usize.max := by simpa using room
    refine ⟨Function.update w n [],.from (q.val ++ w n) room,dite_eq_left room,?_,by simp⟩
    funext k; by_cases c : k = n <;> simp [c]

def copy : core.marker.Copy String := ⟨⟨fun x => ok x,fun x _ => ok x⟩⟩

/-- Each alias, after what it stands for. -/
def pairs : Slice (String × String) := .from [("_al","_al2"),("_t","_al")] (by scalar_tac)

theorem pairs_val : pairs.val = [("_al","_al2"),("_t","_al")] := Slice.from_val _ _

theorem settled : ∃ m w, settle.settle copy meanings waiting pairs (.from [0#usize,1#usize] (by scalar_tac)) start (fun _ => []) = ok (m,w) ∧
    Settled pairs.val start m (fun n => (w n).map (·.val)) :=
  settle_is copy follows_ parks (by simp [pairs_val]) (by simp [pairs_val]; scalar_tac) (by simp [pairs_val]; rfl) start (fun _ => []) (by rw [pairs_val]; simp [start,header,stub]) fun _ => rfl

theorem right (now : String → Option Sense) : MachoNamesFit.Right id (selected now) link start := by
  intro n
  change resolved.aliased n = none → resolved.home (.global n) ≠ .missing → _ ∨ ∃ h, start n = some h ∧ h.Is _ link (resolved.home (.global n))
  have homes := homes_are
  rw [show (names.filter fun n => n != "_al" && n != "_al2") = ["_main","_t","_buf","_malloc",header,stub,"_n"] by decide] at homes
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at homes
  revert n
  refine by_name ?_ fun n h _ there => ?_
  · simp only [names,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    refine ⟨fun _ _ => .inr ⟨_,rfl,?_⟩,fun _ _ => .inr ⟨_,rfl,?_⟩,fun _ _ => .inr ⟨_,rfl,?_⟩,fun _ _ => .inr ⟨_,rfl,?_⟩,fun a => ?_,fun _ _ => .inr ⟨_,rfl,?_⟩,fun _ _ => .inr ⟨_,rfl,?_⟩,
      fun _ _ => .inl (.inl rfl),fun a => ?_⟩
    · rw [homes.1]; exact ⟨0,0,rfl,rfl⟩
    · rw [homes.2.1]; exact ⟨1,0,rfl,rfl⟩
    · rw [homes.2.2.1]; rfl
    · rw [homes.2.2.2.1]; exact ⟨_,rfl,rfl⟩
    · rw [aliased_is] at a; simp at a
    · rw [homes.2.2.2.2.1]; rfl
    · rw [homes.2.2.2.2.2.1]; exact ⟨2,0,32,rfl,rfl,symbol stub (.inside 0) 32,by change _ ∈ [_]; simp,rfl,rfl,rfl⟩
    · rw [aliased_is] at a; simp at a
  · rw [home_none h] at there
    left; right
    refine ⟨by by_contra c; simp [c] at there,fun e => h (by simp [e,names])⟩

/-- **What `_al2`, `_t` and the rest mean** in `main.o` and `b.o`. -/
theorem fit : ∃ m w, settle.settle copy meanings waiting pairs (.from [0#usize,1#usize] (by scalar_tac)) start (fun _ => []) = ok (m,w) ∧ m "_al2" = some (.place 1 4) ∧
    ∀ (i j : Nat) (p : ObjectFile) (s : Symbol), link.files[i]? = some p → p.symbols[j]? = some s → link.job.resolved.home (link.job.resolved.referent i j) ≠ .missing →
      Dropped s.name ∨ ∃ h, m s.name = some h ∧ h.Is (selected m) link (link.job.resolved.home (link.job.resolved.referent i j)) := by
  obtain ⟨m,w,run,is⟩ := settled
  refine ⟨m,w,run,?_,fun i j p s file at_ there => ?_⟩
  · rw [is.same ("_al","_al2") (by simp [pairs_val]),is.same ("_t","_al") (by simp [pairs_val]),is.others "_t" (by simp [pairs_val])]; rfl
  · refine MachoNamesFit.names_fit (f := id) (x := selected m) (l := link) exact (fun g _ t a => congrArg Referent.global (follows _ _ a)) (pairs := pairs.val) (fun t a => ?_) Function.injective_id ?_ is (right m) (fun _ => rfl)
      (fun n h => ?_) (fun i j p s t file at_ _ loc => (symbols_are file at_).2 t loc) file at_ (symbols_are file at_).1 there
    · rw [pairs_val]
      change _ ↔ ∃ real alias_, resolved.aliased alias_ = some real ∧ _
      simp only [aliased_is,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false,id]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact ⟨_,_,rfl,rfl,rfl⟩
        · exact ⟨_,_,rfl,rfl,rfl⟩
      · rintro ⟨real,name_,h,rfl,rfl⟩
        split at h
        · cases h; rename_i h; exact .inr ⟨rfl,h⟩
        · split at h
          · cases h; rename_i h; exact .inl ⟨rfl,h⟩
          · cases h
    · rw [pairs_val]; simp [start,header,stub]
    · change Dropped (resolved.follow n) at h
      rw [follow_is] at h
      split at h
      · simp [Dropped,headerNames] at h
      · exact h

#print axioms settled
#print axioms fit
end MachoNamesExample
