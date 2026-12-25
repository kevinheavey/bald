import CoreLinkLoop
import SystemLinkFrames

/-! What the reader of `.eh_frame` finds: records one after another, with the relocations inside each, up to the end or a
zero word. -/
namespace SystemLink.Frames
open Relr.Elf CoreLink

/-- The relocations from number `next` up to `after` lie from `first` to before `stop`, and the next one doesn't. -/
structure Rows (c : Contribution) (first stop next after : Nat) (rs : Array Reloc) : Prop where
  upto : next ≤ after ∧ after ≤ c.relocs.size
  all : rs = c.relocs.extract next after
  inside : ∀ i, next ≤ i → i < after → first ≤ c.relocs[i]!.offset ∧ c.relocs[i]!.offset < stop
  ends : after < c.relocs.size → stop ≤ c.relocs[after]!.offset

/-- The records end at `p`: with the section, or at a zero word. -/
def Ends (c : Contribution) (m : Machine) (p next : Nat) : Prop :=
  c.data.size ≤ p ∧ next = c.relocs.size ∨ p+4 ≤ c.data.size ∧ m.read c.data p 4 = 0 ∧ ordered c p next = true

/-- The records from `p` on, whose relocations start at number `next`. -/
inductive Split (c : Contribution) (m : Machine) : Nat → Nat → List Record → Prop
  | done {p next} : next ≤ c.relocs.size → Ends c m p next → Split c m p next []
  | more {p next after relocs rs} (len id : Nat) : m.read c.data p 4 = len → m.read c.data (p+4) 4 = id → 4 ≤ len → len < 0xfffffff0 →
      p+4+len ≤ c.data.size → id ≤ p+4 → Rows c (p+8) (p+4+len) next after relocs → Split c m (p+4+len) after rs →
      Split c m p next (⟨p,4+len,if id == 0 then none else some (p+4-id),relocs⟩ :: rs)

theorem rows (c : Contribution) (first stop : Nat) : ∀ (next : Nat) (out all : Array Reloc) (after : Nat), next ≤ c.relocs.size →
    relocsIn c first stop next out = .ok (all,after) → ∃ rs, all = out ++ rs ∧ Rows c first stop next after rs := by
  intro next
  induction h : c.relocs.size-next generalizing next with
  | zero =>
    intro out all after le run
    have : ¬(next < c.relocs.size ∧ c.relocs[next]!.offset < stop) := by omega
    rw [relocsIn,dite_eq_right this] at run
    cases run
    exact ⟨#[],by simp,⟨Nat.le_refl _,le⟩,by simp; omega,by omega,by omega⟩
  | succ n ih =>
    intro out all after le run
    rw [relocsIn] at run
    split at run
    · rename_i here
      cases ok_ : require (first ≤ c.relocs[next]!.offset) "relocated .eh_frame header" with
      | error e => simp [ok_,bind,Except.bind] at run
      | ok u =>
      have low : first ≤ c.relocs[next]!.offset := by simpa using require_ok.mp ok_
      simp only [ok_,bind,Except.bind] at run
      obtain ⟨rs,rfl,r⟩ := ih (next+1) (by omega) _ _ _ (by omega) run
      refine ⟨c.relocs.extract next after,?_,⟨by have := r.upto; omega,r.upto.2⟩,rfl,fun i a b => ?_,r.ends⟩
      · have : next < after := by have := r.upto; omega
        rw [r.all,Array.push_eq_append,Array.append_assoc]
        congr 1
        apply Array.ext_getElem?
        intro i
        cases i with
        | zero =>
          have : c.relocs[next]! = c.relocs[next] := getElem!_pos ..
          simp [Array.getElem?_append,Array.getElem?_extract,this]
          omega
        | succ i => simp [Array.getElem?_append,Array.getElem?_extract]; simp only [show next+1+i = next+(i+1) by omega]; congr 1; simp; omega
      · by_cases same : i = next
        · subst same; exact ⟨low,here.2⟩
        · exact r.inside i (by omega) b
    · rename_i no
      cases run
      refine ⟨#[],by simp,⟨Nat.le_refl _,le⟩,by simp; omega,by omega,fun lt => ?_⟩
      have := not_and.mp no lt
      omega

private theorem from_ (c : Contribution) (m : Machine) : ∀ (n p next : Nat) (out all : Array Record), c.data.size-p = n → next ≤ c.relocs.size →
    recordsFrom c m p next out = .ok all → ∃ rs : List Record, all = out ++ rs.toArray ∧ Split c m p next rs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro p next out all left le run
  rw [recordsFrom] at run
  split at run
  · rename_i inside
    cases fit : require (p+4 ≤ c.data.size) "truncated .eh_frame record" with
    | error e => simp [fit,bind,Except.bind] at run
    | ok u =>
    have fits : p+4 ≤ c.data.size := by simpa using require_ok.mp fit
    simp only [fit,bind,Except.bind] at run
    by_cases zero : m.read c.data p 4 = 0
    · simp only [zero,beq_self_eq_true,ite_true] at run
      cases ok_ : require (ordered c p next) "unsorted .eh_frame relocations" with
      | error e => simp [ok_] at run
      | ok u =>
        simp only [ok_,pure,Except.pure,Except.ok.injEq] at run
        exact ⟨[],by simp [run],.done le (.inr ⟨fits,zero,by simpa using require_ok.mp ok_⟩)⟩
    · simp only [beq_iff_eq,zero,ite_false,require] at run
      generalize len : m.read c.data p 4 = l at run zero
      generalize ident : m.read c.data (p+4) 4 = id at run
      split at run
      · cases run
      rename_i v shape
      have good : 4 ≤ l ∧ l < 0xfffffff0 ∧ p+4+l ≤ c.data.size := by
        split at shape
        · rename_i yes; simpa [and_assoc] using yes
        · cases shape
      split at run
      · cases run
      rename_i w back
      have back : id ≤ p+4 := by
        split at back
        · rename_i yes; simpa using yes
        · cases back
      cases r : relocsIn c (p+8) (p+4+l) next with
      | error e => simp [r] at run
      | ok x =>
      obtain ⟨relocs,after⟩ := x
      simp only [r] at run
      obtain ⟨rs,sum,here⟩ := rows c _ _ _ _ _ _ le r
      obtain rfl : relocs = rs := by simpa using sum
      obtain ⟨more,rfl,rest⟩ := ih (c.data.size-(p+4+l)) (by omega) (p+4+l) after _ all rfl here.upto.2 run
      exact ⟨_ :: more,by simp,.more l id len ident good.1 good.2.1 good.2.2 back here rest⟩
  · cases ok_ : require (next == c.relocs.size) "unsorted .eh_frame relocations" with
    | error e => simp [ok_,bind,Except.bind] at run
    | ok u =>
      simp only [ok_,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at run
      have : next = c.relocs.size := by simpa using require_ok.mp ok_
      subst this
      exact ⟨[],by simp [run],.done le (.inl ⟨by omega,rfl⟩)⟩

private theorem read_all {c : Contribution} {m : Machine} {rs : Array Record} (run : records c m = .ok rs) :
    Split c m 0 0 rs.toList ∧ (∀ r ∈ rs, ∀ at_, r.cie = some at_ → ∃ x ∈ rs, x.start = at_ ∧ x.cie = none) ∧
      ∀ r ∈ rs, r.cie = none → readable c.data m r.start (r.start+r.size) = true := by
  unfold records at run
  cases all : recordsFrom c m 0 0 #[] with
  | error e => simp [all,bind,Except.bind] at run
  | ok out =>
  simp only [all,bind,Except.bind] at run
  split at run
  · cases run
  · rename_i loop
    simp only [pure,Except.pure,Except.ok.injEq] at run
    subst run
    have all_ : ∀ r ∈ out.toList, (∀ at_, r.cie = some at_ → ∃ x ∈ out, x.start = at_ ∧ x.cie = none) ∧
        (r.cie = none → readable c.data m r.start (r.start+r.size) = true) := by
      rw [← Array.forIn_toList] at loop
      refine CoreLink.loop_ok (P := fun seen _ => ∀ r ∈ seen, (∀ at_, r.cie = some at_ → ∃ x ∈ out, x.start = at_ ∧ x.cie = none) ∧
        (r.cie = none → readable c.data m r.start (r.start+r.size) = true)) loop (by simp) ?_
      intro before a after u s _ seen turn
      cases names : a.cie with
      | none =>
        simp only [names] at turn
        split at turn
        · cases turn
        · rename_i good
          simp only [pure,Except.pure,Except.ok.injEq] at turn
          refine ⟨_,turn.symm,fun r m => ?_⟩
          rcases List.mem_append.mp m with m | m
          · exact seen r m
          · obtain rfl := List.mem_singleton.mp m
            exact ⟨fun _ h => (by rw [names] at h; cases h),fun _ => by simpa using require_ok.mp good⟩
      | some at_ =>
        simp only [names] at turn
        split at turn
        · cases turn
        · rename_i there
          simp only [pure,Except.pure,Except.ok.injEq] at turn
          refine ⟨_,turn.symm,fun r m => ?_⟩
          rcases List.mem_append.mp m with m | m
          · exact seen r m
          · obtain rfl := List.mem_singleton.mp m
            refine ⟨fun x is => ?_,fun h => by rw [names] at h; cases h⟩
            rw [names] at is; cases is
            have : ∃ (i : Nat) (h : i < out.size), out[i].start = at_ ∧ out[i].cie = none := by simpa using require_ok.mp there
            obtain ⟨i,low,at_,none_⟩ := this
            exact ⟨_,Array.getElem_mem low,at_,none_⟩
    refine ⟨?_,fun r member => (all_ r (Array.mem_toList_iff.mpr member)).1,fun r member => (all_ r (Array.mem_toList_iff.mpr member)).2⟩
    obtain ⟨rs,rfl,s⟩ := from_ c m _ 0 0 #[] out rfl (Nat.zero_le _) all
    simpa using s

/-- **The reader splits a section into records without gaps**, and each frame description names a header among them. -/
theorem split {c : Contribution} {m : Machine} {rs : Array Record} (run : records c m = .ok rs) :
    Split c m 0 0 rs.toList ∧ ∀ r ∈ rs, ∀ at_, r.cie = some at_ → ∃ x ∈ rs, x.start = at_ ∧ x.cie = none := ⟨(read_all run).1,(read_all run).2.1⟩

/-- It accepts no damaged header. -/
theorem headers {c : Contribution} {m : Machine} {rs : Array Record} (run : records c m = .ok rs) :
    ∀ r ∈ rs, r.cie = none → readable c.data m r.start (r.start+r.size) = true := (read_all run).2.2

theorem Split.sizes {c : Contribution} {m : Machine} : ∀ {pos next : Nat} {rs : List Record}, Split c m pos next rs →
    ∀ r ∈ rs, 8 ≤ r.size ∧ r.start+r.size ≤ c.data.size := by
  intro pos next rs s
  induction s with
  | done => simp
  | more len id _ _ long _ inside _ _ _ ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl | m
    · simp only; omega
    · exact ih r m

theorem sizes {c : Contribution} {m : Machine} {rs : Array Record} (run : records c m = .ok rs) :
    ∀ r ∈ rs, 8 ≤ r.size ∧ r.start+r.size ≤ c.data.size := fun r m => (split run).1.sizes r (Array.mem_toList_iff.mpr m)

#print axioms split
#print axioms headers
end SystemLink.Frames
