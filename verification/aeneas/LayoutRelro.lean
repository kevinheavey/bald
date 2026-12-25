import DefaultStage
import LayoutPlaces

/-! The RELRO range of the default layout in the words of the claim about the layout: it covers every room that only startup changes, and nothing
that changes later. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge
namespace LayoutRelro
open LoadStage LayoutStage LayoutPlaces
variable {uses : Nat → Use} {rules : DefaultCalls.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits} {order : Slice LoadBody.Id}
  {ss ss' : List Step.Section} {r : bald_layout_default_addresses.Relro} {a : BaldStage.Addresses}

/-- The tests for RELRO fit what the claim says of the rooms. `k` is the number of an output section. -/
def Fits (uses : Nat → Use) (rules : DefaultCalls.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (k : Nat) (s : Step.Section) : Prop :=
  ((uses k).change = .early → (T s).relro = true) ∧
  ((uses k).change = .always → (T s).relro = false ∧ ((T s).lazy = true → rules.lazy.val ≤ (uses k).head))

def range (r : bald_layout_default_addresses.Relro) : Option (Nat × Nat) := if r.size.val = 0 then none else some (r.address.val,r.address.val + r.size.val)

theorem covered (S : DefaultStage.Shields rules T ss ss' r) (C : DefaultStage.Covers order ss' a) (fence : DefaultStage.Fenced r a) (on : rules.relro = true)
    (page : 4096 ∣ a.page) (own : 4096 ∣ rules.pages.relro.val)
    (keeps : ss'.length = ss.length ∧ ∀ (k : Nat) s s', ss[k]? = some s → ss'[k]? = some s' → s'.flags = s.flags ∧ s'.sh_type = s.sh_type ∧ s.size.val ≤ s'.size.val)
    (still : ∀ (i : Nat) (s s' : Step.Section), ss[i]? = some s → ss'[i]? = some s' → (T s).relro = true → s'.size = s.size)
    (fits : ∀ (i : Nat) id (s : Step.Section), order.val[i]? = some id → ss[i]? = some s → loaded s → LoadPlace.overlay s = false →
      Fits uses rules T (LoadBody.number id) s) (before : List Out.Section) :
    Covered uses before a.outputs (range r) := by
  -- The section in the order behind an output section with memory.
  have find {k : Nat} {o : Out.Section} (f : a.outputs[k]? = some o) (takes : Takes o) : ∃ (i : Nat) (s s' : Step.Section), ss[i]? = some s ∧ ss'[i]? = some s' ∧ loaded s' ∧
      Fits uses rules T k s ∧ LoadPlace.overlay s = false ∧ o.addr = s'.addr ∧ o.size = s'.size := by
    obtain ⟨i,id,s',h,rfl,g,l,e⟩ := C.at_ k o f takes.1
    obtain ⟨s,g'⟩ : ∃ s, ss[i]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [← keeps.1]; exact (List.getElem?_eq_some_iff.mp g).1)⟩
    obtain ⟨fl,ty,-⟩ := keeps.2 i s s' g' g
    have l₀ : loaded s := by rw [allocated_bit,← fl,← allocated_bit]; exact l
    suffices own : LoadPlace.overlay s = false by
      exact ⟨i,s,s',g',g,l,fits i id s h g' l₀ own,own,by rw [e]; rfl,by rw [e]; rfl⟩
    rw [overlay_bits]
    rintro ⟨x,y⟩
    refine takes.2 ⟨by rw [show o.flags = s'.flags by rw [e]; rfl,fl]; exact x,by rw [show o.sh_type = s'.sh_type by rw [e]; rfl,ty]; exact y⟩
  have shields {k : Nat} {o : Out.Section} (f : a.outputs[k]? = some o) (takes : Takes o) (some_ : 0 < o.size.val) (c : (uses k).change = .early) :
      r.address.val ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ r.address.val + r.size.val := by
    obtain ⟨i,s,s',g,g',l,fit,v,e,z⟩ := find f takes
    have t := fit.1 c
    have w := still i s s' g g' t
    have := S.covers i s s' g g' l ⟨v,by rw [← w,← z]; exact some_,by rw [on,t]; rfl⟩
    rw [e,z]; exact this
  unfold range
  split
  · rename_i none_
    intro k o f takes some_ c
    have := shields f takes some_ c
    omega
  · rename_i some_
    refine ⟨?_,fun k _ o _ f takes full c => shields f takes full c,fun k _ o _ f takes full c => ?_⟩
    · exact Nat.mod_eq_zero_of_dvd (own.trans (Nat.dvd_of_mod_eq_zero (S.page some_)))
    · obtain ⟨i,s,s',g,g',l,fit,v,e,z⟩ := find f takes
      obtain ⟨out,lazy_⟩ := fit.2 c
      by_cases le : r.address.val ≤ o.addr.val
      · obtain ⟨n,-,which,past⟩ := S.leaves i s s' g g' l ⟨v,by rw [out,Bool.and_false]⟩ (by rw [← z]; exact full) some_ (by rw [← e]; exact le)
        rw [← e] at past
        refine .inr (.inr ?_)
        rcases which with n0 | ⟨x,n0⟩
        · omega
        · have := lazy_ x; omega
      · have := (fence some_).1 o (List.mem_of_getElem? f) ⟨takes.1,takes.2,full⟩ (by omega)
        refine .inr (.inl (Nat.le_trans this ?_))
        obtain ⟨m,h⟩ := page
        have low := Nat.div_mul_le_self r.address.val a.page
        have same : r.address.val / a.page * a.page = r.address.val / a.page * m * 4096 := by rw [h]; ring
        rw [same] at low ⊢
        exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by decide)).mpr low)

#print axioms covered
end LayoutRelro
