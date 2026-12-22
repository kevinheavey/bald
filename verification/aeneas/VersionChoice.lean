import Straight
import ValidateProvider

/-! An unversioned lookup takes the entry with version index 0 to 2, even
if hidden, and otherwise the only default version. The order of the
candidates does not matter. -/
open Aeneas Aeneas.Std Result bald_validate_provider
namespace VersionChoice

set_option linter.unusedSimpArgs false

/-- Read the candidates from a list. -/
def items (α : Type) : core.iter.traits.iterator.Iterator (List α) α where
  next
    | [] => ok (none,[])
    | x :: rest => ok (some x,rest)

/-- The low 15 bits name version 0, 1 or 2. -/
def early {T} (c : T × Option Std.U16) : Bool := c.2.any fun v => v.val % 32768 ≤ 2

/-- A later version without the hidden bit. -/
def visible {T} (c : T × Option Std.U16) : Bool := c.2.any fun v => 2 < v.val ∧ v.val < 32768

theorem low (v : Std.U16) : (v &&& object_1.elf.VERSYM_VERSION).val = v.val % 32768 := by
  simp only [global_simps,UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.val 15

theorem high (v : Std.U16) : (v &&& object_1.elf.VERSYM_HIDDEN).val = 0 ↔ v.val < 32768 := by
  have small : v.val < 65536 := by scalar_tac
  have h := Nat.and_two_pow v.val 15
  simp only [global_simps,UScalar.val_and]
  change v.val &&& 2 ^ 15 = 0 ↔ _
  rw [h,Nat.testBit_eq_decide_div_mod_eq]
  by_cases big : v.val < 32768
  · simp [big,Nat.div_eq_of_lt big]
  · have one : v.val / 2 ^ 15 = 1 := by omega
    rw [one]
    simp [big]

variable {T : Type}

/-- Evidence is missing, or two candidates of one kind compete. -/
def Unclear (l : List (T × Option Std.U16)) (immediate fallback : Option T) : Prop :=
  (∃ c ∈ l, c.2 = none) ∨ 2 ≤ immediate.toList.length + (l.filter early).length ∨
    2 ≤ fallback.toList.length + (l.filter visible).length

private abbrev step (l : List (T × Option Std.U16)) := lookup.select_loop.body (items _) l

section
variable (entry : T) (v : Std.U16) (rest : List (T × Option Std.U16)) (immediate fallback : Option T)

theorem soonest (h : v.val % 32768 ≤ 2) :
    (immediate.isSome → ∃ why, step ((entry,some v) :: rest) immediate fallback = ok (.done (.Err why))) ∧
    (immediate = none → step ((entry,some v) :: rest) immediate fallback =
      ok (.cont (rest,some entry,fallback))) := by
  have first : v.val &&& object_1.elf.VERSYM_VERSION.val ≤ 2 := by rw [← UScalar.val_and,low]; exact h
  constructor
  · intro taken
    refine ⟨toStr "order-dependent unversioned lookup",?_⟩
    simp [step,lookup.select_loop.body,items,core.option.Option.ok_or,lift,first,
      core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.replace,
      core.option.Option.is_some,taken]
  · rintro rfl
    simp [step,lookup.select_loop.body,items,core.option.Option.ok_or,lift,first,
      core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.replace,
      core.option.Option.is_some]

theorem later (h : ¬ v.val % 32768 ≤ 2) :
    (v.val < 32768 → fallback.isSome →
      ∃ why, step ((entry,some v) :: rest) immediate fallback = ok (.done (.Err why))) ∧
    (v.val < 32768 → fallback = none → step ((entry,some v) :: rest) immediate fallback =
      ok (.cont (rest,immediate,some entry))) ∧
    (¬ v.val < 32768 → step ((entry,some v) :: rest) immediate fallback =
      ok (.cont (rest,immediate,fallback))) := by
  have first : ¬ v.val &&& object_1.elf.VERSYM_VERSION.val ≤ 2 := by rw [← UScalar.val_and,low]; exact h
  have hidden : (v &&& object_1.elf.VERSYM_HIDDEN = 0#u16) ↔ v.val < 32768 := by
    rw [← high]
    exact ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  refine ⟨fun shown taken => ⟨toStr "ambiguous default definition",?_⟩,?_,fun shown => ?_⟩
  · simp [step,lookup.select_loop.body,items,core.option.Option.ok_or,lift,first,hidden,shown,
      core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.replace,
      core.option.Option.is_some,taken]
  · rintro shown rfl
    simp [step,lookup.select_loop.body,items,core.option.Option.ok_or,lift,first,hidden,shown,
      core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.replace,
      core.option.Option.is_some]
  · simp [step,lookup.select_loop.body,items,core.option.Option.ok_or,lift,first,hidden,shown,
      core.result.Result.Insts.CoreOpsTry.branch]
end

theorem looped (l : List (T × Option Std.U16)) (immediate fallback : Option T) :
    lookup.select_loop (items _) l immediate fallback ⦃ result =>
      (Unclear l immediate fallback → ∃ why, result = .Err why) ∧
      (¬ Unclear l immediate fallback → result = .Ok
        ((immediate.or ((l.filter early).head?.map Prod.fst)).or
          (fallback.or ((l.filter visible).head?.map Prod.fst)))) ⦄ := by
  induction l generalizing immediate fallback with
  | nil =>
    rw [lookup.select_loop,loop.eq_def]
    cases immediate <;> cases fallback <;>
      simp [lookup.select_loop.body,items,core.option.Option.or,Unclear]
  | cons c rest ih =>
    obtain ⟨entry,version⟩ := c
    rw [lookup.select_loop,loop.eq_def]
    cases version with
    | none =>
      simp [lookup.select_loop.body,items,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,Unclear,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some v =>
      have small : v.val < 65536 := by scalar_tac
      have isEarly : early (entry,some v) = decide (v.val % 32768 ≤ 2) := rfl
      have isVisible : visible (entry,some v) = decide (2 < v.val ∧ v.val < 32768) := rfl
      by_cases soon : v.val % 32768 ≤ 2
      · have notVisible : ¬ (2 < v.val ∧ v.val < 32768) := by omega
        rw [decide_eq_true soon] at isEarly
        rw [decide_eq_false notVisible] at isVisible
        obtain ⟨twice,once⟩ := soonest entry v rest immediate fallback soon
        cases immediate with
        | some old =>
          obtain ⟨why,run⟩ := twice rfl
          simp only [step] at run
          simp [run,Unclear,isEarly]
        | none =>
          have run := once rfl
          have next := ih (some entry) fallback
          rw [lookup.select_loop] at next
          simp only [step] at run
          simp only [run,bind_ok]
          simpa [Unclear,isEarly,isVisible,Nat.add_comm] using next
      obtain ⟨twice,once,skip⟩ := later entry v rest immediate fallback soon
      by_cases shown : v.val < 32768
      · have isLater : 2 < v.val ∧ v.val < 32768 := by omega
        rw [decide_eq_false soon] at isEarly
        rw [decide_eq_true isLater] at isVisible
        cases fallback with
        | some old =>
          obtain ⟨why,run⟩ := twice shown rfl
          simp only [step] at run
          simp [run,Unclear,isVisible]
        | none =>
          have run := once shown rfl
          have next := ih immediate (some entry)
          rw [lookup.select_loop] at next
          simp only [step] at run
          simp only [run,bind_ok]
          simpa [Unclear,isEarly,isVisible,Nat.add_comm] using next
      · have notVisible : ¬ (2 < v.val ∧ v.val < 32768) := by omega
        rw [decide_eq_false soon] at isEarly
        rw [decide_eq_false notVisible] at isVisible
        have run := skip shown
        have next := ih immediate fallback
        rw [lookup.select_loop] at next
        simp only [step] at run
        simp only [run,bind_ok]
        simpa [Unclear,isEarly,isVisible] using next

theorem selected (l : List (T × Option Std.U16)) :
    lookup.select (items _) l ⦃ result =>
      ((∃ why, result = .Err why) ↔
        (∃ c ∈ l, c.2 = none) ∨ 2 ≤ (l.filter early).length ∨ 2 ≤ (l.filter visible).length) ∧
      ∀ chosen, result = .Ok chosen →
        chosen = ((l.filter early).head?.or (l.filter visible).head?).map Prod.fst ⦄ := by
  unfold lookup.select
  obtain ⟨r,run,bad,good⟩ := Straight.result (looped l none none)
  rw [run,WP.spec_ok]
  have same : Unclear l none none ↔
      (∃ c ∈ l, c.2 = none) ∨ 2 ≤ (l.filter early).length ∨ 2 ≤ (l.filter visible).length := by
    simp [Unclear]
  rw [← same]
  by_cases h : Unclear l none none
  · obtain ⟨why,rfl⟩ := bad h
    exact ⟨⟨fun _ => h,fun _ => ⟨why,rfl⟩⟩,by simp⟩
  · rw [good h]
    refine ⟨by simp [h],?_⟩
    rintro _ ⟨⟩
    cases (l.filter early).head? <;> simp

#print axioms selected
end VersionChoice
