import MachoAutolink
import MachoLinkOptions
import RustText
import LoopRounds
import ParseRun

/-! Bald reads the words of an LC_LINKER_OPTION as the Lean linker does. -/
open Aeneas Aeneas.Std Result
namespace bald_macho_autolink
open RustText
set_option linter.unusedSimpArgs false

/-- A request of Bald stands for one of the Lean linker. -/
def Means : Asked → MachoLink.Request → Prop
  | .Library a, r => ∃ w, Text a w ∧ r = .named w false .regular
  | .Framework a, r => ∃ w, Text a w ∧ r = .framework w .regular

theorem given {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp
  · simp at h

theorem map_ok {α β : Type} {m : CoreLink.Result α} {f : α → β} {y : β} (h : m.map f = .ok y) : ∃ x, m = .ok x ∧ f x = y := by
  cases m with
  | error => cases h
  | ok x => cases h; exact ⟨x,rfl,rfl⟩

/-- A word of a command as a text of Rust. -/
theorem owned (w : String) {a : Str} (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref w = ok a) : Text a w :=
  text_iff.mpr (alloc.string.String.bytes_of_borrow h).symm

/-- One word further, with and without overflow checks. -/
theorem next_ok {α : Type} (words : Slice α) (k : Std.Usize) (h : k.val < words.val.length) :
    ∃ m : Std.Usize, k + 1#usize = ok m ∧ Std.Usize.wrapping_add k 1#usize = m ∧ m.val = k.val+1 := by
  have := words.property
  exact adds k 1#usize (by scalar_tac)

theorem word_at {α : Type} (words : Slice α) (k : Std.Usize) {w : α} {ws : List α} (h : words.val.drop k.val = w::ws) :
    k.val < words.val.length ∧ Slice.index_usize words k = ok w ∧ words.val.drop (k.val+1) = ws := by
  have inside : k.val < words.val.length := by
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at h
  exact ⟨inside,by simp [Slice.index_usize,inside,h.1],h.2⟩

theorem after_some {p s x : String} (h : MachoLink.Options.after p s = some x) : s = p ++ x := by
  unfold MachoLink.Options.after at h
  split at h
  · rename_i e
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp e
    cases h
    apply String.toList_inj.mp
    rw [String.toList_append,String.toList_ofList,← e,List.drop_left]
  · cases h

theorem compared {w x : String} (h) : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq w (toStr x h) = ok (decide (w = x)) := by
  simp only [alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq,ok.injEq,decide_eq_decide]
  rw [toStr_bytes]
  exact ⟨fun e => bytes_inj e,fun e => by rw [e]; rfl⟩

theorem loop_ok (words : Slice String) : ∀ (n : Nat) (ws : List String) (at_ : Std.Usize) (found : alloc.vec.Vec Asked) {v b} {rs : List MachoLink.Request}, ws.length ≤ n → words.val.drop at_.val = ws →
    MachoLink.Options.requests_ ws = .ok rs → requests_loop words found at_ (toStr "-framework") = ok (v,b) →
    b = false ∧ ∃ more, v.val = found.val ++ more ∧ List.Forall₂ Means more rs := by
  have done_ {at_ : Std.Usize} {found : alloc.vec.Vec Asked} {v b} (h : words.val.drop at_.val = []) (run : requests_loop words found at_ (toStr "-framework") = ok (v,b)) : v = found ∧ b = false := by
    have past : ¬ at_ < Slice.len words := by
      have := List.drop_eq_nil_iff.mp h
      simp [Slice.len]; omega
    unfold requests_loop at run
    rw [LoopRounds.last (y := (found,false)) (by simp only [requests_loop.body,past,↓reduceIte])] at run
    cases given run; exact ⟨rfl,rfl⟩
  intro n
  induction n with
  | zero =>
    intro ws at_ found v b rs few h acc run
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp few)
    cases acc
    obtain ⟨rfl,rfl⟩ := done_ h run
    exact ⟨rfl,[],by simp,.nil⟩
  | succ n step =>
    intro ws at_ found v b rs few h acc run
    cases ws with
    | nil =>
      cases acc
      obtain ⟨rfl,rfl⟩ := done_ h run
      exact ⟨rfl,[],by simp,.nil⟩
    | cons w ws =>
      obtain ⟨i1,i2,i3⟩ := word_at words at_ h
      obtain ⟨m,m1,m2,m3⟩ := next_ok words at_ i1
      have inside : at_ < Slice.len words := by simp [Slice.len]; omega
      unfold requests_loop at run
      rw [loop.eq_1] at run
      peel run with r re
      simp only [requests_loop.body,inside,↓reduceIte,i2,compared,m1,m2,lift,bind_ok,bind_tc_ok] at re
      by_cases f : w = "-framework"
      · subst f
        cases ws with
        | nil => simp [MachoLink.Options.requests_,MachoLink.Options.after] at acc
        | cons x ws =>
          simp only [MachoLink.Options.requests_] at acc
          obtain ⟨rs',acc',rfl⟩ := map_ok acc
          rw [← m3] at i3
          obtain ⟨j1,j2,j3⟩ := word_at words m i3
          obtain ⟨k,k1,k2,k3⟩ := next_ok words m j1
          have go : ¬ m = Slice.len words := by
            intro e; rw [e] at j1; simp [Slice.len] at j1
          simp only [decide_true,↓reduceIte,go,j2,k1,k2,lift,bind_ok,bind_tc_ok] at re
          peel re with t te
          peel re with g ge
          rw [← given re] at run
          simp only at run
          obtain ⟨e,more,e1,e2⟩ := step ws k g (by simp at few; omega) (by rw [k3]; exact j3) acc' run
          exact ⟨e,_::more,by rw [e1,pushed ge,List.append_assoc]; rfl,.cons (show Means (.Framework t) _ from ⟨x,owned x te,rfl⟩) e2⟩
      · have acc : ∃ x rs', w = "-l" ++ x ∧ MachoLink.Options.requests_ ws = .ok rs' ∧ rs = .named x false .regular :: rs' := by
          unfold MachoLink.Options.requests_ at acc
          split at acc
          · rename_i e; cases e
          · rename_i e; cases e; exact absurd rfl f
          · rename_i e
            cases e
            split at acc
            · rename_i x found
              obtain ⟨rs',acc',rfl⟩ := map_ok acc
              exact ⟨x,rs',after_some found,acc',rfl⟩
            · cases acc
        obtain ⟨x,rs',rfl,acc',rfl⟩ := acc
        simp only [f,decide_false,Bool.false_eq_true,↓reduceIte] at re
        peel re with t te
        obtain ⟨z,z1,z2⟩ := cut (p := "-l") (h := RustText.small (by decide +kernel)) (owned _ te) rfl
        simp only [z1,bind_ok,bind_tc_ok] at re
        peel re with g ge
        rw [← given re] at run
        simp only at run
        obtain ⟨e,more,e1,e2⟩ := step ws m g (by simp at few; omega) (by rw [m3]; exact i3) acc' run
        exact ⟨e,_::more,by rw [e1,pushed ge,List.append_assoc]; rfl,.cons (show Means (.Library z) _ from ⟨x,z2,rfl⟩) e2⟩

/-- If the Lean linker accepts the words, Bald knows them all and finds the same requests. -/
theorem requests_ok {words : Slice String} {v b} {rs : List MachoLink.Request} (run : requests words = ok (v,b)) (accepted : MachoLink.Options.requests_ words.val = .ok rs) :
    b = false ∧ List.Forall₂ Means v.val rs := by
  obtain ⟨e,more,h,m⟩ := loop_ok words _ _ 0#usize (.new Asked) (Nat.le_refl _) (by simp) accepted run
  exact ⟨e,by rw [h]; simpa using m⟩
#print axioms requests_ok
end bald_macho_autolink
