import PartialLoop
import PlanParts

/-! **The records of relocations that now name another symbol** (`route_checks`). Such a section is not written anew, so the plan writes each changed word of its records
into the cache. -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (got otherwise)
namespace PlanRoutes

/-- A place in the cache and the word for it. -/
abbrev Word := Nat × Std.U32
def seen (checks : List (Std.Usize × Std.U32)) : List Word := checks.map fun c => (c.1.val,c.2)

/-- The words from number `n` on that `mask` names, for a record whose first word is at `at_`. -/
def named (at_ mask : Nat) : Nat → List Std.U32 → List Word
  | _, [] => []
  | n, w :: ws => (if mask.testBit n then [(at_ + 4 * n,w)] else []) ++ named at_ mask (n + 1) ws

private theorem bit (mask : Std.U8) (i : Std.Usize) (low : i.val < 4) {b x : Std.U8} {r : Result Std.U8} (h : r = ok b)
    (shift : r = 1#u8 <<< i ∨ r = lift (Std.U8.wrapping_shl 1#u8 (UScalar.cast .U32 i))) (masked : lift (mask &&& b) = ok x) : (x != 0#u8) = mask.val.testBit i.val := by
  obtain rfl := ok_injective masked
  -- One of the four constants.
  have one (n : Std.Usize) (c : Std.U8) (m : Nat) (e : n.val = m) (all : ∀ v : BitVec 8, (v &&& c.bv != 0#8) = v.toNat.testBit m) (is : b = c) (here : i = n) :
      ((mask &&& b) != 0#u8) = mask.val.testBit i.val := by
    subst is; subst here
    rw [e,show mask.val.testBit m = (mask.bv &&& b.bv != 0#8) from (all mask.bv).symm,Bool.eq_iff_iff]
    simp only [bne_iff_ne,ne_eq]
    exact not_congr ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  have small (n : Std.Usize) (v : Std.U32) (e : v.val = n.val) : (UScalar.cast .U32 n : Std.U32) = v :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,e]; exact Nat.mod_eq_of_lt (by have := v.hBounds; rw [← e]; exact this))
  subst h
  have cases_ : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize := by
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases this with h | h | h | h
    · exact .inl (UScalar.eq_of_val_eq h)
    · exact .inr (.inl (UScalar.eq_of_val_eq h))
    · exact .inr (.inr (.inl (UScalar.eq_of_val_eq h)))
    · exact .inr (.inr (.inr (UScalar.eq_of_val_eq h)))
  rcases cases_ with rfl | rfl | rfl | rfl
  · refine one 0#usize 1#u8 0 rfl (by decide) ?_ rfl
    rcases shift with h | h
    · exact ok_injective (h.trans rfl)
    · rw [small 0#usize 0#u32 rfl] at h; exact (ok_injective h).trans (by decide)
  · refine one 1#usize 2#u8 1 rfl (by decide) ?_ rfl
    rcases shift with h | h
    · exact ok_injective (h.trans rfl)
    · rw [small 1#usize 1#u32 rfl] at h; exact (ok_injective h).trans (by decide)
  · refine one 2#usize 4#u8 2 rfl (by decide) ?_ rfl
    rcases shift with h | h
    · exact ok_injective (h.trans rfl)
    · rw [small 2#usize 2#u32 rfl] at h; exact (ok_injective h).trans (by decide)
  · refine one 3#usize 8#u8 3 rfl (by decide) ?_ rfl
    rcases shift with h | h
    · exact ok_injective (h.trans rfl)
    · rw [small 3#usize 3#u32 rfl] at h; exact (ok_injective h).trans (by decide)

/-- Go on behind a `?` on an option in the body of a loop: without a value, the loop ends without an answer. -/
local macro "checked" er:ident "then" run:ident "as" x:ident e:ident : tactic => `(tactic| (
  step_ $er as o $e
  rcases o with _ | $x <;> (step_ $er as c ec; have ec := ok_injective ec; subst ec; dsimp only at $er:ident)
  on_goal 1 => (
    step_ $er as o ec
    have ec := ok_injective ec
    subst ec
    cases ok_injective $er
    simp at $run:ident)))

private theorem added {x y z : Std.Usize} (h : lift (Usize.checked_add x y) = ok (some z)) : z.val = x.val + y.val := by
  have s := Usize.checked_add_bv_spec x y
  rw [ok_injective h] at s; exact s.2.1
private theorem multiplied {x y z : Std.Usize} (h : lift (Usize.checked_mul x y) = ok (some z)) : z.val = x.val * y.val := by
  have s := Usize.checked_mul_bv_spec x y
  rw [ok_injective h] at s; exact s.2.1

private theorem four (i : Std.Usize) (low : i.val < 4) {x : Std.Usize} {r : Result Std.Usize} (h : r = ok x) (times : r = i * 4#usize ∨ r = lift (Std.Usize.wrapping_mul i 4#usize)) :
    x.val = 4 * i.val := by
  obtain ⟨z,a,b,v⟩ := Straight.timesSize i 4#usize (by change _ * 4 ≤ _; scalar_tac)
  have : x = z := by
    subst h
    rcases times with h | h
    · exact ok_injective (h.trans a)
    · exact ok_injective (h.trans (congrArg ok b))
  rw [this,v]; exact Nat.mul_comm _ _

private theorem words_loop (at_ : Std.Usize) (mask : Std.U8) : ∀ (ws : List Std.U32) (n : Std.Usize) (checks all : alloc.vec.Vec (Std.Usize × Std.U32)), n.val + ws.length = 4 →
    word_checks_loop ⟨⟨ws⟩,n⟩ at_ mask checks = ok (some (),all) → seen all.val = seen checks.val ++ named at_.val mask.val n.val ws := by
  intro ws
  induction ws with
  | nil =>
    intro n checks all _ run
    unfold word_checks_loop at run
    rw [loop.eq_1] at run
    dsimp only at run
    unfold word_checks_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next at run
    simp [core.array.iter.IntoIter.next] at run
    subst run; simp [named]
  | cons w ws ih =>
    intro n checks all len run
    rw [List.length_cons] at len
    unfold word_checks_loop at run
    rw [loop.eq_1] at run
    dsimp only at run
    step_ run as r er
    unfold word_checks_loop.body at er
    step_ er as ⟨o,it⟩ en
    unfold core.iter.adapters.enumerate.IteratorEnumerate.next at en
    step_ en as ⟨o',it'⟩ en'
    cases (show (some w,(⟨ws⟩ : core.array.iter.IntoIter Std.U32 4#usize)) = (o',it') from ok_injective en')
    dsimp only at en
    step_ en as m em
    cases ok_injective en
    have mv : m.val = n.val + 1 := by
      obtain ⟨z,a,_,v⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; scalar_tac)
      rw [ok_injective (em.symm.trans a)]; exact v
    step_ er as b eb
    step_ er as x ex
    have test := bit mask n (by omega) eb (by simp) ex
    by_cases yes : mask.val.testBit n.val = true
    · rw [ite_eq_left (by rw [test]; exact yes)] at er
      step_ er as four_ ef
      have fv := four n (by omega) ef (by simp)
      checked er then run as place es
      have pv : place.val = at_.val + 4 * n.val := by rw [added es,fv]
      step_ er as more ep
      obtain rfl := ok_injective er
      have rest := ih m more all (by omega) run
      rw [rest,PartialLoop.pushed _ ep,named,ite_eq_left yes,mv]
      simp [seen,pv]
    · rw [ite_eq_right (by rw [test]; exact yes)] at er
      obtain rfl := ok_injective er
      have rest := ih m checks all (by omega) run
      rw [rest,named,ite_eq_right yes,mv]; simp

theorem word_checks_sound {at_ : Std.Usize} {words : Std.Array Std.U32 4#usize} {mask : Std.U8} {checks all : alloc.vec.Vec (Std.Usize × Std.U32)}
    (run : word_checks at_ words mask checks = ok (some (),all)) : seen all.val = seen checks.val ++ named at_.val mask.val 0 words.val := by
  unfold word_checks at run
  step_ run as ii ei
  step_ run as it et
  have : it = ⟨⟨words.val⟩,0#usize⟩ := by
    have a := ok_injective ei
    have b := ok_injective et
    subst a; exact b.symm
  subst this
  exact words_loop at_ mask words.val 0#usize checks all (by simp) run

/-- The words that the changes name, in a table of records at `table`. The first eight bytes of a record, its offset, stay. -/
def renamed (table : Nat) (changes : List bald_elf_incr_route.ScalarChange) : List Word :=
  changes.flatMap fun c => named (table + 24 * c.ordinal.val + 8) c.mask.val 0 c.words.val

private theorem routes_loop (blob snapshot : Std.Usize) (section_ : Std.U32) {i : alloc.vec.into_iter.IntoIter bald_elf_incr_route.ScalarChange} {cs}
    (it : (core.iter.traits.iterator.IteratorVecIntoIter bald_elf_incr_route.ScalarChange).Yields i cs) :
    ∀ checks routes all more, route_checks_loop i blob section_ snapshot checks routes = ok (some (),all,more) →
      seen all.val = seen checks.val ++ renamed (blob.val + snapshot.val) cs := by
  induction it with
  | nil stop =>
    intro checks routes all more run
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold route_checks_loop at run
    rw [loop.eq_1] at run
    unfold route_checks_loop.body at run
    simp only [stop,bind_ok,uncurry] at run
    cases ok_injective run
    simp [renamed]
  | @cons a b c cs next _ ih =>
    intro checks routes all more run
    have next : alloc.vec.into_iter.IteratorIntoIter.next a = ok (some c,b) := next
    unfold route_checks_loop at run
    rw [loop.eq_1] at run
    dsimp only at run
    step_ run as r er
    unfold route_checks_loop.body at er
    step_ er as ⟨o,it'⟩ en
    cases ok_injective (en.symm.trans next)
    checked er then run as v1 e1
    step_ er as wide ew
    obtain rfl := ok_injective ew
    checked er then run as v2 e2
    checked er then run as v3 e3
    checked er then run as v4 e4
    step_ er as ⟨o,checks'⟩ e5
    cases o with
    | none =>
      step_ er as x ex
      obtain rfl := ok_injective ex
      dsimp only at er
      step_ er as x ex
      obtain rfl := ok_injective ex
      cases ok_injective er
      simp at run
    | some u =>
      step_ er as x ex
      obtain rfl := ok_injective ex
      dsimp only at er
      step_ er as routes' ex
      cases ok_injective er
      have place : v4.val = blob.val + snapshot.val + 24 * c.ordinal.val + 8 := by
        rw [added e4,added e3,added e1,multiplied e2,Std.U32.cast_Usize_val_eq]
        change blob.val + snapshot.val + c.ordinal.val * 24 + 8 = _; omega
      rw [ih checks' routes' all more run,word_checks_sound e5,place]
      simp [renamed]

/-- **Each word that a change names is written**, and `route_checks` writes nothing else. -/
theorem route_checks_sound {changes} {blob snapshot : Std.Usize} {section_ : Std.U32} {checks routes all more} (run : route_checks changes blob section_ snapshot (checks,routes) = ok (some (),all,more)) :
    seen all.val = seen checks.val ++ renamed (blob.val + snapshot.val) changes.val := by
  unfold route_checks at run
  step_ run as it ei
  obtain rfl := ok_injective ei
  exact routes_loop blob snapshot section_ (core.iter.traits.iterator.Iterator.Yields.ofVec changes) checks routes all more run

#print axioms route_checks_sound

end PlanRoutes
