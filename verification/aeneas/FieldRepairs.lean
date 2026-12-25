import CacheBytes

/-! **A table of fixed-size values after some of them were written anew.** The writes come in a row, and any two of them are the same or do not meet. -/
open Aeneas Aeneas.Std Result
namespace FieldRepairs
open CacheImage CacheFields CacheWrites CacheBytes

/-- A place and the bytes for it. -/
abbrev Write := Nat × Bytes

def Apart (a b : Write) : Prop := a.1 + a.2.length ≤ b.1 ∨ b.1 + b.2.length ≤ a.1

/-- `d` after the writes. -/
def written (d : Bytes) (ws : List Write) : Bytes := ws.foldl (fun d w => put d w.1 w.2) d

/-- The bytes that the writes touch. -/
def Touched (ws : List Write) (i : Nat) : Prop := ∃ w ∈ ws, w.1 ≤ i ∧ i < w.1 + w.2.length

/-- Writes that are inside of a file with `n` bytes, and of which no two disagree. -/
structure Sound (ws : List Write) (n : Nat) : Prop where
  room : ∀ w ∈ ws, w.1 + w.2.length ≤ n
  agree : ∀ a ∈ ws, ∀ b ∈ ws, a = b ∨ Apart a b

/-- **Each write leaves its bytes, and the rest is as before.** -/
theorem written_sound {ws : List Write} : ∀ {d : Bytes}, Sound ws d.length → (∀ w ∈ ws, At (written d ws) w.1 w.2) ∧ Only (Touched ws) d (written d ws) := by
  induction ws with
  | nil => exact fun _ => ⟨by simp,Only.refl _ _⟩
  | cons w ws ih =>
    intro d sound
    have room := sound.room w List.mem_cons_self
    have len : (put d w.1 w.2).length = d.length := put_length _ _ _
    obtain ⟨all,rest⟩ := ih (d := put d w.1 w.2) ⟨fun a m => by rw [len]; exact sound.room a (List.mem_cons_of_mem _ m),
      fun a m b n => sound.agree a (List.mem_cons_of_mem _ m) b (List.mem_cons_of_mem _ n)⟩
    change (∀ v ∈ w :: ws, At (written (put d w.1 w.2) ws) v.1 v.2) ∧ Only (Touched (w :: ws)) d (written (put d w.1 w.2) ws)
    constructor
    · intro v m
      by_cases again : v ∈ ws
      · exact all v again
      · obtain rfl : v = w := (List.mem_cons.mp m).resolve_right again
        refine rest.at (put_at d v.1 v.2 room) fun i lo hi ⟨u,mu,a,b⟩ => ?_
        rcases sound.agree v List.mem_cons_self u (List.mem_cons_of_mem _ mu) with e | e
        · exact again (e ▸ mu)
        · unfold Apart at e; omega
    · exact ((put_only d w.1 w.2 room).more fun i h => ⟨w,List.mem_cons_self,h⟩).trans (rest.more fun i ⟨u,m,h⟩ => ⟨u,List.mem_cons_of_mem _ m,h⟩)

/-- What no write touches stays. -/
theorem kept {ws : List Write} {d x : Bytes} {p : Nat} (sound : Sound ws d.length) (was : At d p x) (apart : ∀ w ∈ ws, Apart w (p,x)) : At (written d ws) p x :=
  (written_sound sound).2.at was fun i lo hi ⟨w,m,a,b⟩ => by have := apart w m; unfold Apart at this; dsimp only at this; omega

variable {A : Type} {enc : A → Bytes} {n : Nat}

theorem values_length (wide : ∀ a, (enc a).length = n) (l : List A) : (l.flatMap enc).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,wide,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- A table is there if each value is. -/
theorem table_at (wide : ∀ a, (enc a).length = n) {d : Bytes} : ∀ {l : List A} {p : Nat},
    At d p (l.flatMap enc) ↔ (∀ (k : Nat) a, l[k]? = some a → At d (p + n * k) (enc a)) ∧ p + n * l.length ≤ d.length
  | [], p => by simp [At,part,Stub.field]
  | a :: l, p => by
    rw [List.flatMap_cons,at_append,wide,table_at wide (l := l) (p := p + n)]
    constructor
    · rintro ⟨first,rest,room⟩
      refine ⟨fun k b h => ?_,by rw [List.length_cons,Nat.mul_succ]; omega⟩
      cases k with
      | zero => cases h; exact first
      | succ k => have := rest k b h; rwa [Nat.mul_succ,Nat.add_comm (n * k),← Nat.add_assoc]
    · rintro ⟨all,room⟩
      rw [List.length_cons,Nat.mul_succ] at room
      exact ⟨all 0 a rfl,fun k b h => by have := all (k+1) b h; rwa [Nat.mul_succ,Nat.add_comm (n * k),← Nat.add_assoc] at this,by omega⟩

/-- **Each value that changed was written to its place, and no write into the table is another one. So the table has the new values.** -/
theorem table_renewed (wide : ∀ a, (enc a).length = n) {ws : List Write} {d : Bytes} {p : Nat} {old new : List A} (sound : Sound ws d.length)
    (was : At d p (old.flatMap enc)) (len : old.length = new.length) (each : ∀ (k : Nat) a b, old[k]? = some a → new[k]? = some b → a = b ∨ (p + n * k,enc b) ∈ ws)
    (others : ∀ w ∈ ws, Apart w (p,old.flatMap enc) ∨ ∃ (k : Nat) (b : A), new[k]? = some b ∧ w = (p + n * k,enc b)) : At (written d ws) p (new.flatMap enc) := by
  obtain ⟨was,room⟩ := (table_at wide).mp was
  refine (table_at wide).mpr ⟨fun k b h => ?_,by rw [(written_sound sound).2.1,← len]; exact room⟩
  by_cases m : (p + n * k,enc b) ∈ ws
  · exact (written_sound sound).1 _ m
  · have lt := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨a,ha⟩ : ∃ a, old[k]? = some a := ⟨_,List.getElem?_eq_getElem (len ▸ lt)⟩
    obtain rfl := (each k a b ha h).resolve_right m
    refine kept sound (was k a ha) fun w mw => ?_
    have inside : n * k + n ≤ n * old.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n (by omega)
    rcases others w mw with far | ⟨j,c,hc,rfl⟩
    · unfold Apart at far ⊢; dsimp only at far ⊢
      rw [values_length wide] at far; rw [wide]; omega
    · unfold Apart; dsimp only; rw [wide,wide]
      rcases Nat.lt_trichotomy j k with lt | rfl | lt
      · have := Nat.mul_le_mul_left n (show j + 1 ≤ k from lt); rw [Nat.mul_succ] at this; omega
      · obtain rfl := Option.some.inj (h.symm.trans hc); exact absurd mw m
      · have := Nat.mul_le_mul_left n (show k + 1 ≤ j from lt); rw [Nat.mul_succ] at this; omega

#print axioms written_sound
#print axioms table_renewed
end FieldRepairs
