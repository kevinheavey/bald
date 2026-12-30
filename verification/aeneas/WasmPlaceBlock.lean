import WasmPlaceAll
import WasmLinkMeaning

/-! The block of thread-locals, `Begins.block` of the claim. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image)
namespace WasmPlace

/-- Without thread-locals from here on, the place stays as it is. -/
theorem Threads.keeps {r : Rules Key} {threaded : Key → Bool} {data : List Key} : ∀ {starts : List Nat} {xs : List Nat} {before tls},
    Threads r threaded data starts xs before tls →
    (∀ (k a b : Nat), starts[k]? = some a → starts[k+1]? = some b → ((data.drop a).take (b-a)).head?.any threaded = false) → tls = before := by
  intro starts
  induction starts with
  | nil => exact fun h _ => h
  | cons c rest ih =>
    intro xs before tls h none_
    cases rest with
    | nil => exact h
    | cons d rest =>
      obtain ⟨s, e, al, _, h⟩ := h
      rw [none_ 0 c d rfl rfl] at h
      exact ih h fun k a b ha hb => none_ (k+1) a b (by simpa using ha) (by simpa using hb)

/-- **The one output segment of thread-locals** is where `tls` says. `grouped` in [WasmDataGroups](WasmDataGroups.lean) says that there is only one. -/
theorem Threads.spot {r : Rules Key} {threaded : Key → Bool} {data : List Key} : ∀ {starts : List Nat} {xs : List Nat} {c : Nat} {before tls},
    Threads r threaded data starts xs before tls → starts.head? = some c → starts.Pairwise (· ≤ ·) → ∀ {k a b : Nat}, starts[k]? = some a → starts[k+1]? = some b →
    ((data.drop a).take (b-a)).head?.any threaded = true →
    (∀ (j a b : Nat), starts[j]? = some a → starts[j+1]? = some b → ((data.drop a).take (b-a)).head?.any threaded = true → j = k) →
    ∃ s e al, tls = some (s, e, al) ∧ Spot r ((data.drop a).take (b-a)) ((xs.drop (a-c)).take (b-a)) s e al := by
  intro starts
  induction starts with
  | nil => intro _ _ _ _ _ h; cases h
  | cons c0 rest ih =>
    intro xs c before tls h head sorted k a b ha hb own single
    have : c0 = c := by simpa using head
    subst this
    cases rest with
    | nil => simp at hb
    | cons d rest =>
      have order := List.pairwise_cons.mp sorted
      obtain ⟨s, e, al, spot, h⟩ := h
      cases k with
      | zero =>
        have : c0 = a := by simpa using ha
        subst this
        have : d = b := by simpa using hb
        subst this
        rw [own] at h
        refine ⟨s, e, al, h.keeps fun j a b ha hb => ?_, by simpa using spot⟩
        rw [Bool.eq_false_iff]
        intro more
        have := single (j+1) a b (by simpa using ha) (by simpa using hb) more
        omega
      | succ k =>
        have ha : (d :: rest)[k]? = some a := by simpa using ha
        have hb : (d :: rest)[k+1]? = some b := by simpa using hb
        obtain ⟨s, e, al, is, spot⟩ := ih h rfl order.2 ha hb own fun j a b ha hb more => by
          have := single (j+1) a b (by simpa using ha) (by simpa using hb) more
          omega
        have le : d ≤ a := by
          rcases List.mem_cons.mp (List.mem_of_getElem? ha) with rfl | mem
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp order.2).1 a mem
        have := order.1 d List.mem_cons_self
        rw [List.drop_drop, show d-c0+(a-d) = a-c0 by omega] at spot
        exact ⟨s, e, al, is, spot⟩

/-- **`Begins.block`:** thread-locals are in the block, and stay aligned in the copies of other threads. Bald's strings of threads are never merged. -/
theorem block_ok {l : Link} {im : Image} {r : Rules Key} {segment : List Key} {xs : List Nat} {al : Nat}
    (spot : Spot r segment xs im.threadBase (im.threadBase+im.threadSize) al) (power : im.threadAlign = 2^al)
    (there : ∀ f s p n x, im.at (.data f s p) = some n → l.threadLocal (.data f s p) = true → l.span? (.data f s p) n = some x →
      ∃ (i : Nat) (k : Key) (a : Nat), segment[i]? = some k ∧ xs[i]? = some a ∧ r.pool? k = none ∧ a ≤ x.start ∧ x.start+x.size ≤ a+r.size k ∧
        l.alignment? (.data f s p) = some (2^r.align k)) :
    ∀ t n x, im.at t = some n → l.threadLocal t = true → l.span? t n = some x →
      im.threadBase ≤ x.start ∧ x.start+x.size ≤ im.threadBase+im.threadSize ∧ (l.options.shared = true →
        im.threadAlign = 2^im.threadAlign.log2 ∧ ∀ a, l.alignment? t = some a → im.threadBase % a = 0 ∧ im.threadAlign % a = 0) := by
  intro t n x at_ own span
  cases t with
  | data f s p =>
    obtain ⟨i, k, a, hk, ha, free, lo, hi, aligned⟩ := there f s p n x at_ own span
    obtain ⟨low, high⟩ := spot.inside i k a hk ha free
    have divides : 2^r.align k ∣ 2^al := Nat.pow_dvd_pow 2 (spot.most k (List.mem_of_getElem? hk))
    refine ⟨by omega, by omega, fun _ => ⟨by rw [power, Nat.log2_two_pow], fun b is => ?_⟩⟩
    cases aligned.symm.trans is
    exact ⟨Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_of_mod_eq_zero spot.aligned)), Nat.mod_eq_zero_of_dvd (power ▸ divides)⟩
  | _ => cases own

#print axioms Threads.spot
#print axioms block_ok
end WasmPlace
