import RelrRustEditMir
import RelrRustEncode
import RelrRustDecode
import RelrEndToEnd

/-!
Combine the compiler-derived decoder, transaction and encoder. Only the
table is decoded. No successful route, retained site, mapping outcome,
encoding or output write is provided by the specification.
-/
namespace Relr.RustEdit
open History Refinement FileHistory Store

theorem eligible (r : Record) : Mir.packable r = packed r := by
  simp [Mir.packable, packed, Nat.and_one_is_mod]
  cases r.relative <;> by_cases h : r.symbol = 0 <;> simp [h]

def locate (d : Layout) (mapped : Nat → Bool) (p : Nat) :=
  if mapped p then some (d.offset p) else none

def residual (rs : List Record) := rs.filter fun r => !packed r

/-- Every partial plan, even the one abandoned at the first bad mapping,
extends the initial byte queue. -/
theorem extends_queue (map : Nat → Option Nat) (rs : List Record) (s : Mir.Stage) :
    ∃ more, (Mir.consume map rs s).2.writes = s.writes ++ more := by
  induction rs generalizing s with
  | nil => exact ⟨[], by simp [Mir.consume]⟩
  | cons r rs ih =>
    simp only [Mir.consume]
    cases h : Mir.route map r with
    | none => exact ⟨[], by simp⟩
    | some action =>
      obtain ⟨more, eq⟩ := ih (Mir.push s r action)
      cases action
      · exact ⟨more, eq⟩
      · simp only [Mir.push] at eq ⊢
        rw [eq, List.append_assoc]
        exact ⟨_, rfl⟩

theorem consume_ok (d : Layout) (mapped : Nat → Bool) (rs : List Record) (s : Mir.Stage) :
    (Mir.consume (locate d mapped) rs s).1 = (targets rs).all mapped := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    cases k : packed r <;> cases h : mapped r.site <;>
      simp [Mir.consume, Mir.route, locate, eligible, k, h, targets, ih]

theorem consume_exact (d : Layout) (mapped : Nat → Bool) (rs : List Record) (s : Mir.Stage)
    (ok : (targets rs).all mapped) :
    Mir.consume (locate d mapped) rs s =
      (true, ⟨s.places ++ targets rs, s.other ++ residual rs, s.writes ++ putAll (addends 8 false d rs)⟩) := by
  induction rs generalizing s with
  | nil => simp [Mir.consume, targets, residual, putAll, addends]
  | cons r rs ih =>
    cases h : packed r
    · have tail : (targets rs).all mapped := by simpa [targets, h] using ok
      simp [Mir.consume, Mir.route, eligible, h, ih _ tail, Mir.push, targets, residual, addends]
    · have both : mapped r.site = true ∧ (targets rs).all mapped := by
        simpa [targets, h] using ok
      simp only [Mir.consume, Mir.route, eligible, h, ite_true, locate, both.1, Option.map_some,
        ih _ both.2]
      simp [Mir.push, targets, residual, addends, put, word, order, h, putAll, modulus, octets]

theorem retained_exact (gone : Nat → Bool) (old : List Nat) :
    old.filterMap (Mir.retained gone) = old.filter (fun p => !gone p) := by
  induction old with
  | nil => rfl
  | cons x xs ih => cases h : gone x <;> simp [Mir.retained, h, ih]

theorem distinct_bound (xs ys : List Nat) (h : xs.Pairwise (· < ·))
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt, pw⟩ := List.pairwise_cons.mp h
    obtain ⟨mem, rest⟩ := List.forall_mem_cons.mp sub
    have le := ih (ys.erase x) pw fun y hy =>
      (List.mem_erase_of_ne (Nat.ne_of_gt (lt y hy))).mpr (rest y hy)
    rw [List.length_erase_of_mem mem] at le
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

def fits (xs : List Nat) := ∀ x ∈ xs, x % 2 = 0 ∧ x < 2^64

def encoder (xs : List Nat) := (RustEncode.Mir.encode sorted 8 xs).2

theorem encode_exact (xs : List Nat) (valid : fits xs) (size : xs.length < 2^61) :
    encoder xs = some (production 8 xs) ∧ (production 8 xs).length * 8 < 2^64 := by
  have len : (sorted xs).length = xs.length := (List.mergeSort_perm _ _).length_eq
  have bounds : ∀ x ∈ sorted xs, x % 2 = 0 := by
    intro x hx
    exact (valid x (by simpa [sorted] using hx)).1
  constructor
  · exact RustEncode.run_exact 8 (.inr rfl) (sorted xs) (by omega) bounds
  · rw [production_eq 8 (.inr rfl) xs (fun x h => (valid x h).2), canonicalEncoder]
    have cap := reservation 8 (.inr rfl) (canonical xs)
      (fun x h => (valid x ((canonical_mem x xs).mp h)).2)
    have := distinct_bound _ xs (canonical_sorted xs) (fun x => (canonical_mem x xs).mp)
    omega

private theorem flatten (ws : List Nat) : ws.flatMap (octets 8) = serialize 8 false ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, serialize, order, Bool.false_eq_true, ite_false, ih]

structure Tags (d : Layout) : Prop where
  addr : 8 ≤ d.addrTag
  size : 8 ≤ d.sizeTag
  limit : d.size < 2^64

def accept (d : Layout) (a : Nat) (prior : List Write) (rs : List Record) (bs : List Nat) : Mir.Result :=
  ⟨.published bs.length, prior ++ putAll (addends 8 false d rs ++ publication 8 false d a bs),
    some (residual rs)⟩

def refuse (prior : List Write) (status : Status) : Mir.Result := ⟨status, prior, none⟩

theorem finish_exact {d : Layout} (safe : Safe 8 d) (tags : Tags d) (a cap : Nat)
    (prior : List Write) (rs : List Record) (xs : List Nat) (valid : fits xs)
    (size : xs.length < 2^61) :
    let stage := Mir.Stage.mk xs (residual rs) (prior ++ putAll (addends 8 false d rs))
    let table := serialize 8 false (production 8 xs)
    Mir.finish encoder (d.addrTag-8) (d.sizeTag-8) a (d.offset a) cap prior.length stage =
      some (if table.length ≤ cap then accept d a prior rs table else refuse prior .tooLarge) := by
  obtain ⟨op, bound⟩ := encode_exact xs valid size
  have addr := Nat.sub_add_cancel tags.addr
  have sz := Nat.sub_add_cancel tags.size
  have hl := tags.limit
  have ha := safe.addrFits
  have hn := safe.sizeFits
  have adds : d.addrTag < 2^64 ∧ d.sizeTag < 2^64 := by omega
  simp only [Mir.finish, op, Option.bind_eq_bind, Option.bind_some, ite_eq_left bound,
    flatten, Mir.publish, addr, sz, ite_eq_left adds, List.take_left]
  split
  · simp only [accept, publication, putAll, List.filter_append, List.append_assoc]
    rfl
  · rfl

def routed (d : Layout) (a cap : Nat) (old : List Nat) (gone : Nat → Bool)
    (rs : List Record) (mapped : Nat → Bool) (prior : List Write) :=
  Mir.rewrite encoder (d.addrTag-8) (d.sizeTag-8) a (d.offset a) cap old gone rs (locate d mapped) prior

theorem rewrite_exact {d : Layout} (safe : Safe 8 d) (tags : Tags d) (a cap : Nat)
    (old : List Nat) (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (prior : List Write)
    (valid : fits old) (new : ∀ p ∈ targets rs, p < 2^64)
    (size : old.length + rs.length < 2^61) :
    let table := serialize 8 false (production 8 (old.filter (fun p => !gone p) ++ targets rs))
    routed d a cap old gone rs mapped prior =
      some (if (targets rs).all mapped then
        if table.length ≤ cap then accept d a prior rs table else refuse prior .tooLarge
      else refuse prior .unmapped) := by
  let kept := old.filter (fun p => !gone p)
  have len : (kept ++ targets rs).length < 2^61 := by
    have first : kept.length ≤ old.length := List.length_filter_le _ _
    have last : (targets rs).length ≤ rs.length := by
      rw [targets, List.length_map]
      exact List.length_filter_le _ _
    rw [List.length_append]
    omega
  have bounds : fits (kept ++ targets rs) := by
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact valid x (List.mem_filter.mp left).1
    · refine ⟨?_, new x right⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp right
      have := (List.mem_filter.mp hr).2
      simp [packed] at this
      exact this.2
  let init := Mir.Stage.mk kept [] prior
  simp only [routed, Mir.rewrite, retained_exact]
  by_cases ok : (targets rs).all mapped
  · simp only [consume_exact d mapped rs _ ok, ite_eq_left ok, ite_true, List.nil_append]
    exact finish_exact safe tags a cap prior rs _ bounds len
  · obtain ⟨suffix, eq⟩ := extends_queue (locate d mapped) rs init
    change (Mir.consume _ _ init).2.writes = prior ++ suffix at eq
    simp only [init, kept] at eq
    simp only [consume_ok, ite_eq_right ok, eq, List.take_left]
    rfl

end Relr.RustEdit
