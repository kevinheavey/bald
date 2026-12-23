import LoaderRepair

/-! What is written can be looked up again, through both writers. -/
open Aeneas Aeneas.Std Result bald_elf_incr_loader
set_option linter.unusedSimpArgs false

namespace Loader

/-- The offset of a row in the output, for the runs `take` gives. -/
def placed (r : capture.RelaRun) (i : Std.Usize) : Option Std.U64 :=
  if h : i.val < r.count.val ∧ r.start.val + 24 * i.val < 2 ^ 64 then some (UScalar.ofNatCore (r.start.val + 24 * i.val) h.2) else none

theorem placed_val {r : capture.RelaRun} {i : Std.Usize} {o : Std.U64} (h : placed r i = some o) :
    i.val < r.count.val ∧ o.val = r.start.val + 24 * i.val := by
  unfold placed at h
  split at h
  · rename_i c; cases h; exact ⟨c.1, by simp⟩
  · cases h

theorem raw_places : Places encode.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64 ()
    (fun o => if o = core.num.U64.MAX then none else some o) := by
  intro o
  by_cases h : o = core.num.U64.MAX
  · constructor
    · simp [encode.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64.call, core.bool.Bool.then_some, h]
    · simp [h]
  · constructor
    · simp [encode.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64.call, core.bool.Bool.then_some, h]
    · simp [h]

theorem run_places (r : capture.RelaRun) (fits : r.start.val + 24 * r.count.val < 2 ^ 64) :
    Places capture.RelaRun.encode.closure.Insts.CoreOpsFunctionFnTupleRelaIndexOptionU64 r (placed r) := by
  intro i
  obtain ⟨o, run, is⟩ := offset_exact r fits i
  have same : o = placed r i := by
    by_cases c : i.val < r.count.val
    · rw [ite_eq_left c] at is
      obtain ⟨k, rfl, isk⟩ := is
      rw [placed, dite_eq_left (show i.val < r.count.val ∧ _ from ⟨c, by omega⟩)]
      exact congrArg some (UScalar.eq_of_val_eq (by rw [isk]; simp))
    · rw [ite_eq_right c] at is
      rw [is, placed, dite_eq_right (fun h => c h.1)]
  refine ⟨same ▸ run, fun h => ?_⟩
  have := placed_val h
  have top : (core.num.U64.MAX : Std.U64).val = 2 ^ 64 - 1 := by decide +kernel
  omega

section
variable {R T : Type} {inst : core.ops.function.Fn T R (Option Std.U64)} {off : T} {place : R → Option Std.U64}

/-- Whatever was written, a lookup of each key gives its site with the placed row, and nothing for other keys. -/
theorem round (ok_ : Places inst off place) (sites : alloc.vec.Vec (LoaderSite R)) (bytes : alloc.vec.Vec Std.U8)
    (h : encode_sites inst sites off = ok (some bytes)) :
    ∃ v, View.parse bytes.deref = ok (some v) ∧ ∀ a b, ∃ o, View.get v a b = ok o ∧
      ∀ t, o = some t ↔ pair t = (a, b) ∧ ∃ s ∈ sites.val, resolve place s = some t := by
  obtain ⟨o, run, -, yes⟩ := written ok_ sites
  have : o = some bytes := by simpa using run.symm.trans h
  obtain ⟨out, good, image, perm⟩ := yes bytes (by simp [this])
  obtain ⟨v, parsed, rows⟩ := parse_image bytes.deref out good (by simpa [alloc.vec.Vec.deref] using image)
  refine ⟨v, parsed, fun a b => ⟨_, get_exact v out good rows a b, fun t => ?_⟩⟩
  have mem : t ∈ out ↔ ∃ s ∈ sites.val, resolve place s = some t := by
    have := perm.mem_iff (a := some t)
    simpa using this
  rw [← mem]
  constructor
  · intro f
    exact ⟨by simpa using List.find?_some f, List.mem_of_find?_eq_some f⟩
  · rintro ⟨key, m⟩
    cases f : out.find? (fun s => decide (pair s = (a, b))) with
    | none => exact absurd key (by simpa using List.find?_eq_none.mp f t m)
    | some u =>
      have ku : pair u = (a, b) := by simpa using List.find?_some f
      have mu := List.mem_of_find?_eq_some f
      obtain ⟨i, x, rfl⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j, y, rfl⟩ := List.mem_iff_getElem.mp mu
      have one := List.pairwise_iff_getElem.mp good.2
      rcases Nat.lt_trichotomy i j with lt | e | gt
      · have := one i j x y lt; rw [key, ku] at this; omega
      · subst e; rfl
      · have := one j i y x gt; rw [key, ku] at this; omega

end

/-- What `encode` takes and what a lookup in it gives. -/
theorem encode_round (sites : alloc.vec.Vec Site) (bytes : alloc.vec.Vec Std.U8) (h : encode sites = ok (some bytes)) :
    ∃ v, View.parse bytes.deref = ok (some v) ∧ ∀ a b, ∃ o, View.get v a b = ok o ∧
      ∀ t, o = some t ↔ pair t = (a, b) ∧ t ∈ sites.val := by
  obtain ⟨v, parsed, is⟩ := round raw_places sites bytes h
  refine ⟨v, parsed, fun a b => ?_⟩
  obtain ⟨o, run, is⟩ := is a b
  refine ⟨o, run, fun t => (is t).trans (and_congr_right fun _ => ?_)⟩
  obtain ⟨r, run', -, yes⟩ := written raw_places sites
  have : r = some bytes := by simpa using run'.symm.trans h
  obtain ⟨out, -, -, perm⟩ := yes bytes (by simp [this])
  have back : ∀ s ∈ sites.val, resolve (fun o => if o = core.num.U64.MAX then none else some o) s = some s := by
    intro s m
    have : resolve (fun o => if o = core.num.U64.MAX then none else some o) s ∈ out.map some :=
      perm.mem_iff.mpr (List.mem_map_of_mem m)
    obtain ⟨u, _, is⟩ := List.mem_map.mp this
    rw [← is]
    obtain ⟨a, b, c, r⟩ := s
    cases r with
    | none => simpa [resolve] using is
    | some r =>
      simp only [resolve] at is
      by_cases e : r = core.num.U64.MAX
      · simp [e] at is
      · simpa [e] using is
  constructor
  · rintro ⟨s, m, e⟩
    rw [back s m] at e; cases e; exact m
  · intro m; exact ⟨t, m, back t m⟩

/-- `RelaRun::encode` refuses exactly the sites which cannot be a directory: a row outside the run, an address
too high, two sites of one key, or too many to address. -/
theorem run_written (r : capture.RelaRun) (fits : r.start.val + 24 * r.count.val < 2 ^ 64)
    (sites : alloc.vec.Vec (LoaderSite capture.RelaIndex)) :
    ∃ o, capture.RelaRun.encode r sites = ok o ∧
      (o = none → ∀ out, Good out → (out.map some).Perm (sites.val.map (resolve (placed r))) →
        Std.Usize.max < 16 + 24 * sites.val.length) ∧
      ∀ bytes ∈ o, ∃ out, Good out ∧ Image bytes.val out ∧ (out.map some).Perm (sites.val.map (resolve (placed r))) :=
  written (run_places r fits) sites

/-- A lookup in what a run wrote gives the exact row in the output. -/
theorem run_round (r : capture.RelaRun) (fits : r.start.val + 24 * r.count.val < 2 ^ 64)
    (sites : alloc.vec.Vec (LoaderSite capture.RelaIndex)) (bytes : alloc.vec.Vec Std.U8)
    (h : capture.RelaRun.encode r sites = ok (some bytes)) :
    ∃ v, View.parse bytes.deref = ok (some v) ∧ ∀ a b, ∃ o, View.get v a b = ok o ∧
      ∀ t, o = some t ↔ pair t = (a, b) ∧ ∃ s ∈ sites.val, s.address = t.address ∧ (s.section, s.ordinal) = (a, b) ∧
        match s.row, t.row with
        | none, none => True
        | some i, some o => i.val < r.count.val ∧ o.val = r.start.val + 24 * i.val
        | _, _ => False := by
  obtain ⟨v, parsed, is⟩ := round (run_places r fits) sites bytes h
  refine ⟨v, parsed, fun a b => ?_⟩
  obtain ⟨o, run, is⟩ := is a b
  refine ⟨o, run, fun t => (is t).trans (and_congr_right fun key => exists_congr fun s => and_congr_right fun _ => ?_)⟩
  obtain ⟨a1, b1, c1, r1⟩ := t
  obtain ⟨a2, b2, c2, r2⟩ := s
  simp only [pair, Prod.mk.injEq] at key
  obtain ⟨rfl, rfl⟩ := key
  cases r2 with
  | none => cases r1 <;> simp [resolve]; tauto
  | some i =>
    cases r1 with
    | none => simp [resolve]
    | some k =>
      simp only [resolve, Option.map_eq_some_iff, LoaderSite.mk.injEq, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨o, there, rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, ⟨rfl, rfl⟩, placed_val there⟩
      · rintro ⟨rfl, ⟨rfl, rfl⟩, low, isk⟩
        refine ⟨k, ?_, rfl, rfl, rfl, rfl⟩
        have := k.hBounds
        rw [placed, dite_eq_left (show i.val < r.count.val ∧ _ from ⟨low, by omega⟩)]
        exact congrArg some (UScalar.eq_of_val_eq (by rw [isk]; simp))

/-- Runs follow each other: a row of a later input is where the whole table has it. -/
theorem runs_join (cursor : Std.U64) (first second : Std.Usize) (r1 r2 : capture.RelaRun) (mid last : Std.U64)
    (a : capture.RelaRun.take cursor first = ok (some r1, mid)) (b : capture.RelaRun.take mid second = ok (some r2, last)) :
    r2.start.val = cursor.val + 24 * first.val ∧ r2.count = second ∧ last.val = cursor.val + 24 * (first.val + second.val) := by
  obtain ⟨o, c, run, is⟩ := take_exact cursor first
  obtain ⟨o', c', run', is'⟩ := take_exact mid second
  have e := run.symm.trans a
  have e' := run'.symm.trans b
  simp only [ok.injEq, Prod.mk.injEq] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := e'
  split at is
  · split at is'
    · obtain ⟨-, x⟩ := is
      obtain ⟨y, z⟩ := is'
      cases y
      exact ⟨x, rfl, by omega⟩
    · simp at is'
  · simp at is

#print axioms encode_round
#print axioms run_written
#print axioms run_round
#print axioms runs_join
end Loader
