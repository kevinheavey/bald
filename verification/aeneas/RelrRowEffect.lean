import RelrRowBytes
import RelrStoreReads

/-! X129. Observe an application word in the queue before publishing an edit.
The mapping of distinct addresses must keep their eight-byte fields disjoint. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode Mixed Replay

def placed (loc : Locate) (k : Std.U32) (rs : List Rela) :=
  ((rs.filter fun r => decide (packs k r)).filter fun r => (loc r.offset).isSome).map Rela.offset

def adds (loc : Locate) (k : Std.U32) (rs : List Rela) : Queue :=
  (rs.filter fun r => decide (packs k r)).filterMap fun r =>
    (loc r.offset).map fun pos => (pos.val, octets 8 r.addend.bv.toNat)

def allMapped (loc : Locate) (k : Std.U32) (rs : List Rela) :=
  (rs.filter fun r => decide (packs k r)).all fun r => (loc r.offset).isSome

def hits (loc : Locate) (k : Std.U32) (q : Nat) (r : Rela) :=
  decide (packs k r) && (loc r.offset).isSome && (r.offset.val == q)

def update (loc : Locate) (k : Std.U32) (q old : Nat) (r : Rela) :=
  if hits loc k q r then r.addend.bv.toNat else old

/-- Only packed rows in this edit can write an addend. Adjacent bytes
in a load segment need not map to disjoint eight-byte words. -/
def Separated (loc : Locate) (k : Std.U32) (rs : List Rela) (q pos : Nat) : Prop :=
  ∀ r ∈ rs, packs k r → ∀ p, loc r.offset = some p →
    (r.offset.val = q → p.val = pos) ∧
    (r.offset.val ≠ q → p.val + 8 ≤ pos ∨ pos + 8 ≤ p.val)

/-- All eight bytes agree after every prefix, including writes past an
unmapped record in a speculative plan. Publication handles rollback. -/
theorem stagedBytes (loc : Locate) (k : Std.U32) (q pos : Nat) (rs : List Rela)
    (disjoint : Separated loc k rs q pos) (f : Store.File) (old : Nat) (before : Store.read f pos 8 = octets 8 old) :
    Store.read (Store.queue f (writes (adds loc k rs))) pos 8 =
      octets 8 (rs.foldl (update loc k q) old) := by
  revert disjoint
  induction rs generalizing old f with
  | nil => exact fun _ => before
  | cons r rs ih =>
    intro disjoint
    have tail : Separated loc k rs q pos :=
      fun s hs => disjoint s (List.mem_cons_of_mem _ hs)
    by_cases pack : packs k r
    · cases eq : loc r.offset with
      | none =>
        simpa [adds, writes, pack, eq, update, hits] using ih f old before tail
      | some dest =>
        let a : Store.Write := ⟨dest.val, octets 8 r.addend.bv.toNat⟩
        have len : a.bytes.length = 8 := rfl
        have step : writes (adds loc k (r :: rs)) = a :: writes (adds loc k rs) := by
          simp [adds, pack, eq, writes, a]
        rw [step, Store.queue_cons, List.foldl_cons]
        apply ih _ _ _ tail
        obtain ⟨here, away⟩ := disjoint r (by simp) pack _ eq
        by_cases hit : r.offset.val = q
        · have addr : a.offset = pos := here hit
          have wrote := Store.read_write f a
          rw [len, addr] at wrote
          simpa only [update, hits, decide_eq_true pack, eq, Option.isSome_some,
            beq_iff_eq.mpr hit, Bool.and_self, ite_true] using wrote
        · have outside : a.offset + a.bytes.length ≤ pos ∨ pos + 8 ≤ a.offset := by
            rw [len]
            exact away hit
          rw [Store.read_disjoint _ _ _ _ outside]
          simpa [update, hits, hit] using before
    · simpa [adds, writes, pack, update, hits] using ih f old before tail

def stage {F : Type} (fn : MapFn F) (f : F) (k : Std.U32) (r : Rela)
    (p : EditPlan) (w : Writes) : Result (Option (EditPlan × Writes)) := do
  let choice ← route fn r k f
  match choice with
  | none => ok none
  | some step =>
    let next ← p.push step w
    ok (some next)

def Effect (loc : Locate) (k : Std.U32) (r : Rela) (p : EditPlan) (w : Writes) :
    Option (EditPlan × Writes) → Prop
  | none => packs k r ∧ loc r.offset = none
  | some (next,v) =>
    allMapped loc k [r] ∧ next.tags = p.tags ∧
    next.places.val = p.places.val ++ placed loc k [r] ∧
    next.other.val = p.other.val ++ (if packs k r then [] else [r]) ∧
    queue v = queue w ++ adds loc k [r]

theorem stageRow {F : Type} (fn : MapFn F) (f : F) (loc : Locate)
    (mapEq : ∀ x, fn.call f x = ok (loc x)) (k : Std.U32) (r : Rela)
    (p : EditPlan) (w : Writes) (room : p.places.val.length < Std.Usize.max)
    (other : p.other.val.length < Std.Usize.max) (space : w.bytes.val.length < Std.Usize.max) :
    stage fn f k r p w ⦃ out => Effect loc k r p w out ⦄ := by
  rw [stage, routed fn f loc mapEq, bind_ok]
  by_cases h : packs k r
  · cases t : loc r.offset with
    | none => simp [h, Effect, t]
    | some dest =>
      obtain ⟨⟨p',w'⟩, run, tags, sites, left, q⟩ := returned (packed p w r dest room space)
      simp [h, t, run, Effect, tags, sites, left, q, allMapped, placed, adds]
  · obtain ⟨⟨p',w'⟩, run, tags, sites, left, eq⟩ := returned (unpacked p w r other)
    simp [h, run, Effect, tags, sites, left, eq, allMapped, placed, adds]

/-- The extracted reader and both routing branches, including the residual
re-encoding. A short final row is rejected before it can affect the plan. -/
theorem readAndStage {F : Type} (fn : MapFn F) (f : F) (loc : Locate)
    (mapEq : ∀ x, fn.call f x = ok (loc x)) (k : Std.U32)
    (s : Bytes) (off : Std.Usize) (p : EditPlan) (w : Writes)
    (room : p.places.val.length < Std.Usize.max) (other : p.other.val.length < Std.Usize.max)
    (space : w.bytes.val.length < Std.Usize.max) :
    Rela.read s off ⦃ row =>
      if off.val + 24 ≤ s.val.length then
        ∃ r, row = some r ∧ r = readRow s off.val ∧
          (r.encode ⦃ a => a.val.map UScalar.val = ((s.val.drop off.val).take 24).map UScalar.val ⦄) ∧
          stage fn f k r p w ⦃ out => Effect loc k r p w out ⦄
      else row = none ⦄ := by
  apply WP.spec_mono (readBack s off)
  intro row h
  split <;> simp_all only [ite_true, ite_false]
  · obtain ⟨r, eq, fields, bytes⟩ := h
    exact ⟨r, eq, fields, bytes, stageRow fn f loc mapEq k r p w room other space⟩

#print axioms readAndStage
#print axioms stagedBytes
end Relr.Extracted.Edit
