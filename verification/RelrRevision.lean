import RelrPipeline
import RelrRawReuse
import RelrSourceEdit

/-!
Start an incremental run with no external checkpoint, slot manifest or
symbol addresses. A binding records the raw input revision and where to
observe its words. The certificate never stores expected output words.
-/
namespace Relr.Revision

open Elf Mixed Store SourceEdit

structure Binding where
  inputs : List ByteArray
  anchor : Nat
  sites : List Nat

def Represents (d : Dual.Layouts) (p : Dual.Plan) (r : Binding) :=
  (∀ a ∈ r.sites, a ∈ d.relr.fields) ∧
  Raw.prediction r.inputs = .ok (r.sites.map (Pipeline.expected p r.anchor))

structure Start where
  view : Raw.View
  layout : Dual.Layouts
  plan : Dual.Plan
  count : Option Nat

def Start.binding (s : Start) (inputs : List ByteArray) : Binding :=
  ⟨inputs, s.view.anchor, s.view.fields.map Field.site⟩

def extract (b : ByteArray) (v : Raw.View) : Start :=
  let fs := physical v.fields
  let d := Metadata.layouts b v.image fs
  ⟨v, d, Metadata.initial b v.image fs, d.region.locate (Elf.bytes b) Dual.Rebuild.countKey⟩

def exactCount (b : ByteArray) (s : Start) : Bool :=
  match s.count with
  | none => true
  | some o => FileHistory.fetch 8 false (Elf.bytes b) o == s.plan.rela.length

def start (b : ByteArray) (inputs : List ByteArray) : Option Start :=
  match Raw.inspect b inputs true with
  | .error _ => none
  | .ok v =>
    let s := extract b v
    if v.image.width = 8 ∧ v.image.relr.isSome ∧ v.image.other.isSome ∧
        b.size + 16 < 2^64 ∧ exactCount b s then some s else none

structure Ready (b : ByteArray) (inputs : List ByteArray) (s : Start) : Prop where
  parsed : Elf.parse b = .ok s.view.image
  wide : s.view.image.width = 8
  size : b.size + 16 < 2^64
  length : s.layout.relr.size = b.size
  segments : s.layout.relr.segments = s.view.image.segments
  region : s.layout.region = Metadata.region s.view.image
  static : Dual.Static s.layout
  ready : Dual.Ready s.layout s.plan (Elf.bytes b)
  count : Dual.Rebuild.Counter s.layout (Elf.bytes b) s.count s.plan.rela
  represents : Represents s.layout s.plan (s.binding inputs)

variable {b : ByteArray} {inputs : List ByteArray} {s : Start}

private theorem initial_observation (v : Raw.View) (ok : Raw.inspect b inputs true = .ok v)
    (wide : v.image.width = 8) (static : Dual.Static (extract b v).layout)
    (r : Dual.Ready (extract b v).layout (extract b v).plan (Elf.bytes b))
    (ops : (extract b v).plan.actions = v.image.ops) :
    Represents (extract b v).layout (extract b v).plan ((extract b v).binding inputs) := by
  let d := (extract b v).layout
  let p := (extract b v).plan
  have cover : ∀ a ∈ v.fields.map Field.site, a ∈ d.relr.fields := by
    have perm : (physical v.fields).Perm v.fields := List.mergeSort_perm _ _
    exact fun _ h => (perm.map Field.site).mem_iff.mpr h
  refine ⟨cover, ?_⟩
  have observes := ((Raw.valid ok).loadedAt 0 p.actions (by rw [← ops])).1
  change Raw.prediction inputs = .ok ((v.fields.map Field.site).map (Pipeline.expected p v.anchor))
  rw [Raw.predict ok, ← observes]
  have read : Raw.observations b v 0 p.actions =
      (v.fields.map Field.site).map (Pipeline.sample d (Elf.bytes b) v.anchor 0 p.actions) := by
    unfold Raw.observations observe Elf.loaded
    rw [wide]
    rfl
  rw [read]
  have actual := Dual.loaded static r 0 (List.Perm.refl p.actions)
  exact congrArg Except.ok (List.map_congr_left fun a ha =>
    Pipeline.sample_exact static r ⟨rfl,.refl _⟩ actual _ a (cover _ ha))

theorem start_sound (ok : start b inputs = some s) : Ready b inputs s := by
  unfold start at ok
  split at ok
  · contradiction
  · rename_i v h
    simp only at ok
    split at ok
    · rename_i cond
      obtain ⟨wide, packed, mixed, small, cnt⟩ := cond
      cases ok
      have cert := Raw.audited h
      rw [packed] at cert
      have linked := (Objects.object_sound cert).1
      unfold auditSource at linked
      split at linked
      · contradiction
      · rename_i e vals ha
        have eq := congrArg Prod.fst (Except.ok.inj linked)
        change e = v.image at eq
        subst e
        obtain ⟨static, ready, ops⟩ := Metadata.recovered ha wide mixed
        refine ⟨(Raw.valid h).parsed, wide, small, rfl, rfl, rfl, static, ready,
          ⟨rfl, ?_⟩, initial_observation v h wide static ready ops⟩
        intro o found
        unfold exactCount at cnt
        rw [found] at cnt
        exact (beq_iff_eq _ _).mp cnt
    · contradiction

end Relr.Revision
