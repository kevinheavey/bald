import DriverDiagClosedWalk
import DriverDiagClosedGate
import DriverRefusalWeakWalk

/-! Pass from a physical ELF row to the local number of its walk.
All matching visits count, including repetitions in different objects. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α ρ : Type} [SharedTypes.Foreign α]
  [bald_resolve_walk.Foreign ρ]
  {p : BaldStage.Program α}

abbrev ElfRow := Relr.Elf.Objects.Symbol

structure Batch (ρ : Type) [bald_resolve_walk.Foreign ρ] (p : BaldStage.Program α) where
  inputs : Inputs (σ := ρ)
  on : Nat → bald_resolve_walk.Contents
  infos : Nat → FileInfo
  route : List Nat → Nat
  read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat
  shown : Nat → Nat → Option (Walk.Global (σ := ρ))
  raw : List ByteArray
  fs : Array SystemLink.ObjectFile
  m : BaldStage.Match
  small : ∀ n, route n < 16
  gnu : inputs.policy.lld_duplicates = false
  direct : ∀ sh < 16, DirectRows inputs (on sh) infos p.files m raw fs
  occurs : ∀ sh < 16, bald_resolve_walk.Occurs inputs (on sh) infos route sh
  job : ∀ sh, sh < 16 → WalkJob inputs (on sh) infos read (shown sh)
  fresh : ∀ sh h, Fresh (job sh h).inst (on sh) (job sh h).shows

namespace Batch
variable (b : Batch ρ p) {f i : Nat} {z : ElfRow}

def AtRow (f i : Nat) (z : ElfRow) :=
  f < b.inputs.files.val.length ∧ (b.infos f).symbols[i]? = some z ∧ z.binding ≠ 0

def Unprovided (n : List Nat) : Prop :=
  ∀ f i z, b.AtRow f i z → z.name = n → z.info = 16 ∧ z.sect = 0

theorem sizes : p.files.length = b.inputs.files.val.length := by
  have d := b.direct 0 (by decide)
  rw [← d.length,← d.rows.size,d.size]

open bald_resolve_walk in
theorem rows {sh} (lt : sh < 16) (valid : f < b.inputs.files.val.length)
    {v} (file : b.inputs.files.val[f]? = some v) :
    ∃ u old, p.files[f]? = some u ∧ BaldStage.ReadsTables u old (b.infos f) ∧
      bald_resolve_walk.Carried v u.file ∧
      ∀ (i : Nat) x z, v.symbols.val[i]? = some x → (b.infos f).symbols[i]? = some z →
        (z.sect = 0 ↔ x.st_shndx = 0#u16) := by
  have d := b.direct sh lt
  have slot : b.m.slots[f]? = some f := by rw [d.slots,List.getElem?_range (b.sizes.symm ▸ valid)]
  obtain ⟨u,old,_,here,_,_,_,o⟩ := d.together.file f _ _ slot file
  refine ⟨u,old,here,o.reads,o.carried,?_⟩
  intro k x t hx ht
  obtain ⟨_,eq,read⟩ := reading o.reads o.carried ht
  cases Option.some.inj (eq.symm.trans hx)
  constructor
  · intro hz
    apply UScalar.eq_of_val_eq
    change _ = 0
    rcases placed o.carried hx read with ⟨long,k,ext,e⟩ | ⟨_,_,_,e | ⟨e,_⟩⟩ | ⟨_,e⟩
    · exact absurd (e.symm.trans hz) (o.long _ _ _ hx long ext)
    · omega
    · unfold LinkIndex.inputLargeCommon at e; omega
    · omega
  · intro zero
    have hz : x.st_shndx.val = 0 := by rw [zero]; rfl
    rcases placed o.carried hx read with ⟨long,_⟩ | ⟨large,_⟩ | ⟨_,e⟩ <;> omega

open bald_resolve_walk in
theorem missing (h : b.AtRow f i z) (absent : b.Unprovided z.name)
    {q} (place : q ∈ places (b.on (b.route z.name)) b.inputs.files.val.length)
    (nm : spelling b.infos (b.on (b.route z.name)) q = z.name) :
    ∃ g, b.shown (b.route z.name) (nameAt (b.on (b.route z.name)) q) = some g ∧
      g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ 3 ≤ g.strong.val := by
  let job := b.job _ (b.small z.name)
  have occ := b.occurs _ (b.small z.name)
  rw [← job.view]
  apply walkMissingMany job.laws job.steady job.plain job.few (b.fresh _ _) job.inv job.clear job.ran
  · rw [by_file]
    have file := List.getElem?_eq_getElem h.1
    refine List.ne_nil_of_mem (a := look (b.inputs.files.val[f]'h.1) (maskOf b.inputs f) ((b.on (b.route z.name)).leaves f) f i) ?_
    refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr h.1,?_⟩
    rw [occ.visits place file]
    exact List.mem_map.mpr ⟨(i,z),List.mem_filter.mpr
      ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact h.2.1),
       by simp [nm,h.2.2]⟩,rfl⟩
  · rw [by_file]
    intro o mem
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp mem
    have valid := List.mem_range.mp ha
    have file := List.getElem?_eq_getElem valid
    rw [occ.visits place file] at hv
    obtain ⟨⟨k,t⟩,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ht,test⟩ := List.mem_filter.mp hc
    rw [List.mk_mem_indexed_iff_getElem?,Array.getElem?_toList] at ht
    simp only [nm,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
    have eq := LinkObjects.key_unique (occ.bytes _ _ _ valid ht) (occ.bytes _ _ _ h.1 h.2.1) test.2
    obtain ⟨info,zero⟩ := absent a k t ⟨valid,ht,test.1⟩ eq
    obtain ⟨_,_,_,reads,c,same⟩ := b.rows (b.small z.name) valid file
    obtain ⟨x,hx,r⟩ := reading reads c ht
    simp only [look,hx,Option.getD_some]
    exact ⟨UScalar.eq_of_val_eq (r.info.trans info),(same k x t hx ht).mp zero⟩

#print axioms missing
end Batch
end LinkReference.Equivalence.DriverRefusalWeak
