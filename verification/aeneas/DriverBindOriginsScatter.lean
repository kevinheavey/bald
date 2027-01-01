import NumberedNames
import DriverBindOriginsWalk
import FirstPass

/-! Recover both coordinates from the actual scatter, including nonzero
shard offsets. Numbering changes the upper half of identity_or_wrapped.
The publication contract preserves only the symbol indices and offsets. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverBindOrigins
open bald_resolve_shards (FileRows shared shard_lists_at)
open bald_resolve_walk (Place places)
open bald_resolve_names (Spot spots before Intervals)
open Relr.Elf.Objects (FileInfo)

variable {ω τ ρ K : Type} [bald_resolve_walk.Foreign ω] [bald_output_apply_types.Foreign τ]
  [bald_resolve_shards.Foreign ρ]

def convertMeta (m : bald_output_apply_types.bald_input_facts.member.GsymMeta) :
    bald_resolve_shards.bald_input_facts.member.GsymMeta := ⟨m.len,m.flags,m.h,m.c⟩

abbrev KeyFn (K : Type) :=
  core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32

/-- The two boundary rows are shared with the preceding and following files.
The gaps between a file's own intervals can hold other files' entries. -/
abbrev Boundaries := Std.Array Std.U32 17#usize × Std.Array Std.U32 17#usize

structure FileRanges (l : List Nat) (bounds : Boundaries) (origin : Nat → Nat) : Prop where
  intervals : Intervals l origin
  starts : ∀ s ≤ 16, ∃ x, bounds.1.val[s]? = some x ∧ x.val = origin s
  ends : ∀ s < 16, ∃ x, bounds.2.val[s]? = some x ∧ x.val = origin s + before l s l.length

/-- Only records in this file's intervals belong to it. Later files can fill the gaps. -/
def Within (l : List Nat) (origin : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ s < 16, ∀ k ∈ List.range' (origin s) (before l s l.length), P k

/-- The source and destination projections of one scatter. No target
symbol, name, selected place or assigned ID appears in these conditions. -/
structure Scatter (keys : KeyFn K) (d : Region ω) (f : Nat) (u : BaldStage.Parsed τ)
    (r : FileRows (σ := ρ) K) : Prop where
  first : r.first = u.file.first_global
  metadata : r.metas.val = u.file.gsym_meta.val.map convertMeta
  few : r.first.val + r.metas.val.length < 2^32
  lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647
  run : ∃ bounds : Boundaries, ∃ origin old slots out os,
    FileRanges (r.metas.val.map (·.h.val % 16)) bounds origin ∧
    bald_resolve_names.scatter.scatter (shared keys) r r.metas.len bounds.1 old slots = ok out ∧
    d.names.per_file.val[f]? = some (os,bounds) ∧
    Within (r.metas.val.map (·.h.val % 16)) origin fun k =>
      (os.val[k]?).map (·.sym) = (out.2.2.1.val[k]?).map (·.sym)

variable {keys : KeyFn K} {d : Region ω} {r : FileRows (σ := ρ) K}
  {f j : Nat} {u : BaldStage.Parsed τ} {info : FileInfo} {s : Relr.Elf.Objects.Symbol}

theorem Scatter.selected (h : Scatter keys d f u r) (sh : d.shard.val < 16)
    (defn : Definition u info j s) {b} (read : BaldStage.Reads u b info)
    (ordered : LinkObjects.orderedBindings info = true) {route : List Nat → Nat}
    (routes : List.Forall₂ (fun m t => m.h.val % 16 = route t.name)
      u.file.gsym_meta.val (info.symbols.toList.drop u.file.first_global.val))
    (chosen : route s.name = d.shard.val) :
    ∃ k, (d.bounds f).1 ≤ k ∧ k < (d.bounds f).2 ∧
      ∃ occ, (d.entries f)[k]? = some occ ∧ occ.sym.val = j := by
  obtain ⟨bounds,origin,old,slots,out,os,parts,ran,file,copy⟩ := h.run
  have metas : List.Forall₂ (fun m t => m.h.val % 16 = route t.name)
      r.metas.val (info.symbols.toList.drop r.first.val) := by
    rw [h.first,h.metadata,List.forall₂_map_left_iff]
    exact routes
  have split_ : ∀ i x, info.symbols.toList[i]? = some x →
      ((x.binding != 0) = true ↔ r.first.val ≤ i) := by
    intro i x at_
    rw [Array.getElem?_toList] at at_
    rw [h.first,bne_iff_ne,ne_eq,read.globals ordered i x at_,Nat.not_lt]
  have lists := shard_lists_at h.few h.lens (route := fun t : Relr.Elf.Objects.Symbol => route t.name)
    (global := fun t => t.binding != 0) metas split_ parts.intervals parts.starts ran d.shard.val
  let l := r.metas.val.map (·.h.val % 16)
  have mem : some j ∈ (List.range' (origin d.shard.val) (before l d.shard.val l.length)).map (fun k => (out.2.2.1.val[k]?).map (·.sym.val)) := by
    rw [lists]
    exact List.mem_map.mpr ⟨j,List.mem_map.mpr ⟨(j,s),List.mem_filter.mpr
      ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact defn.row),
        by simp [defn.global,chosen]⟩,rfl⟩,rfl⟩
  obtain ⟨k,interval,at_⟩ := List.mem_map.mp mem
  obtain ⟨o,readO,eq⟩ := Option.map_eq_some_iff.mp at_
  have post := copy _ sh k interval
  simp only [readO,Option.map_some] at post
  obtain ⟨occ,atOcc,same⟩ := Option.map_eq_some_iff.mp post
  obtain ⟨lo,loAt,loEq⟩ := parts.starts d.shard.val sh.le
  obtain ⟨hi,hiAt,hiEq⟩ := parts.ends d.shard.val sh
  have range := List.mem_range'_1.mp interval
  refine ⟨k,?_,?_,occ,?_,by rw [same]; exact eq⟩
  · simpa [Region.bounds,file,List.getD_eq_getElem?_getD,loAt,loEq,l] using range.1
  · simpa [Region.bounds,file,List.getD_eq_getElem?_getD,hiAt,hiEq,l] using range.2
  · simpa [Region.entries,file] using atOcc

theorem relative {count k : Nat} (file : f < count) (lo : (d.bounds f).1 ≤ k)
    (hi : k < (d.bounds f).2) :
    ∃ p ∈ spots d.span count, d.place p = (f,k) ∧ d.place p ∈ places d.walk count := by
  let p : Spot := (f,k - (d.bounds f).1)
  have eq : d.place p = (f,k) := Prod.ext rfl (Nat.add_sub_of_le lo)
  refine ⟨p,List.mem_flatMap.mpr ⟨f,List.mem_range.mpr file,?_⟩,eq,?_⟩
  · exact List.mem_map.mpr ⟨p.2,List.mem_range'_1.mpr (by simp [Region.span,p]; omega),rfl⟩
  · rw [eq]
    refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr file,List.mem_map.mpr ⟨k,?_,rfl⟩⟩
    change k ∈ List.range' (d.bounds f).1 ((d.bounds f).2 - (d.bounds f).1)
    exact List.mem_range'_1.mpr (by omega)

#print axioms Scatter.selected
#print axioms relative
end LinkReference.Equivalence.DriverBindOrigins
