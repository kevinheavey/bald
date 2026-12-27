import LinkOccGuardNames
import NamesOccur

/-! Pass the validated global suffix to the extracted FileRows reader.
This is the no-wrap aggregate. The key callback and sketches are arbitrary.
The caller must supply a successful read or scatter, not a length bound. -/
open Aeneas Aeneas.Std Result bald_resolve_shards
namespace LinkReference.Occurrence.Guard
set_option maxHeartbeats 3000000

def scatterRow (m : Meta) : bald_input_facts.member.GsymMeta :=
  ⟨m.len,m.flags,m.h,m.c⟩

variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {u : BaldStage.Parsed σ} {b : ByteArray} {f : Relr.Elf.Objects.FileInfo}
  {look : BaldStage.Lookup} {ρ K : Type} [Foreign ρ]
  {keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32}

def first (u : BaldStage.Parsed σ) :=
  if u.file.first_global.val ≤ u.file.symbols.val.length then u.file.first_global else u.file.symbols.len

theorem first_eq (u : BaldStage.Parsed σ) :
    (first u).val = min u.file.first_global.val u.file.symbols.val.length := by
  unfold first
  split
  · exact (min_eq_left (by assumption)).symm
  · rw [Slice.len_val,Slice.length]; omega

def rows (u : BaldStage.Parsed σ) (sketch : Option (bald_cardinality.AtomicSketches (σ := ρ)))
    (key : K) : FileRows (σ := ρ) K :=
  ⟨project scatterRow u.file.gsym_meta,sketch,first u,key⟩

variable {sketch : Option (bald_cardinality.AtomicSketches (σ := ρ))} {key : K}

theorem extent (pass : Passed u) :
    (rows u sketch key).first.val + (rows u sketch key).metas.val.length =
      u.file.symbols.val.length ∧ u.file.symbols.val.length < 2^32 := by
  obtain ⟨fits,count,_⟩ := validated pass
  simp only [rows,project,Slice.from_val,List.length_map,first_eq]
  exact ⟨by omega,fits⟩

/-- Subtracting the clamped first index gives exactly the length
passed to scatter, in either arithmetic profile. -/
theorem suffix (pass : Passed u) :
    let n := (rows u sketch key).metas.len
    u.file.symbols.len - first u = ok n ∧
      lift (Std.Usize.wrapping_sub u.file.symbols.len (first u)) = ok n := by
  obtain ⟨eq,_⟩ := extent (sketch := sketch) (key := key) pass
  have le : (first u).val ≤ u.file.symbols.len.val := by
    rw [first_eq,Slice.len_val,Slice.length]; exact min_le_right ..
  obtain ⟨n,sub,val,_⟩ := Keys.returned (UScalar.sub_spec le)
  have same : n = (rows u sketch key).metas.len := by
    apply UScalar.eq_of_val_eq
    rw [val,Slice.len_val,Slice.len_val,Slice.length,Slice.length,← eq]
    exact Nat.add_sub_cancel_left _ _
  rw [same] at sub
  exact Keys.bothIndex sub

theorem safe (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    (nul : u.file.strtab.val.length ≤ 2^31-1 → u.file.gsym_meta.val ≠ [] → 0#u8 ∈ u.file.strtab.val)
    (pass : Passed u) : ∀ m ∈ (rows u sketch key).metas.val, m.len.val < 2147483647 := by
  simp only [rows,project,Slice.from_val,List.forall_mem_map,scatterRow]
  exact lengths read indexed nul pass

/-- No index or addition bound is required of the caller. Even for a
clamped first_global, a successful read forces a nonempty suffix. -/
theorem next (read : BaldStage.ReadsTables u b f) (indexed : BaldStage.Indexed look u b f)
    (nul : u.file.strtab.val.length ≤ 2^31-1 → u.file.gsym_meta.val ≠ [] → 0#u8 ∈ u.file.strtab.val)
    (pass : Passed u) {i : Std.Usize} {w r'}
    (ran : (shared keys).next (rows u sketch key) i = ok (w,r')) :
    r' = rows u sketch key ∧
    ∃ m x s, u.file.gsym_meta.val[i.val]? = some m ∧
      u.file.symbols.val[u.file.first_global.val + i.val]? = some x ∧
      f.symbols[u.file.first_global.val + i.val]? = some s ∧
      BaldStage.text u.file.strtab x.st_name.val = s.name ∧
      m.len.val = s.name.length ∧ m.c.val = look.hash s.name ∧
      m.h.val % 16 = look.route s.name ∧ m.len.val < 2147483647 ∧
      Tells (scatterRow m) (u.file.first_global.val + i.val) w := by
  let r := rows u sketch key
  have inside : i.val < r.metas.val.length := by
    by_contra out
    have miss : r.metas.index_usize i = fail .arrayOutOfBounds := by
      simp [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_none (Nat.le_of_not_lt out)]
    change (shared keys).next r i = _ at ran
    simp only [shared,FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next,miss,bind_fail] at ran
    simp at ran
  obtain ⟨countEq,fits⟩ := extent (sketch := sketch) (key := key) pass
  have few : r.first.val + i.val < 2^32 :=
    (Nat.add_lt_add_left inside _).trans (countEq.trans_lt fits)
  have fg : r.first.val = u.file.first_global.val := by
    have lt : r.first.val < u.file.symbols.val.length :=
      (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt inside)).trans_eq countEq
    change (first u).val < _ at lt
    rw [first_eq] at lt
    exact (first_eq u).trans (min_eq_left (by omega))
  obtain ⟨same,m,atRow,tells⟩ := next_tells ran few (safe read indexed nul pass)
  simp only [rows,project,Slice.from_val,List.getElem?_map] at atRow
  obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp atRow
  obtain ⟨x,s,hx,hs,text,len,hash,route⟩ := aligned read indexed hit
  exact ⟨same,a,x,s,hit,hx,hs,text,len,hash,route,lengths read indexed nul pass a
    (List.mem_of_getElem? hit),by rw [← fg]; exact tells⟩

#print axioms extent
#print axioms suffix
#print axioms safe
#print axioms next
end LinkReference.Occurrence.Guard
