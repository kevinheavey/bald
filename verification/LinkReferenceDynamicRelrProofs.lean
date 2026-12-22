import LinkReferenceDynamic

/-! Recover all sites and implicit addends from the published RELR
table. The schedule lemma also applies to unencodable odd addresses
that retain a RELA row, even in an image containing both formats. -/
namespace LinkReference.Dynamic
open Relr Relr.Elf Relr.Dynamic

variable {j : Job} {m : Map} {o : Dso} {extra : List (Option Request)}

/-- Moving the encodable sites to the front preserves all pointers
and their multiplicities, including the deduplicated GOT anchors. -/
theorem relativePartition (j : Job) (m : Map) :
    (j.packedPointers m ++ j.fixups.explicit m j.output.packRelative).Perm j.fixups.pointers := by
  cases enabled : j.output.packRelative with
  | false =>
    simp [Job.packedPointers,Fixups.explicit,packedAt,enabled]
    rw [List.filter_eq_self.mpr (by simp)]
  | true =>
    simp only [Job.packedPointers,enabled,Bool.not_true,Bool.false_eq_true,ite_false,Fixups.explicit]
    exact ((List.mergeSort_perm _ _).append_right _).trans
      (List.filter_append_perm (fun p : LocalPointer => packedAt true (p.site m)) _)

theorem packedCapability (pub : PublishesAt j o m extra)
    (enabled : j.output.packRelative) (dependency : ascii "libc.so.6" ∈ j.needed) :
    (ascii "libc.so.6",ascii "GLIBC_ABI_DT_RELR") ∈ o.vers.requirements := by
  obtain ⟨_,_,_,_,_,reqs,_⟩ := pub
  have h : (ascii "libc.so.6",ascii "GLIBC_ABI_DT_RELR") ∈ j.versions.required := by
    apply List.mem_eraseDups.mpr
    apply List.mem_append_right
    simp [Job.versions,enabled,dependency]
  rw [reqs]
  exact List.mem_flatMap.mpr ⟨ascii "libc.so.6",List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨_,h,rfl⟩),List.mem_filter.mpr ⟨h,by simp⟩⟩

theorem packedStream (pub : PublishesAt j o m extra) :
    let a := addr m ".relr.dyn"
    let n := 8*(j.relrWords m).length
    n ≤ 8*(j.packedSites m).length ∧
    readIncremental (Store.read (bytes o.src.bytes) a n) = some (j.packedSites m) ∧
    (if n = 0 then
      o.dir.ts.lookup 36 = none ∧ o.dir.ts.lookup 35 = none ∧ o.dir.ts.lookup 37 = none
    else
      o.dir.ts.lookup 36 = some a ∧ o.dir.ts.lookup 35 = some n ∧ o.dir.ts.lookup 37 = some 8 ∧
      Mapping.mapRange o.dir.ss o.src.bytes.size a n = some a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cfg⟩ := pub
  obtain ⟨_,ordered,bounds,_,ok,wire,tags⟩ := cfg
  have fit : ∀ p ∈ j.packedSites m, p < 256^8 := fun p hp => (bounds p hp).2
  have even : ∀ p ∈ j.packedSites m, p % 2 = 0 := fun p hp => (bounds p hp).1
  have h := packBounds 8 (.inr rfl) (j.packedSites m).length none (j.packedSites m) fit
  refine ⟨Nat.mul_le_mul_left 8 h.1,?_,?_⟩
  · rw [wire,readIncremental,byteSize,Nat.mul_mod_right,ite_eq_left rfl,
      Nat.mul_div_cancel_left _ (by decide),readSerialized 8 false (j.relrWords m) h.2,checkedSpec,ite_eq_left ok]
    exact congrArg some (by simpa [decode, Job.relrWords] using roundTrip 8 (.inr rfl) _ ordered even 0)
  · simpa [Nat.mul_eq_zero] using tags

theorem packedWord (pub : PublishesAt j o m extra) {p : LocalPointer}
    (mem : p ∈ j.packedPointers m) :
    let site := p.site m
    let value := p.value m
    peek 8 o.mem site = value ∧ Request.mk site (.relr value) ∈ o.rs ∧
    ∀ bias scope, applies scope o.mem o.rs → ∀ schedule,
      List.Perm schedule (o.rs.map Request.lower) →
      (schedule.map Op.site).count site = 1 ∧
      peek 8 (relocate scope o.mem o.rs bias schedule) site = (bias+value) % 2^64 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rows,_,_,initial,_⟩ := pub
  have req : Request.mk (p.site m) (.relr (p.value m)) ∈ o.rs := by
    apply List.mem_of_mem_take (i := (j.packedRows m).length)
    rw [rows]
    exact List.mem_map.mpr ⟨p,mem,rfl⟩
  exact ⟨initial p mem,req,fun bias _ ok _ pm => (apply_sound ok bias pm).1 _ req⟩

theorem rebaseApplied {site value : Nat} {scope schedule}
    (req : rebaseRequest o site value ∈ o.rs) (ok : applies scope o.mem o.rs)
    (bias : Nat) (pm : List.Perm schedule (o.rs.map Request.lower)) :
    (schedule.map Op.site).count site = 1 ∧
    peek 8 (relocate scope o.mem o.rs bias schedule) site = (bias+value) % 2^64 := by
  unfold rebaseRequest at req
  split at req <;> exact (apply_sound ok bias pm).1 _ req

theorem rebaseStartup {site value bias word : Nat} {scope delay dw}
    (h : Value scope bias (Lazy.startup delay o.mem (rebaseRequest o site value)).expr word dw) :
    word = (bias+value) % 2^64 := by
  unfold rebaseRequest at h
  split at h <;> exact h

end LinkReference.Dynamic
