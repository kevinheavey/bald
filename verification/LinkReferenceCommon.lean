import LinkReferencePublished
import LinkReferenceBytes

/-! Tentative symbols have no physical section. Prove the storage
requirements of every contributing row, including rows that provided
neither maximum and declarations from extracted members. -/
namespace LinkReference
open LinkResolve LinkPlan LinkObjects Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {r : Request} {j : Job} {k : Nat} {d : Defn} {c : Common}

theorem common_selected (ok : prepare r = .ok j) (tentative : d.common ≠ none)
    (row : ∃ o ∈ select j.source.input, d ∈ o.defs) :
    d ∈ requests (unmasked j.source.input) d.key := by
  obtain ⟨o,selected,m⟩ := row
  obtain ⟨_,_,inputs⟩ := input_declarations ok
  rcases inputs.member ((select_exact _ _).mp rfl) selected with
    cmd | ⟨idx,_,_,_,_,_,table⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact False.elim (tentative rfl)
  obtain ⟨i,sym,_,_,rfl⟩ := (table.definition d).mp m
  have tag : isCommon sym.sect := by
    apply Classical.byContradiction
    intro ne
    simp [fromSymbol,ne] at tentative
  refine requests_iff.mpr ⟨List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨o,selected,m⟩,?_⟩,tentative,rfl⟩
  simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
  intro masked
  have range := (discarded_group ok masked).2.1
  simp only [fromSymbol] at range
  rw [LinkIndex.isCommon_iff] at tag
  unfold LinkIndex.stride inputCommon inputLargeCommon at *
  omega

/-- A real strong definition wins if available. Otherwise the
coalesced object wins even against an earlier weak definition. -/
theorem common_resolution (ok : prepare r = .ok j)
    (m : d ∈ requests (unmasked j.source.input) k) :
    (∃ strong ∈ unmasked j.source.input, strong.common = none ∧ strong.weak = false ∧
      lookup j.source.input k = some strong) ∨
    ∃ c ∈ allocations (unmasked j.source.input), d.common = some c.name ∧
      c.key = k ∧ lookup j.source.input k = some c.defn := by
  classical
  by_cases old : Superseded (unmasked j.source.input) k
  · obtain ⟨x,mem,regular,hard,eq⟩ := old
    refine .inl ⟨x,mem,regular,hard,strong_wins ok ?_⟩
    exact List.mem_filter.mpr ⟨(candidates_exact ..).mpr
      ⟨.inl ⟨regular,(unmasked_exact ..).mp mem⟩,eq⟩,by simp [hard]⟩
  obtain ⟨mem,yes,eq⟩ := requests_iff.mp m
  obtain ⟨name,someName⟩ := Option.ne_none_iff_exists'.mp yes
  let c := aggregate (unmasked j.source.input) k name
  have live : c ∈ allocations (unmasked j.source.input) :=
    allocation_iff.mpr ⟨⟨d,mem,eq,someName⟩,old,rfl⟩
  exact .inr ⟨c,live,someName,rfl,common_wins ok live⟩

theorem alignment_power {a n : Nat} (divides : a ∣ 2^n) : ∃ m : Nat, a = 2^m := by
  induction n generalizing a with
  | zero =>
    have one : a = 1 := Nat.eq_one_of_dvd_one (by simpa using divides)
    exact ⟨0,one⟩
  | succ n ih =>
    obtain ⟨b,eq⟩ := divides
    rw [Nat.pow_succ] at eq
    by_cases even : a % 2 = 0
    · obtain ⟨x,rfl⟩ := Nat.dvd_of_mod_eq_zero even
      rw [Nat.mul_assoc,Nat.mul_comm (2^n)] at eq
      obtain ⟨m,h⟩ := ih (a := x) ⟨b,Nat.mul_left_cancel (by decide) eq⟩
      exact ⟨m+1,by rw [h,Nat.pow_succ,Nat.mul_comm]⟩
    have other : b % 2 = 0 := by
      have test : a * b % 2 = 0 := by rw [← eq,Nat.mul_mod_left]
      rw [Nat.mul_mod,show a%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at test
      exact test
    obtain ⟨x,rfl⟩ := Nat.dvd_of_mod_eq_zero other
    rw [Nat.mul_comm 2 x,← Nat.mul_assoc] at eq
    exact ih ⟨x,Nat.mul_right_cancel (by decide) eq⟩

theorem alignment_divides {a b : Nat} (small : a ∣ maxAlignment) (big : b ∣ maxAlignment) (le : a ≤ b) :
    a ∣ b := by
  obtain ⟨i,rfl⟩ := alignment_power (n := 46) small
  obtain ⟨n,rfl⟩ := alignment_power (n := 46) big
  exact (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr le

theorem common_requirement (ok : prepare r = .ok j)
    (m : d ∈ requests (unmasked j.source.input) k) :
    0 < d.value ∧ d.value ∣ maxAlignment := by
  obtain ⟨_,_,inputs⟩ := input_declarations ok
  obtain ⟨mem,yes,_⟩ := requests_iff.mp m
  obtain ⟨_,someName⟩ := Option.ne_none_iff_exists'.mp yes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,positive,align,rfl,_⟩ := inputs.request mem someName
  exact ⟨positive,Nat.dvd_of_mod_eq_zero align⟩

/-- All declarations share an aligned address. If any requests
storage, the entire allocation resides in writable zero-filled memory.
This holds for both a built image and an accepted alternate placement. -/
theorem common_storage {l : Layout} {out : ByteArray} (ok : prepare r = .ok j)
    (file : Implements j l out) (live : c ∈ allocations (unmasked j.source.input))
    (retained : Retained j c.defn.sectionId) :
    lookup j.source.input c.key = some c.defn ∧
    (0 < c.size → ∃ h ∈ loads out, h.segment.kind = 1 ∧ h.flags = 6 ∧ h.segment.vaddr ≤ target l c.defn ∧
      target l c.defn + c.size ≤ h.segment.vaddr + h.segment.memsz) ∧
    ∀ d ∈ requests (unmasked j.source.input) c.key,
      d.value ∣ target l c.defn ∧ d.size ≤ c.size ∧
      ∀ i < d.size, let a := target l c.defn + i
        Relr.Mapping.offsetOf (segments out) a = none ∧
        Relr.Mapping.loadedByte (segments out) (bytes out) a = some 0 := by
  have part := common_part ok file live retained
  have placement := file.1.2.2.2.2 _ part
  have align := placement.aligned
  have data : target l c.defn = (atId l (commonPart j.options c).block.id).address := rfl
  rw [data]
  have p : partPermissions (commonPart j.options c) = 6 := by
    cases h : c.large <;> simp [partPermissions,commonPart,h]
  refine ⟨common_wins ok live,?_,?_⟩
  · intro positive
    obtain ⟨h,mem,kind,perm,low,span,_⟩ := placement.load positive
    rw [p] at perm
    change _ ∧ _ at span
    exact ⟨h,same_role mem (by rw [perm]; decide),kind,perm,low,span.2.1⟩
  obtain ⟨⟨_,sizes⟩,⟨⟨x,witness,eq⟩,alignments⟩⟩ := maxima live
  obtain ⟨positive,divides⟩ := common_requirement ok witness
  rw [eq] at positive divides
  change _ % max 1 c.alignment = 0 at align
  rw [Nat.max_eq_right positive] at align
  intro y row
  have fit := sizes y row
  have dvd := alignment_divides (common_requirement ok row).2 divides (alignments y row)
  exact ⟨Nat.dvd_trans dvd (Nat.dvd_of_mod_eq_zero align),fit,
    fun _ hi => zero_loaded file part rfl (Nat.lt_of_lt_of_le hi fit)⟩

end LinkReference
