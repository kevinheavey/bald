import HeadStage

/-! PT_GNU_RELRO starts inside a LOAD and says where its first bytes are in the file: `file_offset` finds the section
that the range starts with. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open Relr.Dynamic Relr.Dynamic.Place
namespace RelroPlace
open LoadStage
set_option linter.unusedSimpArgs false
-- The two builds of the crate count in different ways, so each needs other steps.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The section has bytes in the file for this address. -/
def Hit (x : Nat) (s : Step.Section) : Prop :=
  s.flags.val.testBit 1 ∧ s.sh_type.val ≠ 8 ∧ s.addr.val ≤ x ∧ x < s.addr.val + s.size.val

theorem search (outs : Slice Step.Section) (x base : Std.U64)
    (fits : ∀ s ∈ outs.val, s.flags.val.testBit 1 → s.sh_type.val ≠ 8 → s.addr.val + s.size.val ≤ Std.U64.max)
    (room : ∀ s ∈ outs.val, Hit x.val s → UScalar.val (ty := .U64) s.offset + s.size.val ≤ Std.U64.max) :
    ∃ r, relro.file_offset outs x base = ok r ∧
      ((∃ s ∈ outs.val, Hit x.val s ∧ UScalar.val (ty := .U64) r = UScalar.val (ty := .U64) s.offset + (x.val - s.addr.val)) ∨
        ∀ s ∈ outs.val, ¬Hit x.val s) := by
  have short := outs.property
  unfold relro.file_offset relro.file_offset_loop
  refine LoopRun.run _ outs.val.length
    (fun n k => k.val = n ∧ n ≤ outs.val.length ∧ ∀ i s, i < n → outs.val[i]? = some s → ¬Hit x.val s) _ ?_ 0 _
    ⟨rfl,Nat.zero_le _,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro n k ⟨rfl,le,no⟩
  unfold relro.file_offset_loop.body
  have len : (Slice.len outs).val = outs.val.length := by simp
  by_cases more : k.val < outs.val.length
  swap
  · refine .inr ⟨core.num.U64.saturating_sub x base,by
      rw [ite_eq_right (by rw [UScalar.lt_equiv,len]; exact more)]
      simp only [lift,bind_ok,bald_address_domains.FileOffset.new],.inr fun s mem hit => ?_⟩
    obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp mem
    exact no i s (by have := (List.getElem?_eq_some_iff.mp f).1; omega) f hit
  obtain ⟨s,at_⟩ : ∃ s, outs.val[k.val]? = some s := ⟨_,List.getElem?_eq_getElem more⟩
  have mem := List.mem_of_getElem? at_
  obtain ⟨k',u1,u2,u3⟩ := LoopRun.up k (by omega)
  have allocBit : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    rw [bald_elf_types.SHF_ALLOC]; exact Straight.shl _ _ (by decide)
  have kind : (s.sh_type = 8#u32) ↔ s.sh_type.val = 8 := by rw [UScalar.eq_equiv]; rfl
  -- The loop goes on past a section without the address.
  have on (miss : ¬Hit x.val s) : k'.val = k.val + 1 ∧ k'.val ≤ outs.val.length ∧
      ∀ i t, i < k'.val → outs.val[i]? = some t → ¬Hit x.val t := by
    refine ⟨u3,by omega,fun i t lt f => ?_⟩
    by_cases e : i = k.val
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans f)
      exact miss
    · exact no i t (by omega) f
  have lt : k < Slice.len outs := by rw [UScalar.lt_equiv,len]; exact more
  have skip (miss : ¬Hit x.val s) : ∃ b, (do let next1 ← k + 1#usize; ok (.cont next1) :
      Result (ControlFlow Std.Usize bald_address_domains.FileOffset)) = ok (.cont b) ∧ k.val < outs.val.length ∧
        b.val = k.val + 1 ∧ k.val + 1 ≤ outs.val.length ∧ ∀ i t, i < k.val + 1 → outs.val[i]? = some t → ¬Hit x.val t := by
    refine ⟨k',by rw [u1,bind_ok],more,u3,by omega,?_⟩
    rw [← u3]; exact (on miss).2.2
  have skip' (miss : ¬Hit x.val s) : ∃ b, (do let next1 ← lift (Std.Usize.wrapping_add k 1#usize); ok (.cont next1) :
      Result (ControlFlow Std.Usize bald_address_domains.FileOffset)) = ok (.cont b) ∧ k.val < outs.val.length ∧
        b.val = k.val + 1 ∧ k.val + 1 ≤ outs.val.length ∧ ∀ i t, i < k.val + 1 → outs.val[i]? = some t → ¬Hit x.val t := by
    refine ⟨k',by rw [lift,bind_ok,u2],more,u3,by omega,?_⟩
    rw [← u3]; exact (on miss).2.2
  simp only [lt,ite_true,LoopRun.peek at_,allocBit,bind_ok,bald_layout_merge_types.OutputSection.is_nobits,bald_elf_types.SHT_NOBITS]
  rw [show (lift (s.flags &&& 2#u64) : Result Std.U64) = ok (s.flags &&& 2#u64) from rfl,bind_ok,SectionStep.flag s.flags 2#u64 1 rfl]
  by_cases a : s.flags.val.testBit 1 = true
  swap
  · rw [ite_eq_right a]
    first
      | exact .inl (skip fun h => a h.1)
      | exact .inl (skip' fun h => a h.1)
  rw [ite_eq_left a]
  by_cases z : s.sh_type.val = 8
  · rw [ite_eq_left (by simpa using kind.mpr z)]
    first
      | exact .inl (skip fun h => h.2.1 z)
      | exact .inl (skip' fun h => h.2.1 z)
  rw [ite_eq_right (by simpa using fun h => z (kind.mp h))]
  by_cases lo : s.addr.val ≤ x.val
  swap
  · rw [ite_eq_right (by rw [UScalar.le_equiv]; exact lo)]
    first
      | exact .inl (skip fun h => lo h.2.2.1)
      | exact .inl (skip' fun h => lo h.2.2.1)
  rw [ite_eq_left (by rw [UScalar.le_equiv]; exact lo)]
  obtain ⟨e,a1,a2,ev⟩ := Straight.plus64 s.addr s.size (fits s mem a z)
  simp only [a1,a2,lift,bind_ok]
  by_cases hi : x.val < e.val
  swap
  · rw [ite_eq_right (by rw [UScalar.lt_equiv]; exact hi)]
    first
      | exact .inl (skip fun h => hi (by rw [ev]; exact h.2.2.2))
      | exact .inl (by simpa only [lift,bind_ok] using skip' fun h => hi (by rw [ev]; exact h.2.2.2))
  rw [ite_eq_left (by rw [UScalar.lt_equiv]; exact hi)]
  have hit : Hit x.val s := ⟨a,z,lo,by omega⟩
  obtain ⟨d,b1,b2,dv⟩ := Straight.minus64 x s.addr lo
  have fine := room s mem hit
  obtain ⟨r,c1,c2,rv⟩ := Straight.plus64 s.offset d (by omega)
  refine .inr ⟨r,by simp only [b1,b2,lift,bind_ok,bald_address_domains.FileOffset.Insts.CoreOpsArithAddU64FileOffset.add,c1,c2],
    .inl ⟨s,mem,hit,by rw [rv,dv]⟩⟩

/-- Every section with memory has a place in the order. -/
def Listed (outs : Slice Step.Section) (ss : List Step.Section) : Prop := ∀ s ∈ outs.val, Lives (staged s) → s ∈ ss

/-- LOADs do not overlap in memory. -/
theorem same_load {a : BaldStage.Addresses} (order : a.loads.Pairwise LinkReference.NextLoad) {h h' : LinkReference.Program}
    (m : h ∈ a.loads) (m' : h' ∈ a.loads) {x : Nat} (p : h.segment.vaddr ≤ x ∧ x < h.segment.vaddr + h.segment.memsz)
    (q : h'.segment.vaddr ≤ x ∧ x < h'.segment.vaddr + h'.segment.memsz) : h = h' := by
  have kinds : ∀ h ∈ a.loads, h.segment.kind = 1 := by
    intro h mem
    obtain ⟨s,-,rfl⟩ := List.mem_map.mp mem
    rfl
  have next {g g' : LinkReference.Program} (n : LinkReference.NextLoad g g') (k : g.segment.kind = 1) (k' : g'.segment.kind = 1) :
      g.segment.vaddr + g.segment.memsz ≤ g'.segment.vaddr := by
    rcases (n k k').1 with u|u
    · unfold LinkReference.up at u; omega
    · exact u.2.1
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m'
  rcases Nat.lt_trichotomy i j with o|rfl|o
  · have := next (List.pairwise_iff_getElem.mp order i j hi hj o) (kinds _ m) (kinds _ m'); omega
  · rfl
  · have := next (List.pairwise_iff_getElem.mp order j i hj hi o) (kinds _ m') (kinds _ m); omega

/-- The RELRO range starts in a LOAD. If that LOAD has bytes in the file for the start, `file_offset` says where. -/
theorem placed (outs : Slice Step.Section) (ss : List Step.Section) (listed : Listed outs ss) (among : ∀ s ∈ ss, s ∈ outs.val)
    {before : List Out.Section} {a : BaldStage.Addresses} {start : Nat} (L : Laid before (ss.map staged) a start)
    (wide : a.finish ≤ Std.U64.max) (x base : Std.U64) (o : Out.Section) (mem : o ∈ ss.map staged) (lives : Lives o) (is : x = o.addr) :
    ∃ r, relro.file_offset outs x base = ok r ∧
      (∃ h ∈ a.loads, h.segment.vaddr ≤ x.val ∧ x.val < h.segment.vaddr + h.segment.memsz) ∧
      ∀ h ∈ a.loads, h.segment.vaddr ≤ x.val → x.val < h.segment.vaddr + h.segment.filesz →
        UScalar.val (ty := .U64) r + h.segment.vaddr = h.segment.offset + x.val := by
  have lively {s : Step.Section} (h : Hit x.val s) : Lives (staged s) :=
    ⟨h.1,fun t => h.2.1 t.2,by have := h.2.2; show 0 < s.size.val; omega⟩
  obtain ⟨r,run,spec⟩ := search outs x base (fun s m b z => by
      by_cases e : s.size.val = 0
      · rw [e]; scalar_tac
      · have := (L.aligned (staged s) (List.mem_map_of_mem (listed s m ⟨b,fun t => z t.2,Nat.pos_of_ne_zero e⟩)) b fun t => z t.2).2
        have : s.addr.val + s.size.val < 2^47 := this
        rw [Std.U64.max_eq]; omega) (fun s m hit => by
      have := (L.files (staged s) (List.mem_map_of_mem (listed s m (lively hit))) hit.1 hit.2.1 (lively hit).2.2).2
      exact Nat.le_trans this wide)
  obtain ⟨h₀,in₀,c⟩ := L.carried o mem lives.1 lives.2.1 lives.2.2
  have sound := L.sound h₀ in₀
  have size := lives.2.2
  have low := c.start
  have inside : x.val < h₀.segment.vaddr + h₀.segment.memsz := by
    rw [is]
    by_cases z : o.sh_type.val = 8
    · have := (c.zero z).2.1; omega
    · have := (c.stored z).1; have := sound.room; omega
  refine ⟨r,run,⟨h₀,in₀,by rw [is]; exact low,inside⟩,fun h m lo hi => ?_⟩
  obtain rfl : h = h₀ := same_load L.order m in₀ ⟨lo,by have := (L.sound h m).room; omega⟩ ⟨by rw [is]; exact low,inside⟩
  by_cases z : o.sh_type.val = 8
  · have := (c.zero z).1; rw [is] at hi; omega
  obtain ⟨s,mem',rfl⟩ := List.mem_map.mp mem
  have here : Hit x.val s := ⟨lives.1,z,by rw [is]; exact Nat.le_refl _,by rw [is]; show s.addr.val < s.addr.val + s.size.val; have : 0 < s.size.val := size; omega⟩
  rcases spec with ⟨t,mt,hit,rv⟩|none_
  swap
  · exact absurd here (none_ s (among s mem'))
  have mt' := listed t mt (lively hit)
  -- Sections do not overlap, so the first match is this one.
  have one : staged t = staged s := by
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_map_of_mem (f := staged) mt')
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
    have lt := (lively hit)
    have p : t.addr.val ≤ x.val ∧ x.val < t.addr.val + t.size.val := hit.2.2
    have q : s.addr.val ≤ x.val ∧ x.val < s.addr.val + s.size.val := here.2.2
    rcases Nat.lt_trichotomy i j with u|rfl|u
    · have := List.pairwise_iff_getElem.mp L.apart i j hi hj u
      rw [ei,ej] at this
      have : t.addr.val + t.size.val ≤ s.addr.val := this lives.1 lt.2.1 lives.2.1
      omega
    · exact ei.symm.trans ej
    · have := List.pairwise_iff_getElem.mp L.apart j i hj hi u
      rw [ei,ej] at this
      have : s.addr.val + s.size.val ≤ t.addr.val := this lt.1 lives.2.1 lt.2.1
      omega
  have off : (staged t).offset = (staged s).offset := by rw [one]
  have adr : (staged t).addr = (staged s).addr := by rw [one]
  have stored := (c.stored z).2
  rw [rv,show t.offset = s.offset from off,show t.addr = s.addr from adr]
  have : s.offset.val = h.segment.offset + (s.addr.val - h.segment.vaddr) := stored
  have xv : x.val = s.addr.val := by rw [is]; rfl
  have low : h.segment.vaddr ≤ s.addr.val := low
  omega

#print axioms placed

end RelroPlace
