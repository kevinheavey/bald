import LoadLayout
import LoadCounts
import LoadGroups
import BaldStages

/-! The default layout in the terms of stage 85: Bald groups the sections into
LOADs, gives them addresses and leaves out empty LOADs. Three translations
have types of their own for the same Rust structures. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LoadStage
set_option linter.unusedSimpArgs false

namespace Seg
abbrev Section := bald_layout_segments.bald_layout_merge_types.OutputSection
abbrev Segment := bald_layout_segments.bald_layout_placement.Segment
end Seg
namespace Step
abbrev Section := bald_layout_builtin_step.bald_layout_merge_types.OutputSection
abbrev Segment := bald_layout_builtin_step.bald_layout_placement.Segment
end Step
namespace Out
abbrev Section := bald_output_apply_types.bald_layout_merge_types.OutputSection
abbrev Segment := bald_output_apply_types.bald_layout_placement.Segment
end Out

/-! ## The same structures -/

def grouped (s : Step.Section) : Seg.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def staged (s : Step.Section) : Out.Section :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
    entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
    inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
    script_input_policy := s.script_input_policy }

def opened (g : Seg.Segment) : Step.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

def closed (g : Step.Segment) : Seg.Segment :=
  { flags := g.flags, first := g.first, last := g.last, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

/-- The numbers of its sections do not matter from here on, and the link changes them when empty sections go. -/
def final (g : Seg.Segment) : Out.Segment :=
  { flags := g.flags, first := 0#usize, last := 0#usize, vaddr := g.vaddr, paddr := g.paddr, offset := g.offset,
    filesz := g.filesz, memsz := g.memsz, align := g.align }

def over {α β : Type} (f : α → β) (s : Slice α) : Slice β :=
  .from (s.val.map f) (by rw [List.length_map]; exact s.property)

/-! ## What the default order gives -/

def loaded (s : Step.Section) : Prop := SectionLoads.allocated (grouped s) = true

/-- Facts about the sections of an ordinary link in their final order. -/
structure Usual (ss : List Step.Section) : Prop where
  aligns : ∀ s ∈ ss, valid s.align.val
  /-- Sections without memory come last. -/
  front : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → loaded s
  /-- No section is both writable and executable. The reference refuses them too. -/
  split : ∀ s ∈ ss, loaded s → SectionLoads.writable (grouped s) = true → s.flags &&& 4#u64 = 0#u64
  zeros : ∀ s ∈ ss, loaded s → LoadPlace.zero s = true → SectionLoads.writable (grouped s) = true
  /-- `.tbss` comes before `.bss`. -/
  threads : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → LoadPlace.zero s = true →
    LoadPlace.overlay s = false → LoadPlace.overlay t = false

/-- Neighbors with bytes in the file and the same permissions share a LOAD. -/
def Runs (after : List Out.Section) (a : BaldStage.Addresses) : Prop :=
  ∀ (i j : Nat) o o', i ≤ j → after[i]? = some o → after[j]? = some o' → 0 < o.size.val → 0 < o'.size.val →
    (∀ k, i ≤ k → k ≤ j → ∃ x, after[k]? = some x ∧ x.flags.val.testBit 1 ∧ x.sh_type.val ≠ 8 ∧
      BaldStage.access x.flags.val = BaldStage.access o.flags.val) →
    ∃ h ∈ a.loads, BaldStage.Carries o h ∧ BaldStage.Carries o' h

/-- What stage 85 says about output sections and segments, for sections in
their final order. `.tbss` has no memory of its own. -/
structure Laid (before after : List Out.Section) (a : BaldStage.Addresses) (start : Nat) : Prop where
  same : after.length = before.length ∧ ∀ (k : Nat) o o', before[k]? = some o → after[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val ∧ o'.align = o.align
  aligned : ∀ o ∈ after, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) →
    o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47
  carried : ∀ o ∈ after, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) → 0 < o.size.val →
    ∃ h ∈ a.loads, BaldStage.Carries o h
  /-- The alignment of a LOAD covers its sections. Only the LOAD of the headers can start at a base that allows less. -/
  wide : ∀ o ∈ after, o.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) → 0 < o.size.val →
    ∃ g ∈ a.segments, BaldStage.Carries o (a.program g) ∧ valid o.align.val ∧ (o.align.val ≤ g.align.val ∨ g.offset.val = 0 ∧ g.vaddr.val ≠ 0)
  apart : after.Pairwise fun o o' => o'.flags.val.testBit 1 → ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) →
    ¬(o'.flags.val.testBit 10 ∧ o'.sh_type.val = 8) → o.addr.val + o.size.val ≤ o'.addr.val
  files : ∀ o ∈ after, o.flags.val.testBit 1 → o.sh_type.val ≠ 8 → 0 < o.size.val →
    start ≤ o.offset.val ∧ o.offset.val + o.size.val ≤ a.finish
  runs : Runs after a
  separate : after.Pairwise fun o o' => o'.flags.val.testBit 1 → o.sh_type.val ≠ 8 → o'.sh_type.val ≠ 8 →
    o.offset.val + o.size.val ≤ o'.offset.val
  sound : ∀ h ∈ a.loads, BaldStage.Sound h
  /-- The header writer chooses the file offset of a LOAD without file bytes. -/
  extent : ∀ h ∈ a.loads, h.segment.filesz ≠ 0 → h.segment.offset + h.segment.filesz ≤ a.finish
  order : a.loads.Pairwise LinkReference.NextLoad
  pages : a.loads.Pairwise fun h k => Mir.up (h.segment.vaddr + h.segment.memsz) a.page ≤ k.segment.vaddr

/-- The section takes memory in the image. `.tbss` does not. -/
def Lives (o : Out.Section) : Prop := o.flags.val.testBit 1 ∧ ¬(o.flags.val.testBit 10 ∧ o.sh_type.val = 8) ∧ 0 < o.size.val

/-- If the RELRO range has a start, it is the address of the first section that RELRO protects. -/
def Starts (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits)
    (ss ss' : List Step.Section) (c c' : bald_layout_builtin_step.plain.Cursor) : Prop :=
  c.relro_start = none → ∀ x, c'.relro_start = some x → ∃ (k : Nat) (s s' : Step.Section), ss[k]? = some s ∧ ss'[k]? = some s' ∧ Lives (staged s') ∧
    x = s'.addr ∧ LoadPlace.Guarded rules (T s) ∧ ∀ (j : Nat) (t : Step.Section), j < k → ss[j]? = some t → loaded t → ¬LoadBody.shielded rules T t

/-- What RELRO protects lies in one LOAD: from the first section that it protects, at least in part, to a later one with memory, all sections have
the same permissions, and none with bytes in the file comes behind zero-filled memory. -/
def Sealed (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (ss : List Step.Section) : Prop :=
  ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → LoadPlace.Guarded rules (T s) → LoadBody.shielded rules T t →
    ∀ k, i ≤ k → k ≤ j → ∃ x, ss[k]? = some x ∧ BaldStage.access x.flags.val = BaldStage.access s.flags.val ∧
      (SectionLoads.zeroTail (grouped x) = true → ∀ y, k < j → ss[k+1]? = some y → SectionLoads.zeroTail (grouped y) = true)

/-- The RELRO range from `x` to `stop` lies in one of the LOADs. It starts with a section there. -/
def Lodged (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (ss ss' : List Step.Section)
    (segs : List Out.Segment) (x stop : Nat) : Prop :=
  ∃ g ∈ segs, ∃ (i : Nat) (s s' : Step.Section), ss[i]? = some s ∧ ss'[i]? = some s' ∧ LoadPlace.Guarded rules (T s) ∧ Lives (staged s') ∧ s'.addr.val = x ∧
    g.flags.val = BaldStage.access s'.flags.val ∧ g.vaddr.val ≤ x ∧ x < g.vaddr.val + g.memsz.val ∧ stop ≤ g.vaddr.val + g.memsz.val

/-- The RELRO range covers all that it should, ends on a page before the first section that stays writable, and lies in one LOAD. -/
def Protects (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (order : Slice LoadBody.Id)
    (ss ss' : List Step.Section) (c c' : bald_layout_builtin_step.plain.Cursor) (segs : List Out.Segment) : Prop :=
  c.relro_start = none → RelroRange.OneRun rules T order ss (fun k => ∃ s, ss[k]? = some s ∧ loaded s) → Sealed rules T ss →
    RelroRange.Ranged rules T ss ss' (fun k => ∃ s, ss'[k]? = some s ∧ loaded s) false c' ∧
      ∀ x, c'.relro_start = some x → Lodged rules T ss ss' segs x.val (Mir.up c'.relro_end.val rules.pages.relro.val)

/-- Only the section that GNU ld pads changes its size. -/
def Padded (rules : bald_layout_builtin_step.plain.Rules) (order : Slice LoadBody.Id) (ss ss' : List Step.Section) : Prop :=
  ∀ (i : Nat) (s s' : Step.Section), ss[i]? = some s → ss'[i]? = some s' → ¬LoadBody.grows rules order i → s'.size = s.size

/-- Where each LOAD ends: with the headers, or with a section, and then at the end of its page if RELRO protects it.
That section can be empty or `.tbss`. Then this says only that no section with contents and the same permissions follows directly. -/
def Ends (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits)
    (ss ss' : List Step.Section) (a : BaldStage.Addresses) : Prop :=
  ∀ h ∈ a.loads, h.segment.memsz ≠ 0 →
    (h.flags = 4 ∧ ∀ o ∈ ss', Lives (staged o) → h.segment.vaddr + h.segment.memsz ≤ o.addr.val) ∨
    ∃ (k : Nat) (s s' : Step.Section), ss[k]? = some s ∧ ss'[k]? = some s' ∧ loaded s' ∧
      (∀ (j : Nat) t, k < j → ss'[j]? = some t → Lives (staged t) → h.segment.vaddr + h.segment.memsz ≤ t.addr.val) ∧
      (∀ t, ss'[k + 1]? = some t → loaded t → t.sh_type.val ≠ 8 → SectionLoads.zeroTail (grouped s') = false →
        BaldStage.access t.flags.val ≠ BaldStage.access s'.flags.val) ∧
      (Lives (staged s') → BaldStage.Carries (staged s') h ∧ h.segment.vaddr + h.segment.memsz =
        if (rules.relro && (T s).relro) = true then Mir.up (LoadBody.fin s') rules.pages.relro.val else LoadBody.fin s')

/-- A segment with the file offset that the layout gave it. -/
def direct (s : Out.Segment) : LinkReference.Program :=
  ⟨⟨1,s.offset.val,s.vaddr.val,s.filesz.val,s.memsz.val⟩,s.flags.val,s.align.val,s.paddr.val⟩

/-! ## Permissions -/

theorem allocated_bit (s : Step.Section) : loaded s ↔ s.flags.val.testBit 1 = true := by
  unfold loaded SectionLoads.allocated
  rw [SectionStep.flag (grouped s).flags 2#u64 1 rfl]
  rfl

theorem overlay_bits (s : Step.Section) :
    LoadPlace.overlay s = false ↔ ¬(s.flags.val.testBit 10 = true ∧ s.sh_type.val = 8) := by
  have e : (s.sh_type = 8#u32) ↔ s.sh_type.val = 8 := by rw [UScalar.eq_equiv]; rfl
  simp [LoadPlace.overlay,LoadPlace.zero,e]

theorem zero_bits (s : Step.Section) : LoadPlace.zero s = true ↔ s.sh_type.val = 8 := by
  have e : (s.sh_type = 8#u32) ↔ s.sh_type.val = 8 := by rw [UScalar.eq_equiv]; rfl
  simp [LoadPlace.zero,e]

theorem perm_access (s : Seg.Section) : (SectionLoads.perm s).val = BaldStage.access s.flags.val := by
  have w : (s.flags &&& 1#u64 != 0#u64) = (s.flags.val &&& 1 == 1) := by
    rw [SectionStep.flag s.flags 1#u64 0 rfl,Nat.testBit_zero,Nat.and_one_is_mod]; rfl
  have x : (s.flags &&& 4#u64 != 0#u64) = (s.flags.val &&& 4 == 4) := by
    rw [SectionStep.flag s.flags 4#u64 2 rfl,show 4 = 2^2 from rfl,Nat.and_two_pow]
    cases s.flags.val.testBit 2 <;> rfl
  unfold SectionLoads.perm SectionLoads.writable BaldStage.access
  rw [w,x]
  cases s.flags.val &&& 1 == 1 <;> cases s.flags.val &&& 4 == 4 <;> decide

theorem perm_plain {ss : List Step.Section} (u : Usual ss) {s : Step.Section} (mem : s ∈ ss) (l : loaded s)
    (w : SectionLoads.writable (grouped s) = true) : SectionLoads.perm (grouped s) = 6#u32 := by
  have x : ((grouped s).flags &&& 4#u64 != 0#u64) = false := by
    have := u.split s mem l w
    simp [grouped,this]
  unfold SectionLoads.perm
  rw [w,x]
  rfl

/-- Every section of a LOAD needs exactly the permissions of the LOAD. -/
theorem flags_exact {ss : List Step.Section} (u : Usual ss) {r : bald_layout_segments.Grouping} (ro : r.rosegment = true)
    {g : Seg.Segment} (l : LoadGroups.Load r (ss.map grouped) g) {j : Nat} {x : Seg.Section}
    (h : LoadGroups.Holds (ss.map grouped) g j x) : SectionLoads.perm x = g.flags := by
  have fills : ∀ x ∈ ss.map grouped, SectionLoads.allocated x = true → SectionLoads.zeroFill x = true →
      SectionLoads.writable x = true := by
    intro x mem a z
    obtain ⟨s,here,rfl⟩ := List.mem_map.mp mem
    exact u.zeros s here a z
  have plain {j x} (h : LoadGroups.Holds (ss.map grouped) g j x) (w : LoadGroups.writes g.flags) :
      SectionLoads.perm x = 6#u32 := by
    obtain ⟨s,here,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h.2.2.1)
    exact perm_plain u here h.2.2.2 ((l.apart fills _ _ h).mp w)
  by_cases w : LoadGroups.writes g.flags
  · rw [plain h w]
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Bool.eq_iff_iff,l.flags b]
    constructor
    · exact fun on => ⟨j,x,h,by rw [plain h w]; exact on⟩
    · rintro ⟨k,y,at_,on⟩
      rw [plain at_ w] at on
      exact on
  · exact l.separate ro w j x h

/-- Zero-filled memory is the end of its LOAD. -/
theorem tail_zero {ss : List Step.Section} (u : Usual ss) {r : bald_layout_segments.Grouping} {g : Seg.Segment}
    (l : LoadGroups.Load r (ss.map grouped) g) {i : Nat} {s : Step.Section} (low : g.first.val ≤ i) (at_ : ss[i]? = some s)
    (z : LoadPlace.zero s = true) (o : LoadPlace.overlay s = false) :
    ∀ n t, i + n ≤ g.last.val → ss[i + n]? = some t → LoadPlace.zero t = true ∧ LoadPlace.overlay t = false := by
  have held {k t} (a : g.first.val ≤ k) (b : k ≤ g.last.val) (f : ss[k]? = some t) :
      LoadGroups.Holds (ss.map grouped) g k (grouped t) := by
    refine ⟨a,b,by simp [f],?_⟩
    obtain ⟨e,h⟩ := l.ends
    obtain ⟨e',f',is⟩ : ∃ e', ss[g.last.val]? = some e' ∧ grouped e' = e := by simpa using h.2.2.1
    have alive : loaded e' := by unfold loaded; rw [is]; exact h.2.2.2
    by_cases eq : k = g.last.val
    · subst eq
      obtain rfl := Option.some.inj (f.symm.trans f')
      exact alive
    · exact u.front k g.last.val t e' (by omega) f f' alive
  intro n
  induction n with
  | zero =>
    intro t _ f
    obtain rfl := Option.some.inj (at_.symm.trans f)
    exact ⟨z,o⟩
  | succ n ih =>
    intro t le f
    have lt : i + n < ss.length := by have := (List.getElem?_eq_some_iff.mp f).1; omega
    obtain ⟨x,fx⟩ : ∃ x, ss[i + n]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨zx,ox⟩ := ih x (by omega) fx
    have hx := held (by omega) (by omega) fx
    have ht := held (by omega) le f
    have tail : SectionLoads.zeroTail (grouped x) = true := by
      have free : ¬ x.flags.val.testBit 10 = true := by
        intro b; rw [LoadPlace.overlay,b,zx] at ox; cases ox
      unfold SectionLoads.zeroTail SectionLoads.threadLocal
      rw [SectionStep.flag (grouped x).flags 1024#u64 10 rfl]
      have a : SectionLoads.zeroFill (grouped x) = true := zx
      have b : (grouped x).flags.val.testBit 10 = false := Bool.eq_false_iff.mpr free
      rw [a,b]; rfl
    exact ⟨l.filed _ _ _ _ hx ht (by omega) (fun k _ _ no => by omega) tail,
      u.threads _ _ x t (by omega) fx f ht.2.2.2 zx ox⟩

/-! ## From one form to the other -/

theorem up_le {x y p : Nat} (small : 4096 ∣ p) (pos : 0 < p) (h : Mir.up x p ≤ y) : LinkReference.up x ≤ y := by
  obtain ⟨a,b,-⟩ := aligned x p pos
  have d := Nat.dvd_trans small (Nat.dvd_of_mod_eq_zero b)
  unfold LinkReference.up
  omega

theorem power {a : Nat} (h : valid a) : a &&& (a - 1) = 0 := by
  have e := eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1
  rw [e,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]

theorem carries {ss ss' : List Step.Section} (u : Usual ss) {r : bald_layout_segments.Grouping} (ro : r.rosegment = true)
    {rules : bald_layout_builtin_step.plain.Rules} {g : Seg.Segment} {g' : Step.Segment}
    (l : LoadGroups.Load r (ss.map grouped) g) (m : LoadLayout.Mapped rules ss' (opened g) g')
    (kinds : ∀ (k : Nat) (t : Step.Section), ss'[k]? = some t → ∃ s : Step.Section, ss[k]? = some s ∧ t.flags = s.flags ∧ t.sh_type = s.sh_type)
    {k : Nat} {t : Step.Section} (low : g.first.val ≤ k) (high : k ≤ g.last.val) (at_ : ss'[k]? = some t) (alive : loaded t)
    (own : LoadPlace.overlay t = false) : BaldStage.Carries (staged t) (direct (final (closed g'))) := by
  obtain ⟨s,f,fl,ty⟩ := kinds k t at_
  have alive' : loaded s := by rw [allocated_bit] at alive ⊢; rw [← fl]; exact alive
  have held : LoadGroups.Holds (ss.map grouped) g k (grouped s) := ⟨low,high,by simp [f],alive'⟩
  have fg : g'.flags = g.flags := by rw [m.same]; rfl
  have perm := flags_exact u ro l held
  have mem := m.memory k t low high at_ own
  have zt : LoadPlace.zero t = LoadPlace.zero s := by unfold LoadPlace.zero; rw [ty]
  have ot : LoadPlace.overlay t = LoadPlace.overlay s := by unfold LoadPlace.overlay; rw [fl,zt]
  refine ⟨?_,mem.1,fun no => ?_,fun z => ?_⟩
  · show g'.flags.val = BaldStage.access t.flags.val
    rw [fg,← perm,perm_access,fl]; rfl
  · have := m.stored k t low high at_ (by
      cases h : LoadPlace.zero t
      · rfl
      · exact absurd ((zero_bits t).mp h) no)
    exact this
  · have z := (zero_bits t).mpr z
    refine ⟨m.filled k t low high at_ z own fun j q lt le fq => ?_,mem.2,.inl ?_⟩
    · obtain ⟨s₂,f₂,-,ty₂⟩ := kinds j q fq
      have := (tail_zero u l low f (zt ▸ z) (ot ▸ own) (j - k) s₂ (by
        have : j ≤ g.last.val := le
        omega) (by rw [show k + (j - k) = j by omega]; exact f₂)).1
      unfold LoadPlace.zero at this ⊢; rw [ty₂]; exact this
    · show g'.flags.val = 6
      rw [fg,← perm,perm_plain u (List.mem_of_getElem? f) alive' (u.zeros s (List.mem_of_getElem? f) alive' (zt ▸ z))]
      rfl

theorem sound {ss : List Step.Section} {rules : bald_layout_builtin_step.plain.Rules} (small : 4096 ∣ rules.pages.load.val) {g g' : Step.Segment} (m : LoadLayout.Mapped rules ss g g')
    (flags : g.flags.val = 4 ∨ g.flags.val = 5 ∨ g.flags.val = 6) (low : g'.vaddr.val + g'.memsz.val < 2^47) :
    BaldStage.Sound (direct (final (closed g'))) := by
  have pos := valid_pos m.align.1
  refine ⟨m.room,low,?_,?_,power m.align.1,?_,?_⟩
  · exact LoadStart.coarser small m.page
  · show g'.flags.val = 4 ∨ g'.flags.val = 5 ∨ g'.flags.val = 6
    rw [m.same]; exact flags
  · show g'.offset.val % max 1 g'.align.val = g'.vaddr.val % max 1 g'.align.val
    rw [show max 1 g'.align.val = g'.align.val by omega]
    exact m.align.2
  · show g'.paddr.val = g'.vaddr.val
    rw [m.same]

/-! ## The program headers -/

/-- The alignment in the headers is a page that the placement keeps. -/
structure Paged (a : BaldStage.Addresses) (load : Nat) : Prop where
  small : 4096 ∣ a.page
  divides : a.page ∣ load
  valid : valid a.page

theorem two {n : Nat} (h : valid n) : ∃ k, n = 2 ^ k := ⟨_,eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1⟩

/-- The stated alignment is a power of two that both the page and the alignment of the segment divide. -/
theorem step {a : BaldStage.Addresses} {load : Nat} (p : Paged a load) (s : Out.Segment) (h : s.align.val = 0 ∨ valid s.align.val) :
    (∃ k, a.step s = 2 ^ k) ∧ a.page ∣ a.step s ∧ (a.step s = a.page ∨ a.step s = s.align.val) := by
  obtain ⟨i,page⟩ := two p.valid
  have large : 4096 ≤ a.page := Nat.le_of_dvd (page ▸ Nat.two_pow_pos i) p.small
  by_cases c : s.filesz.val = 0 ∧ ¬max a.page s.align.val ∣ s.vaddr.val
  · have e : a.step s = a.page := by unfold BaldStage.Addresses.step; rw [ite_eq_right (by omega),ite_eq_left c]
    rw [e]
    exact ⟨⟨i,page⟩,dvd_rfl,.inl rfl⟩
  have e : a.step s = max a.page s.align.val := by unfold BaldStage.Addresses.step; rw [ite_eq_right (by omega),ite_eq_right c]
  rw [e]
  rcases h with z | v
  · rw [z,Nat.max_zero]; exact ⟨⟨i,page⟩,dvd_rfl,.inl rfl⟩
  obtain ⟨j,own⟩ := two v
  rcases Nat.le_total i j with le | le
  · have := Nat.pow_le_pow_right (n := 2) (by decide) le
    rw [page,own,Nat.max_eq_right this]
    exact ⟨⟨j,rfl⟩,Nat.pow_dvd_pow 2 le,.inr rfl⟩
  · have := Nat.pow_le_pow_right (n := 2) (by decide) le
    rw [page,own,Nat.max_eq_left this]
    exact ⟨⟨i,rfl⟩,dvd_rfl,.inl rfl⟩

/-- No LOAD shares a page with an earlier one. So one without file bytes
has the lowest offset that fits its address. -/
theorem alone {a : BaldStage.Addresses} {load : Nat} (p : Paged a load) (pos : 0 < load) {s : Out.Segment} (e : s.filesz.val = 0)
    (clear : ∀ t ∈ a.segments, t.vaddr.val < s.vaddr.val → Mir.up (t.vaddr.val + t.filesz.val) load ≤ s.vaddr.val) :
    a.start s = s.vaddr.val % a.step s := by
  unfold BaldStage.Addresses.start
  rw [ite_eq_right (by omega),List.filter_eq_nil_iff.mpr]
  · rfl
  intro t mem h
  obtain ⟨-,before,over⟩ := of_decide_eq_true h
  have le := clear t mem before
  obtain ⟨low,b,-⟩ := aligned (t.vaddr.val + t.filesz.val) load pos
  obtain ⟨n,is⟩ := Nat.dvd_trans p.divides (Nat.dvd_of_mod_eq_zero b)
  have : 0 < a.page := by obtain ⟨i,page⟩ := two p.valid; rw [page]; exact Nat.two_pow_pos i
  rw [is] at le low
  have : n ≤ s.vaddr.val / a.page := (Nat.le_div_iff_mul_le this).mpr (by rw [Nat.mul_comm]; exact le)
  have := Nat.mul_le_mul_right a.page this
  rw [Nat.mul_comm n] at this
  omega

/-- One that starts on a page has the first page of the file. -/
theorem first_page {a : BaldStage.Addresses} {load : Nat} (p : Paged a load) (pos : 0 < load) {s : Out.Segment} (e : s.filesz.val = 0)
    (on : a.page ∣ s.vaddr.val)
    (clear : ∀ t ∈ a.segments, t.vaddr.val < s.vaddr.val → Mir.up (t.vaddr.val + t.filesz.val) load ≤ s.vaddr.val) : a.start s = 0 := by
  rw [alone p pos e clear]
  apply Nat.mod_eq_zero_of_dvd
  unfold BaldStage.Addresses.step
  have large := Nat.le_of_dvd (by obtain ⟨i,page⟩ := two p.valid; rw [page]; exact Nat.two_pow_pos i) p.small
  rw [ite_eq_right (by omega)]
  split
  · exact on
  · rename_i c
    by_contra n
    exact c ⟨e,n⟩

theorem kept_start {a : BaldStage.Addresses} {s : Out.Segment} (h : s.filesz.val ≠ 0) : a.start s = s.offset.val := by
  unfold BaldStage.Addresses.start
  rw [ite_eq_left h]

theorem carries_header (a : BaldStage.Addresses) {o : Out.Section} {s : Out.Segment} (c : BaldStage.Carries o (direct s))
    (live : 0 < o.size.val) : BaldStage.Carries o (a.program s) := by
  refine ⟨c.flags,c.start,fun no => ?_,c.zero⟩
  obtain ⟨x,y⟩ := c.stored no
  have low := c.start
  have : s.filesz.val ≠ 0 := by
    intro z
    have x : o.addr.val + o.size.val ≤ s.vaddr.val + s.filesz.val := x
    have low : s.vaddr.val ≤ o.addr.val := low
    omega
  refine ⟨x,?_⟩
  show o.offset.val = a.start s + (o.addr.val - s.vaddr.val)
  rw [kept_start this]
  exact y

theorem sound_header {a : BaldStage.Addresses} {load : Nat} (p : Paged a load) (pos : 0 < load) {s : Out.Segment}
    (c : BaldStage.Sound (direct s)) (own : s.align.val = 0 ∨ valid s.align.val) (page : s.offset.val % load = s.vaddr.val % load)
    (clear : ∀ t ∈ a.segments, t.vaddr.val < s.vaddr.val → Mir.up (t.vaddr.val + t.filesz.val) load ≤ s.vaddr.val) :
    BaldStage.Sound (a.program s) := by
  obtain ⟨⟨k,two_⟩,div,which⟩ := step p s own
  have pos' : 0 < a.step s := two_ ▸ Nat.two_pow_pos k
  have fits : a.start s % a.step s = s.vaddr.val % a.step s := by
    by_cases e : s.filesz.val = 0
    · rw [alone p pos e clear,Nat.mod_mod]
    rw [kept_start e]
    rcases which with w | w
    · rw [w]
      exact LoadStart.coarser p.divides page
    · have := c.align
      rw [w] at pos' ⊢
      have m : max 1 s.align.val = s.align.val := by omega
      simpa only [direct,m] using this
  refine ⟨c.room,c.low,LoadStart.coarser (Nat.dvd_trans p.small div) fits,c.flags,?_,?_,c.physical⟩
  · show a.step s &&& (a.step s - 1) = 0
    rw [two_,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  · show a.start s % max 1 (a.step s) = s.vaddr.val % max 1 (a.step s)
    rw [show max 1 (a.step s) = a.step s by omega]
    exact fits

theorem access_kind {f : Nat} (h : ¬(f &&& 1 = 1 ∧ f &&& 4 = 4)) :
    BaldStage.access f = 4 ∨ BaldStage.access f = 5 ∨ BaldStage.access f = 6 := by
  unfold BaldStage.access
  by_cases a : f &&& 1 = 1 <;> by_cases b : f &&& 4 = 4 <;> simp_all

theorem reached (l : List Seg.Segment) : ∀ n, n ≤ l.foldl LoadCounts.reach n ∧
    ∀ g ∈ l, g.filesz.val ≠ 0 → UScalar.val (ty := .U64) g.offset + g.filesz.val ≤ l.foldl LoadCounts.reach n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro n
    have one : n ≤ LoadCounts.reach n a ∧ (a.filesz.val ≠ 0 → UScalar.val (ty := .U64) a.offset + a.filesz.val ≤ LoadCounts.reach n a) := by
      unfold LoadCounts.reach
      split
      · exact ⟨le_rfl,fun no => absurd (by assumption) no⟩
      · exact ⟨le_max_left _ _,fun _ => le_max_right _ _⟩
    obtain ⟨low,each⟩ := ih (LoadCounts.reach n a)
    refine ⟨le_trans one.1 low,fun g mem live => ?_⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · exact le_trans (one.2 live) low
    · exact each g mem live

theorem ordered {outsecs : Slice Step.Section} {order : Slice LoadBody.Id} {ss : List Step.Section}
    (o : LoadBody.Ordered outsecs order ss) : SectionLoads.Ordered (over grouped outsecs) order (ss.map grouped) := by
  have := congrArg (List.map (Option.map grouped)) o.row
  simpa [SectionLoads.Ordered,over,LoadBody.number,Function.comp_def] using this

/-! ## The headers -/

/-- The LOADs before those of the sections: one for the headers if no section shares it. -/
def Lead (rules : bald_layout_builtin_step.plain.Rules) (base size : Std.U64) (l : List Seg.Segment) : Prop :=
  if rules.apart then ∃ h, bald_layout_builtin_step.plain.header_load base size = ok h ∧ l = [closed h] else l = []

theorem header (base size : Std.U64) : bald_layout_builtin_step.plain.header_load base size = ok
    { flags := 4#u32, first := 1#usize, last := 0#usize, vaddr := base, paddr := base, offset := 0#u64,
      filesz := size, memsz := size, align := 0#u64 } := by
  have four : bald_layout_builtin_step.bald_elf_types.PF_R = ok 4#u32 := by
    simp (disch := decide) only [bald_layout_builtin_step.bald_elf_types.PF_R,Straight.shl]
    rfl
  simp only [bald_layout_builtin_step.plain.header_load,four,bind_ok]

/-! ## The whole layout -/

/-- What a layout says about RELRO and about how far the sections go. `n` is the number of LOADs, and the addresses go
from `low` to `top`. -/
structure Near (rules : bald_layout_builtin_step.plain.Rules) (T : Step.Section → bald_layout_builtin_step.plain.Traits) (order : Slice LoadBody.Id)
    (ss ss' : List Step.Section) (n low top : Nat) : Prop where
  shield : LoadBody.Shielded rules T ss ss' (fun k => ∃ s, ss'[k]? = some s ∧ loaded s) top false
  reach : top ≤ low + n * (rules.pages.load.val + rules.pages.relro.val) + LoadBody.spent rules T order ss 0 ss.length
  below : ∀ s ∈ ss', loaded s → LoadPlace.overlay s = false → low ≤ s.addr.val ∧ LoadBody.fin s ≤ top
  /-- `.tbss` can pass the end of memory. -/
  hangs : ∀ h, LoadBody.Hung rules order ss (fun _ => True) h → ∀ s ∈ ss', loaded s → LoadPlace.overlay s = true →
    low ≤ s.addr.val ∧ LoadBody.fin s ≤ top + LoadBody.upTo h ss.length
  /-- Every section has its alignment, `.tbss` too. -/
  level : ∀ s ∈ ss', loaded s → s.addr.val % s.align.val = 0
  ahead : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → loaded s → loaded t → LoadPlace.overlay s = false → LoadPlace.overlay t = false →
    LoadBody.fin s ≤ t.addr.val
  /-- In a run of thread-local sections with the same permissions, a `.tbss` section comes behind the others: they come before the first
  `.tbss` section, or are one too. -/
  threads : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t →
    (∀ k, i ≤ k → k ≤ j → ∃ x, ss'[k]? = some x ∧ loaded x ∧ SectionLoads.threadLocal (grouped x) = true ∧
      BaldStage.access x.flags.val = BaldStage.access s.flags.val) →
    LoadPlace.overlay t = true → (LoadPlace.overlay s = true ∨ ∀ k u, k < i → ss'[k]? = some u → LoadPlace.overlay u = false) →
    LoadBody.fin s ≤ t.addr.val
  names : ∀ (i : Nat) s s', ss[i]? = some s → ss'[i]? = some s' → s'.name = s.name

/-- The first `size` bytes of the file, the headers, are in a LOAD, if there is any. What starts with the file lies at `base` or below. -/
def Fronted (base size : Nat) (segs : List Seg.Segment) : Prop := segs ≠ [] →
  (∃ g ∈ segs, UScalar.val (ty := .U64) g.offset = 0 ∧ size ≤ g.filesz.val) ∧
    (0 < size → ∀ g ∈ segs, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val ≤ base)

/-- A default layout: group the sections into LOADs, give them addresses and
leave out empty LOADs. The headers can have a LOAD of their own. If this succeeds below 2^47, stage 85 holds for its
output sections and program headers. -/
theorem layout {F : Type} (inst : core.ops.function.Fn F Step.Section bald_layout_builtin_step.plain.Traits) (f : F)
    (T : Step.Section → bald_layout_builtin_step.plain.Traits) (tests : LoadBody.Tests inst f T)
    (outsecs : Slice Step.Section) (order : Slice LoadBody.Id) (ss : List Step.Section) (o : LoadBody.Ordered outsecs order ss)
    (u : Usual ss) (r : bald_layout_segments.Grouping) (ins : r.inserted = false) (ro : r.rosegment = true)
    (rules : bald_layout_builtin_step.plain.Rules) (fit : LoadPlace.Fit rules) (small : 4096 ∣ rules.pages.load.val)
    (base headers : Std.U64) (c : bald_layout_builtin_step.plain.Cursor)
    (heads : LoadLayout.Headers rules base c) (some_ : ss ≠ []) :
    ∃ v res outs' segs' c', bald_layout_segments.default_segments (over grouped outsecs) order r = ok v ∧
      bald_layout_builtin_step.plain.layout inst outsecs order (over opened (alloc.vec.Vec.deref v)) base c rules f =
        ok (res,outs',segs',c') ∧
      (res = .Ok () → c'.address.val < 2^47 → ∀ (w : alloc.vec.Vec Seg.Segment) lead,
        Lead rules base c.offset lead → w.val = lead ++ segs'.val.map closed →
        ∃ v₂ finish ss', bald_layout_segments.omit_empty_loads w (over grouped outs') order c'.offset headers = ok (v₂,finish) ∧
          (headers.val ≤ c.offset.val → Fronted base.val c.offset.val v₂.val) ∧ LoadBody.Ordered outs' order ss' ∧ LoadBody.Others order outsecs outs' ∧ Starts rules T ss ss' c c' ∧ Protects rules T order ss ss' c c' (v₂.val.map final) ∧ Padded rules order ss ss' ∧ Near rules T order ss ss' v.val.length c.address.val c'.address.val ∧
          ∀ a : BaldStage.Addresses, a.segments = v₂.val.map final → a.finish = finish.val → Paged a rules.pages.load.val →
            Laid (ss.map staged) (ss'.map staged) a c.offset.val ∧ Ends rules T ss ss' a ∧
              (rules.separate = .Loadable → ∀ h ∈ a.loads, h.segment.offset + h.segment.filesz ≤ a.finish) ∧
              ∀ h ∈ a.loads, base.val ≤ h.segment.vaddr ∧ h.segment.vaddr + h.segment.memsz ≤ c'.address.val) := by
  obtain ⟨v,run₁,loads⟩ := LoadGroups.grouped r (over grouped outsecs) order (ss.map grouped) (ordered o) ins
  have list : (over opened (alloc.vec.Vec.deref v)).val = v.val.map opened := by
    simp [over,alloc.vec.Vec.deref]
  have inside : ∀ g ∈ v.val, g.first.val ≤ g.last.val ∧ g.last.val < ss.length := by
    intro g mem
    obtain ⟨l,lt⟩ := loads.each g mem
    obtain ⟨x,h⟩ := l.starts
    exact ⟨h.2.1,by simpa using lt⟩
  obtain ⟨res,outs',segs',c',run₂,spec⟩ := LoadLayout.laid inst f T tests outsecs order ss o rules fit u.aligns
    (over opened (alloc.vec.Vec.deref v)) (by
      rw [list]; intro g mem
      obtain ⟨g₀,mem₀,rfl⟩ := List.mem_map.mp mem
      exact inside g₀ mem₀) (by
      rw [list]; exact List.pairwise_map.mpr (loads.order.imp fun h => h)) base c (fun _ => heads)
  refine ⟨v,res,outs',segs',c',run₁,run₂,fun fine low w lead leads is => ?_⟩
  obtain ⟨ss',o',others,L,first_at⟩ := spec fine
  rw [list] at L
  have spread := L.spread
  have len : ss'.length = ss.length := spread.length
  -- What placement keeps of each section.
  have kinds (k : Nat) (t : Step.Section) (f : ss'[k]? = some t) : ∃ s : Step.Section, ss[k]? = some s ∧ t.flags = s.flags ∧
      t.sh_type = s.sh_type ∧ s.size.val ≤ t.size.val ∧ t.align = s.align := by
    by_cases h : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length k
    · obtain ⟨s,f₀,m,-⟩ := spread.back h f
      exact ⟨s,f₀,by rw [m.same],by rw [m.same],m.size.1,by rw [m.same]⟩
    · rw [spread.rest k h] at f
      exact ⟨t,f,rfl,rfl,le_rfl,rfl⟩
  have alive {k : Nat} {s t : Step.Section} (f : ss[k]? = some s) (f' : ss'[k]? = some t) : loaded t ↔ loaded s := by
    obtain ⟨s₀,f₀,fl,-⟩ := kinds k t f'
    obtain rfl := Option.some.inj (f.symm.trans f₀)
    rw [allocated_bit,allocated_bit,fl]
  -- The LOAD of each section, before and after placement.
  have home {k : Nat} {t : Step.Section} (f' : ss'[k]? = some t) (l : loaded t) : ∃ (n : Nat) (g : Seg.Segment) (g' : Step.Segment), v.val[n]? = some g ∧
      segs'.val[n]? = some g' ∧ g.first.val ≤ k ∧ k ≤ g.last.val := by
    obtain ⟨s,f₀,-⟩ := kinds k t f'
    have in_ := (List.getElem?_eq_some_iff.mp f₀).1
    obtain ⟨g,mem,a,b⟩ := loads.every k (grouped s) (by simpa using in_) (by simp [f₀]) ((alive f₀ f').mp l)
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    have lt : n < segs'.val.length := by
      rw [L.length,List.length_map]; exact (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨n,g,_,at_,List.getElem?_eq_getElem lt,a,b⟩
  have covered {k : Nat} {t : Step.Section} (f' : ss'[k]? = some t) (l : loaded t) :
      LoadLayout.Covered (v.val.map opened) (v.val.map opened).length k := by
    obtain ⟨n,g,-,at_,-,a,b⟩ := home f' l
    exact ⟨n,opened g,by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp at_).1,by simp [at_],a,Nat.lt_succ_of_le b⟩
  have origin {n : Nat} {g' : Step.Segment} (f : segs'.val[n]? = some g') : ∃ g : Seg.Segment, v.val[n]? = some g ∧ g ∈ v.val ∧
      LoadLayout.Mapped rules ss' (opened g) g' ∧ g'.vaddr.val + g'.memsz.val ≤ c'.address.val ∧
      g'.offset.val + g'.filesz.val ≤ c'.offset.val := by
    have lt : n < v.val.length := by
      have := (List.getElem?_eq_some_iff.mp f).1
      rw [L.length,List.length_map] at this; exact this
    have at_ := List.getElem?_eq_getElem lt
    exact ⟨_,at_,List.getElem_mem lt,L.mapped n _ g' (by rw [List.length_map]; exact lt) (by simp [at_]) f⟩
  have front {x : Seg.Segment} (mem : x ∈ lead) : rules.apart = true ∧ lead = [x] ∧
      x = { flags := 4#u32, first := 1#usize, last := 0#usize, vaddr := base, paddr := base, offset := 0#u64,
            filesz := c.offset, memsz := c.offset, align := 0#u64 } := by
    unfold Lead at leads
    split at leads
    · rename_i own
      obtain ⟨h,run,rfl⟩ := leads
      rw [header] at run
      simp only [Result.ok.injEq] at run
      subst run
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨own,rfl,rfl⟩
    · subst leads; cases mem
  -- Leaving out empty LOADs.
  obtain ⟨v₂,finish,run₃,left_,ends⟩ := LoadCounts.pruned w (over grouped outs') order (ss'.map grouped) c'.offset headers (ordered o')
    (by
      rw [is]; intro x mem
      rcases List.mem_append.mp mem with mem|mem
      · rw [(front mem).2.2,List.length_map,len]
        exact List.length_pos_iff.mpr some_
      obtain ⟨g',mem',rfl⟩ := List.mem_map.mp mem
      obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem'
      obtain ⟨g,-,mg,m,-⟩ := origin f
      have := (inside g mg).2
      show g'.last.val < _
      rw [m.same,List.length_map,len]; exact this)
    (by
      rw [is]; intro x mem
      rcases List.mem_append.mp mem with mem|mem
      · rw [(front mem).2.2]
        simp only [UScalar.ofNatCore_val_eq,Nat.zero_add]
        exact c.offset.hBounds |> fun h => by rw [Std.U64.max_eq]; have : c.offset.val < 2^64 := (by simpa using h); omega
      obtain ⟨g',mem',rfl⟩ := List.mem_map.mp mem
      obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem'
      obtain ⟨g,-,-,-,-,q⟩ := origin f
      show g'.offset.val + g'.filesz.val ≤ _
      have := c'.offset.hBounds
      rw [Std.U64.max_eq]
      have : c'.offset.val < 2^64 := by simpa using this
      omega)
  -- The last section of a LOAD has memory, so those before it have too.
  have owned {k : Nat} (h : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length k) : ∃ s, ss[k]? = some s ∧ loaded s := by
    obtain ⟨n,g,-,at_,-,hi⟩ := h
    obtain ⟨g₀,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    obtain ⟨x,-,-,there,live⟩ := (loads.each g₀ mem).1.ends
    obtain ⟨z,q,rfl⟩ : ∃ z, ss[g₀.last.val]? = some z ∧ grouped z = x := by simpa using there
    have hi : k < g₀.last.val + 1 := hi
    obtain ⟨s,f₀⟩ : ∃ s, ss[k]? = some s := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp q).1; omega)⟩
    refine ⟨s,f₀,?_⟩
    by_cases e : k = g₀.last.val
    · subst e
      obtain rfl := Option.some.inj (q.symm.trans f₀)
      exact live
    · exact u.front k _ s z (by omega) f₀ q live
  have starts_ : Starts rules T ss ss' c c' := by
    intro none_ x is
    obtain ⟨_,began⟩ := L.starts
    obtain ⟨t,⟨k,s₀,⟨n,g,lt,at_,lo,hi⟩,q₀,f,guard,none_⟩,⟨own,size⟩,e⟩ := began.fresh none_ x is
    refine ⟨k,s₀,t,q₀,f,⟨(allocated_bit t).mp ?_,(overlay_bits t).mp own,size⟩,e,guard,fun j u lt h l => ?_⟩
    rotate_left
    · refine none_ j u ?_ lt h
      obtain ⟨u',h'⟩ : ∃ u', ss'[j]? = some u' :=
        ⟨_,List.getElem?_eq_getElem (by rw [len]; exact (List.getElem?_eq_some_iff.mp h).1)⟩
      exact covered h' ((alive h h').mpr l)
    obtain ⟨s,f₀,l⟩ := owned ⟨n,g,lt,at_,lo,hi⟩
    exact (alive f₀ f).mpr l
  have apart_ (sealed : Sealed rules T ss) : LoadLayout.OneLoad rules T (v.val.map opened) ss := fun m n g h i j s t lt gm hn wi wj f f' guard mark => by
      -- Otherwise both sections would be in one LOAD.
      have back {n : Nat} {g : Step.Segment} (f : (v.val.map opened)[n]? = some g) : ∃ x, v.val[n]? = some x ∧ g = opened x := by
        rw [List.getElem?_map,Option.map_eq_some_iff] at f
        obtain ⟨x,p,q⟩ := f
        exact ⟨x,p,q.symm⟩
      have later {p q : Nat} {x y : Seg.Segment} (lt : p < q) (f : v.val[p]? = some x) (f' : v.val[q]? = some y) : x.last.val < y.first.val := by
        obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp f
        obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp f'
        exact List.pairwise_iff_getElem.mp loads.order p q a b lt
      have size := (List.getElem?_eq_some_iff.mp hn).1
      obtain ⟨t₀,q₀,l⟩ := owned ⟨n,h,size,hn,wj⟩
      obtain rfl := Option.some.inj (f'.symm.trans q₀)
      obtain ⟨g₀,gv,rfl⟩ := back gm
      obtain ⟨h₀,hv,rfl⟩ := back hn
      have between := later lt gv hv
      have wi : g₀.first.val ≤ i ∧ i < g₀.last.val + 1 := wi
      have wj : h₀.first.val ≤ j ∧ j < h₀.last.val + 1 := wj
      have run_ := sealed i j s t (by omega) f f' l guard mark
      obtain ⟨e,me,a',b'⟩ := loads.joined (p := SectionLoads.perm (grouped s)) (show i ≤ j by omega)
        (by have := (List.getElem?_eq_some_iff.mp f').1; simpa using this) fun k a' b' => by
          obtain ⟨x,q,same,-⟩ := run_ k a' b'
          refine ⟨grouped x,by simp [q],?_,?_⟩
          · by_cases z : k = j
            · subst z; obtain rfl := Option.some.inj (q.symm.trans f'); exact l
            · exact u.front k j x t (by omega) q f' l
          · apply UScalar.eq_of_val_eq
            rw [perm_access,perm_access]; exact same
        (fun k x y a' b' p q z => by
          obtain ⟨x',p',-,tail⟩ := run_ k a' (by omega)
          obtain ⟨y',q',rfl⟩ : ∃ y', ss[k+1]? = some y' ∧ grouped y' = y := by simpa using q
          obtain rfl : grouped x' = x := by simpa [p'] using p
          exact tail z y' b' q')
      obtain ⟨p,ae⟩ := List.mem_iff_getElem?.mp me
      rcases Nat.lt_trichotomy p m with w'|w'|w'
      · have := later w' ae gv; omega
      · subst w'
        obtain rfl := Option.some.inj (gv.symm.trans ae)
        omega
      · have := later w' gv ae; omega
  have ranged (none_ : c.relro_start = none) (one : RelroRange.OneRun rules T order ss (fun k => ∃ s, ss[k]? = some s ∧ loaded s)) (sealed : Sealed rules T ss) :
      RelroRange.Ranged rules T ss ss' (fun k => ∃ s, ss'[k]? = some s ∧ loaded s) false c' := by
    have r := L.range none_ (one.mono fun i h => owned h) (apart_ sealed)
    exact ⟨r.ending,fun i s s' h f f' => r.covers i s s' (h.elim fun _ p => covered p.1 p.2) f f',
      fun i s s' a h f f' => r.leaves i s s' a (h.elim fun _ p => covered p.1 p.2) f f',r.low⟩
  have padded : Padded rules order ss ss' := fun k s s' f f' no => by
    by_cases h : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length k
    · obtain ⟨s₀,f₀,m,-⟩ := spread.back h f'
      obtain rfl := Option.some.inj (f.symm.trans f₀)
      exact m.size.2 no
    · rw [spread.rest k h,f] at f'
      rw [Option.some.inj f']
  have near : Near rules T order ss ss' v.val.length c.address.val c'.address.val := by
    have in_ {k : Nat} (h : ∃ s, ss'[k]? = some s ∧ loaded s) : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length k :=
      h.elim fun _ h => covered h.1 h.2
    refine ⟨⟨fun e i s s' p => L.shield.shut e i s s' (in_ p),fun i j s s' t t' p q => L.shield.pages i j s s' t t' (in_ p) (in_ q)⟩,?_,fun s mem l own => ?_,fun h all_ s mem l own => ?_,fun s mem l => ?_,
      fun i j s t lt f f' l l' o o' => (spread.ahead i j s t (covered f l) (covered f' l') lt f f').1 o o',fun i j s t lt f f' all_ own first_ => ?_,fun i s s' f f' => ?_⟩
    rotate_right
    · by_cases h : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length i
      · obtain ⟨s₀,f₀,m,-⟩ := spread.back h f'
        obtain rfl := Option.some.inj (f.symm.trans f₀)
        rw [m.same]
      · rw [spread.rest i h,f] at f'
        rw [Option.some.inj f']
    · have := L.reach ss.length fun k g _ f => by
        obtain ⟨g₀,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? f)
        exact (inside g₀ mem).2
      rwa [List.length_map] at this
    · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨-,-,-,at_,-⟩ := spread.back (covered f l) f
      exact at_ own
    · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
      exact L.hangs h (fun i s _ => all_ i s trivial) ss.length (fun k g _ f => by
        obtain ⟨g₀,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? f)
        exact (inside g₀ mem).2) k s (covered f l) f own
    · obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨s₀,-,m,-⟩ := spread.back (covered f l) f
      rw [m.kinds.2.2]; exact m.«at».1
    · obtain ⟨g,mem,a',b'⟩ := loads.run (p := SectionLoads.perm (grouped s)) (Nat.le_of_lt lt)
        (by have := (List.getElem?_eq_some_iff.mp f').1; rw [List.length_map,← len]; exact this) fun k a' b' => by
          obtain ⟨x,q,l,local_,same⟩ := all_ k a' b'
          obtain ⟨s₀,q₀,fl,-⟩ := kinds k x q
          refine ⟨grouped s₀,by simp [q₀],(alive q₀ q).mp l,?_,?_⟩
          · apply UScalar.eq_of_val_eq
            rw [perm_access,perm_access]
            show BaldStage.access s₀.flags.val = BaldStage.access s.flags.val
            rw [← fl]; exact same
          · have : SectionLoads.threadLocal (grouped s₀) = true := by
              rw [← local_]; unfold SectionLoads.threadLocal grouped; simp only [fl]
            unfold SectionLoads.zeroTail
            rw [this]; simp
      obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
      exact L.strand n (opened g) (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp at_).1) (by simp [at_]) i j s t
        ⟨a',by show i < g.last.val + 1; omega⟩ ⟨by show g.first.val ≤ j; omega,Nat.lt_succ_of_le b'⟩ lt f f' own (first_.imp id fun h k u _ lt g => h k u lt g)
  have wide := valid_pos fit.load
  have kept {x : Seg.Segment} (mem : x ∈ v₂.val) : x ∈ lead ∨ ∃ (n : Nat) (g' : Step.Segment), segs'.val[n]? = some g' ∧ x = closed g' := by
    rw [left_,is] at mem
    rcases List.mem_append.mp (List.mem_filter.mp mem).1 with mem|mem
    · exact .inl mem
    right
    obtain ⟨g',mem',rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem'
    exact ⟨n,g',f,rfl⟩
  have reach {x : Seg.Segment} (mem : x ∈ v₂.val) (live : x.filesz.val ≠ 0) :
      UScalar.val (ty := .U64) x.offset + x.filesz.val ≤ finish.val := by
    rw [ends,← left_]
    refine le_min ?_ ((reached v₂.val headers.val).2 _ mem live)
    rcases kept mem with h|⟨n,g',f,rfl⟩
    · rw [(front h).2.2]
      have := L.later.2
      simp only [UScalar.ofNatCore_val_eq,Nat.zero_add]
      exact this
    · obtain ⟨-,-,-,-,-,q⟩ := origin f
      exact q
  -- The LOAD of a section that has bytes stays.
  have stays_in {k n : Nat} {t : Step.Section} {g : Seg.Segment} {g' : Step.Segment} (f' : ss'[k]? = some t) (l : loaded t)
      (own : LoadPlace.overlay t = false) (size : 0 < t.size.val) (at_ : v.val[n]? = some g) (f : segs'.val[n]? = some g')
      (a : g.first.val ≤ k) (b : k ≤ g.last.val) :
      closed g' ∈ v₂.val ∧ BaldStage.Carries (staged t) (direct (final (closed g'))) := by
    obtain ⟨g₀,at₀,mem,m,-⟩ := origin f
    obtain rfl := Option.some.inj (at_.symm.trans at₀)
    refine ⟨?_,carries u ro (loads.each g mem).1 m (fun k t f => ?_) a b f' l own⟩
    · rw [left_,is]
      refine List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? f)),?_⟩
      unfold LoadCounts.kept
      rw [Bool.or_eq_true]
      right
      rw [LoadCounts.maps_iff]
      refine ⟨k,grouped t,?_,?_,by simp [f'],?_⟩
      · show g'.first.val ≤ k
        rw [m.same]; exact a
      · show k ≤ g'.last.val
        rw [m.same]; exact b
      · unfold SectionLoads.owns SectionLoads.threadLocal
        rw [SectionStep.flag (grouped t).flags 1024#u64 10 rfl]
        have z : SectionLoads.zeroFill (grouped t) = LoadPlace.zero t := rfl
        have s : (grouped t).size != 0#u64 := by
          rw [bne_iff_ne]; intro e
          have : t.size.val = 0 := congrArg UScalar.val e
          omega
        rw [z,s,Bool.and_comm (LoadPlace.zero t)]
        have : ((grouped t).flags.val.testBit 10 && LoadPlace.zero t) = false := own
        rw [this]; rfl
    · obtain ⟨s,q,e,e',-⟩ := kinds k t f
      exact ⟨s,q,e,e'⟩
  have stays {k : Nat} {t : Step.Section} (f' : ss'[k]? = some t) (l : loaded t) (own : LoadPlace.overlay t = false)
      (size : 0 < t.size.val) : ∃ g', closed g' ∈ v₂.val ∧ BaldStage.Carries (staged t) (direct (final (closed g'))) := by
    obtain ⟨n,g,g',at_,f,a,b⟩ := home f' l
    exact ⟨g',stays_in f' l own size at_ f a b⟩
  -- LOADs share neither pages nor bytes of the file.
  have clear : v₂.val.Pairwise fun x y => Mir.up (x.vaddr.val + x.memsz.val) rules.pages.load.val ≤ y.vaddr.val ∧
      UScalar.val (ty := .U64) x.offset + x.filesz.val ≤ UScalar.val (ty := .U64) y.offset := by
    rw [left_,is]
    refine List.Pairwise.filter _ (List.pairwise_append.mpr ⟨?_,?_,?_⟩)
    · unfold Lead at leads
      split at leads
      · obtain ⟨h,-,rfl⟩ := leads; exact List.pairwise_singleton _ _
      · subst leads; exact .nil
    · rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j a b lt
      exact L.order i j _ _ lt (by rw [← L.length]; exact b) (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)
    · intro x hx y hy
      obtain ⟨g',mem',rfl⟩ := List.mem_map.mp hy
      obtain ⟨n,f⟩ := List.mem_iff_getElem?.mp mem'
      obtain ⟨own,-,e⟩ := front hx
      obtain ⟨p,q⟩ := L.heads own n g' (by rw [← L.length]; exact (List.getElem?_eq_some_iff.mp f).1) f
      have line := heads.line.2
      rw [e]
      refine ⟨le_trans (LoadPlace.up_mono wide ?_) p,?_⟩
      · show base.val + c.offset.val ≤ c.address.val
        omega
      · show 0 + c.offset.val ≤ g'.offset.val
        omega
  have lodged (none_ : c.relro_start = none) (one : RelroRange.OneRun rules T order ss (fun k => ∃ s, ss[k]? = some s ∧ loaded s)) (sealed : Sealed rules T ss)
      (x : Std.U64) (at_ : c'.relro_start = some x) : Lodged rules T ss ss' (v₂.val.map final) x.val (Mir.up c'.relro_end.val rules.pages.relro.val) := by
    obtain ⟨k,g,g',i,s,s',lt,f,f',p,q,q',live,e,guard,far⟩ := L.home none_ (one.mono fun i h => owned h) (apart_ sealed) x at_
    obtain ⟨s₁,q₁,l⟩ := owned ⟨k,g,lt,f,p⟩
    have l' : loaded s' := (alive q₁ q').mpr l
    obtain ⟨g₀,f₀,rfl⟩ : ∃ g₀, v.val[k]? = some g₀ ∧ opened g₀ = g := by simpa using f
    have lo : g₀.first.val ≤ i := p.1
    have hi : i ≤ g₀.last.val := Nat.le_of_lt_succ p.2
    obtain ⟨there,carries_⟩ := stays_in q' l' live.1 live.2 f₀ f' lo hi
    obtain ⟨g₁,f₁,-,m,-⟩ := origin f'
    obtain rfl := Option.some.inj (f₀.symm.trans f₁)
    have in_ := m.memory i s' lo hi q' live.1
    have size := live.2
    unfold LoadBody.fin at in_
    exact ⟨_,List.mem_map_of_mem there,i,s,s',q,q',guard,⟨(allocated_bit s').mp l',(overlay_bits s').mp live.1,live.2⟩,e,carries_.flags,
      by rw [← e]; exact in_.1,by rw [← e]; show s'.addr.val < g'.vaddr.val + g'.memsz.val; omega,far⟩
  have fronted (le : headers.val ≤ c.offset.val) : Fronted base.val c.offset.val v₂.val := by
    intro some_
    have pick {g : Seg.Segment} (mem : g ∈ w.val) (z : g.offset.val = 0) (big : c.offset.val ≤ g.filesz.val) (at_ : g.vaddr.val = base.val) :
        (∃ g ∈ v₂.val, UScalar.val (ty := .U64) g.offset = 0 ∧ c.offset.val ≤ g.filesz.val) ∧
          (0 < c.offset.val → ∀ g ∈ v₂.val, UScalar.val (ty := .U64) g.offset = 0 → g.vaddr.val ≤ base.val) := by
      suffices here : g ∈ v₂.val by
        refine ⟨⟨g,here,z,big⟩,fun some_ h mh zh => ?_⟩
        obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp here
        obtain ⟨y,hy,rfl⟩ := List.mem_iff_getElem.mp mh
        rcases Nat.lt_trichotomy x y with o|rfl|o
        · have := (List.pairwise_iff_getElem.mp clear x y hx hy o).2
          omega
        · omega
        · have := (List.pairwise_iff_getElem.mp clear y x hy hx o).1
          have := (aligned (v₂.val[y].vaddr.val + v₂.val[y].memsz.val) _ wide).1
          omega
      rw [left_]
      refine List.mem_filter.mpr ⟨mem,?_⟩
      unfold LoadCounts.kept
      have a : g.offset = 0#u64 := UScalar.eq_of_val_eq z
      have b : g.filesz ≥ headers := by show headers.val ≤ g.filesz.val; omega
      simp [a,b]
    by_cases own : rules.apart = true
    · unfold Lead at leads
      rw [ite_eq_left own] at leads
      obtain ⟨h,run,rfl⟩ := leads
      rw [header] at run
      simp only [Result.ok.injEq] at run
      subst run
      exact pick (by rw [is]; exact List.mem_append_left _ (List.mem_singleton.mpr rfl)) rfl (Nat.le_refl _) rfl
    have own : rules.apart = false := by simpa using own
    cases e : segs'.val with
    | nil =>
      exfalso
      refine some_ (left_.trans ?_)
      unfold Lead at leads
      rw [own] at leads
      have leads : lead = [] := by simpa using leads
      rw [is,e,leads]; rfl
    | cons g₀ rest =>
      have number : segs'.val.length = (v.val.map opened).length := L.length
      obtain ⟨at_,z,big⟩ := first_at own g₀ (by simp [e]) (by rw [list,← number,e]; simp)
      exact pick (g := closed g₀) (by rw [is,e]; exact List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self)) z big (congrArg UScalar.val at_)
  refine ⟨v₂,finish,ss',run₃,fronted,o',others,starts_,fun a b d => ⟨ranged a b d,lodged a b d⟩,padded,near,fun a segs top paged => ?_⟩
  have before {x : Seg.Segment} (mem : x ∈ v₂.val) (t : Out.Segment) (at_ : t ∈ a.segments)
      (lt : t.vaddr.val < (final x).vaddr.val) :
      Mir.up (t.vaddr.val + t.filesz.val) rules.pages.load.val ≤ (final x).vaddr.val := by
    rw [segs] at at_
    obtain ⟨y,there,rfl⟩ := List.mem_map.mp at_
    have room : y.filesz.val ≤ y.memsz.val := by
      rcases kept there with h | ⟨n,g',f,rfl⟩
      · rw [(front h).2.2]
      · exact (origin f).choose_spec.2.2.1.room
    have lt : y.vaddr.val < x.vaddr.val := lt
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp there
    rcases Nat.lt_trichotomy i j with o | rfl | o
    · have := (List.pairwise_iff_getElem.mp clear i j hi hj o).1
      have := (aligned (v₂.val[i].vaddr.val + v₂.val[i].memsz.val) _ wide).1
      omega
    · omega
    · refine le_trans (LoadPlace.up_mono wide ?_) (List.pairwise_iff_getElem.mp clear j i hj hi o).1
      show v₂.val[j].vaddr.val + v₂.val[j].filesz.val ≤ _
      omega
  have parts {x : Out.Section} (mem : x ∈ ss'.map staged) : ∃ (k : Nat) (t : Step.Section), ss'[k]? = some t ∧ x = staged t := by
    obtain ⟨t,mem',rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,f⟩ := List.mem_iff_getElem?.mp mem'
    exact ⟨k,t,f,rfl⟩
  have both {i j : Nat} {s t : Step.Section} (lt : i < j) (f : ss'[i]? = some s) (q : ss'[j]? = some t) (l : loaded t) :
      LoadLayout.Covered (v.val.map opened) (v.val.map opened).length i ∧
        LoadLayout.Covered (v.val.map opened) (v.val.map opened).length j := by
    obtain ⟨s₀,f₀,-⟩ := kinds i s f
    obtain ⟨t₀,q₀,-⟩ := kinds j t q
    exact ⟨covered f ((alive f₀ f).mpr (u.front i j s₀ t₀ lt f₀ q₀ ((alive q₀ q).mp l))),covered q l⟩
  have pairs (R : Out.Section → Out.Section → Prop)
      (h : ∀ (i j : Nat) s t, i < j → ss'[i]? = some s → ss'[j]? = some t → R (staged s) (staged t)) :
      (ss'.map staged).Pairwise R := by
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    exact fun i j a b lt => h i j _ _ lt (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)
  refine ⟨⟨⟨by simp [len],?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fun h mem big => ?_,fun sep h mem => ?_,fun h mem => ?_⟩
  rotate_right
  · obtain ⟨h,seg,rfl⟩ := List.mem_map.mp mem
    replace seg : h ∈ v₂.val.map final := segs ▸ seg
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp seg
    show base.val ≤ x.vaddr.val ∧ x.vaddr.val + x.memsz.val ≤ c'.address.val
    have line := heads.line
    rcases kept here with lead_|⟨n,g',f,rfl⟩
    · have := L.later.1
      rw [(front lead_).2.2]
      exact ⟨le_rfl,by show base.val + c.offset.val ≤ _; omega⟩
    obtain ⟨g,at_,-,-,high,-⟩ := origin f
    refine ⟨?_,high⟩
    show base.val ≤ g'.vaddr.val
    have in_ := (List.getElem?_eq_some_iff.mp f).1
    have number : segs'.val.length = (v.val.map opened).length := L.length
    have page := fun x => (aligned x _ wide).1
    by_cases own : rules.apart = true
    · have := (L.heads own n g' (by omega) f).1
      have := page c.address.val
      omega
    have own : rules.apart = false := by simpa using own
    obtain ⟨g₀,f₀⟩ : ∃ g₀, segs'.val[0]? = some g₀ := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have first_ := (first_at own g₀ (by simpa using f₀) (by rw [list]; omega)).1
    by_cases z : n = 0
    · subst z
      obtain rfl := Option.some.inj (f.symm.trans f₀)
      rw [first_]
    · have := (L.order 0 n g₀ g' (by omega) (by omega) f₀ f).1
      have := page (g₀.vaddr.val + g₀.memsz.val)
      rw [first_] at *
      omega
  rotate_right 2
  · obtain ⟨h,seg,rfl⟩ := List.mem_map.mp mem
    replace seg : h ∈ v₂.val.map final := segs ▸ seg
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp seg
    rcases kept here with lead_|⟨n,g',f,rfl⟩
    · refine .inl ⟨by rw [(front lead_).2.2]; rfl,fun t mem live => ?_⟩
      obtain ⟨k,q⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨-,-,-,at_,-⟩ := spread.back (covered q ((allocated_bit t).mpr live.1)) q
      have := (at_ ((overlay_bits t).mpr live.2.1)).1
      have line := heads.line.2
      rw [(front lead_).2.2]
      show base.val + c.offset.val ≤ t.addr.val
      omega
    obtain ⟨g,at_,mg,m,-,-⟩ := origin f
    have low_ := (inside g mg).1
    have high_ := (inside g mg).2
    have lt : n < v.val.length := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y,-,-,there,own⟩ := (loads.each g mg).1.ends
    obtain ⟨s,q,rfl⟩ : ∃ s, ss[g.last.val]? = some s ∧ grouped s = y := by simpa using there
    obtain ⟨s',q'⟩ : ∃ s', ss'[g.last.val]? = some s' := ⟨_,List.getElem?_eq_getElem (by rw [len]; exact high_)⟩
    have l' : loaded s' := (alive q q').mpr own
    refine .inr ⟨g.last.val,s,s',q,q',l',fun j t lt' p live => ?_,fun t p l no tail same => ?_,fun live => ⟨?_,?_⟩⟩
    · -- A later section is in a later LOAD.
      obtain ⟨i,e,e',ae,fe,a',b'⟩ := home p ((allocated_bit t).mpr live.1)
      have after_ : n < i := by
        by_contra no
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt no) with w'|w'
        · have := List.pairwise_iff_getElem.mp loads.order i n (List.getElem?_eq_some_iff.mp ae).1 lt w'
          rw [(List.getElem?_eq_some_iff.mp ae).2,(List.getElem?_eq_some_iff.mp at_).2] at this
          omega
        · subst w'
          obtain rfl := Option.some.inj (at_.symm.trans ae)
          omega
      have far := (L.order n i g' e' after_ (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp ae).1) f fe).1
      obtain ⟨g₀,at₀,-,m',-⟩ := origin fe
      obtain rfl := Option.some.inj (ae.symm.trans at₀)
      have first_ := (m'.memory j t a' b' p ((overlay_bits t).mpr live.2.1)).1
      show g'.vaddr.val + g'.memsz.val ≤ t.addr.val
      exact le_trans (le_trans (aligned _ _ wide).1 far) first_
    · -- Otherwise the next section would be in this LOAD.
      obtain ⟨s₁,q₁,fl₁,ty₁,-⟩ := kinds _ t p
      obtain ⟨s₀,q₀,fl₀,ty₀,-⟩ := kinds _ s' q'
      obtain rfl := Option.some.inj (q.symm.trans q₀)
      have zt : LoadPlace.zero s₁ = false := Bool.eq_false_iff.mpr fun h => no (by rw [ty₁]; exact (zero_bits s₁).mp h)
      obtain ⟨e,me,a',b'⟩ := loads.run (p := SectionLoads.perm (grouped s)) (Nat.le_succ g.last.val)
        (by have := (List.getElem?_eq_some_iff.mp q₁).1; simpa using this) fun k a' b' => by
          by_cases w' : k = g.last.val
          · subst w'
            refine ⟨grouped s,by simp [q],own,rfl,?_⟩
            have : SectionLoads.zeroTail (grouped s) = SectionLoads.zeroTail (grouped s') := by
              unfold SectionLoads.zeroTail SectionLoads.zeroFill SectionLoads.threadLocal grouped
              simp only [fl₀,ty₀]
            rw [this]; exact tail
          · obtain rfl : k = g.last.val + 1 := by omega
            refine ⟨grouped s₁,by simp [q₁],(alive q₁ p).mp l,?_,?_⟩
            · apply UScalar.eq_of_val_eq
              rw [perm_access,perm_access]
              show BaldStage.access s₁.flags.val = BaldStage.access s.flags.val
              rw [← fl₁,← fl₀]; exact same
            · unfold SectionLoads.zeroTail
              rw [show SectionLoads.zeroFill (grouped s₁) = false from zt]; rfl
      obtain ⟨i,ae⟩ := List.mem_iff_getElem?.mp me
      have li := (List.getElem?_eq_some_iff.mp ae).1
      have ei := (List.getElem?_eq_some_iff.mp ae).2
      have en := (List.getElem?_eq_some_iff.mp at_).2
      have fe := (inside e me).1
      rcases Nat.lt_trichotomy i n with w'|w'|w'
      · have := List.pairwise_iff_getElem.mp loads.order i n li lt w'
        rw [ei,en] at this
        omega
      · subst w'
        obtain rfl := Option.some.inj (at_.symm.trans ae)
        omega
      · have := List.pairwise_iff_getElem.mp loads.order n i lt li w'
        rw [ei,en] at this
        omega
    · have := (stays_in q' l' ((overlay_bits s').mpr live.2.1) live.2.2 at_ f low_ le_rfl).2
      exact carries_header a this live.2.2
    · exact L.tight n _ g' s s' (by rw [List.length_map]; exact lt) (by simp [at_]; rfl) f low_ q q' ⟨(overlay_bits s').mpr live.2.1,live.2.2⟩
  · obtain ⟨h,seg,rfl⟩ := List.mem_map.mp mem
    replace seg : h ∈ v₂.val.map final := segs ▸ seg
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp seg
    by_cases live : (final x).filesz.val = 0
    swap
    · show a.start (final x) + (final x).filesz.val ≤ a.finish
      rw [kept_start live,top]
      exact reach here live
    have s : (final x).vaddr.val % rules.pages.load.val = 0 := by
      rcases kept here with h|⟨n,g',f,rfl⟩
      · rw [(front h).2.2]
        exact heads.page
      · obtain ⟨g,-,-,m,-,-⟩ := origin f
        exact m.whole sep
    show a.start (final x) + (final x).filesz.val ≤ a.finish
    rw [first_page paged wide live (Nat.dvd_trans paged.divides (Nat.dvd_of_mod_eq_zero s)) (before here),live]
    exact Nat.zero_le _
  · intro k x x' f f'
    obtain ⟨t,q,rfl⟩ : ∃ t, ss'[k]? = some t ∧ staged t = x' := by simpa using f'
    obtain ⟨s,q₀,a,b,d,e⟩ := kinds k t q
    have : x = staged s := by simpa [q₀] using f.symm
    subst this
    exact ⟨a,b,d,e⟩
  · intro x mem l own
    obtain ⟨k,t,f,rfl⟩ := parts mem
    have l := (allocated_bit t).mpr l
    have own := (overlay_bits t).mpr own
    obtain ⟨s,f₀,m,at_,-⟩ := spread.back (covered f l) f
    have pos := valid_pos (u.aligns s (List.mem_of_getElem? f₀))
    have fin_ := (at_ own).2
    refine ⟨?_,lt_of_le_of_lt fin_ low⟩
    show t.addr.val % max 1 t.align.val = 0
    rw [m.kinds.2.2,show max 1 s.align.val = s.align.val by omega]
    exact m.at.1
  · intro x mem l own size
    obtain ⟨k,t,f,rfl⟩ := parts mem
    obtain ⟨g',x,b⟩ := stays f ((allocated_bit t).mpr l) ((overlay_bits t).mpr own) size
    exact ⟨_,List.mem_map_of_mem (segs ▸ List.mem_map_of_mem x),carries_header a b size⟩
  · intro x mem l own size
    obtain ⟨k,t,f,rfl⟩ := parts mem
    have l := (allocated_bit t).mpr l
    obtain ⟨n,g,g',at_,f',lo,hi⟩ := home f l
    obtain ⟨x,b⟩ := stays_in f l ((overlay_bits t).mpr own) size at_ f' lo hi
    obtain ⟨g₀,at₀,-,m,-⟩ := origin f'
    obtain rfl := Option.some.inj (at_.symm.trans at₀)
    exact ⟨_,segs ▸ List.mem_map_of_mem x,carries_header a b size,by
      obtain ⟨s,q,-,-,-,e⟩ := kinds k t f
      show valid t.align.val
      rw [e]; exact u.aligns s (List.mem_of_getElem? q),m.wide k t lo hi f⟩
  · refine pairs _ fun i j s t lt f q l a b => ?_
    obtain ⟨x,y⟩ := both lt f q ((allocated_bit t).mpr l)
    exact (spread.ahead i j s t x y lt f q).1 ((overlay_bits s).mpr a) ((overlay_bits t).mpr b)
  · intro x mem l no size
    obtain ⟨k,t,f,rfl⟩ := parts mem
    have l := (allocated_bit t).mpr l
    have z : LoadPlace.zero t = false := Bool.eq_false_iff.mpr fun h => no ((zero_bits t).mp h)
    obtain ⟨-,-,-,-,at_⟩ := spread.back (covered f l) f
    obtain ⟨g',held,b⟩ := stays f l (by simp [LoadPlace.overlay,z]) size
    have start : g'.vaddr.val ≤ t.addr.val := b.start
    obtain ⟨e₁,e₂⟩ : t.addr.val + t.size.val ≤ g'.vaddr.val + g'.filesz.val ∧
        t.offset.val = g'.offset.val + (t.addr.val - g'.vaddr.val) := b.stored no
    have size : 0 < t.size.val := size
    have top' : g'.offset.val + g'.filesz.val ≤ finish.val := reach held (by show g'.filesz.val ≠ 0; omega)
    refine ⟨(at_ z).1,?_⟩
    show t.offset.val + t.size.val ≤ a.finish
    rw [top]
    omega
  · intro i j x x' le f f' size size' each
    have named {k : Nat} {y : Out.Section} (h : (ss'.map staged)[k]? = some y) : ∃ t, ss'[k]? = some t ∧ staged t = y := by simpa using h
    obtain ⟨t,q,rfl⟩ := named f
    obtain ⟨t',q',rfl⟩ := named f'
    obtain ⟨s,q₀,fl,-⟩ := kinds i t q
    have in_ := (List.getElem?_eq_some_iff.mp q').1
    -- What one of them has.
    have one {k : Nat} (lo : i ≤ k) (hi : k ≤ j) : ∃ y s', ss'[k]? = some y ∧ ss[k]? = some s' ∧ loaded y ∧ loaded s' ∧
        LoadPlace.overlay y = false ∧ LoadPlace.zero s' = false ∧ SectionLoads.perm (grouped s') = SectionLoads.perm (grouped s) := by
      obtain ⟨z,at_,l,no,same⟩ := each k lo hi
      obtain ⟨y,e,rfl⟩ := named at_
      obtain ⟨s',e',fl',ty',-⟩ := kinds k y e
      have l := (allocated_bit y).mpr l
      have z : LoadPlace.zero y = false := Bool.eq_false_iff.mpr fun h => no ((zero_bits y).mp h)
      refine ⟨y,s',e,e',l,(alive e' e).mp l,by simp [LoadPlace.overlay,z],by unfold LoadPlace.zero at z ⊢; rw [← ty']; exact z,?_⟩
      apply UScalar.eq_of_val_eq
      rw [perm_access,perm_access]
      show BaldStage.access s'.flags.val = BaldStage.access s.flags.val
      rw [← fl',← fl]; exact same
    obtain ⟨g,mem,lo,hi⟩ := loads.run (p := SectionLoads.perm (grouped s)) le (by simpa [len] using in_) fun k a b => by
      obtain ⟨-,s',-,e',-,l,-,z,p⟩ := one a b
      exact ⟨grouped s',by simp [e'],l,p,by unfold SectionLoads.zeroTail; rw [show SectionLoads.zeroFill (grouped s') = false from z]; rfl⟩
    obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mem
    have lt : n < segs'.val.length := by
      rw [L.length,List.length_map]; exact (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨y,-,e,-,l,-,own,-⟩ := one (Nat.le_refl i) le
    obtain rfl := Option.some.inj (q.symm.trans e)
    obtain ⟨y',-,e',-,l',-,own',-⟩ := one le (Nat.le_refl j)
    obtain rfl := Option.some.inj (q'.symm.trans e')
    obtain ⟨there,b⟩ := stays_in q l own size at_ (List.getElem?_eq_getElem lt) lo (Nat.le_trans le hi)
    obtain ⟨-,b'⟩ := stays_in q' l' own' size' at_ (List.getElem?_eq_getElem lt) (Nat.le_trans lo le) hi
    exact ⟨_,List.mem_map_of_mem (segs ▸ List.mem_map_of_mem there),carries_header a b size,carries_header a b' size'⟩
  · refine pairs _ fun i j s t lt f q l a b => ?_
    obtain ⟨x,y⟩ := both lt f q ((allocated_bit t).mpr l)
    have none_ {s : Step.Section} (h : s.sh_type.val ≠ 8) : LoadPlace.zero s = false :=
      Bool.eq_false_iff.mpr fun z => h ((zero_bits s).mp z)
    exact (spread.ahead i j s t x y lt f q).2 (none_ a) (none_ b)
  · intro h mem
    obtain ⟨h,seg,rfl⟩ := List.mem_map.mp mem
    replace seg : h ∈ v₂.val.map final := segs ▸ seg
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp seg
    have whole := Nat.dvd_of_mod_eq_zero heads.page
    suffices s : BaldStage.Sound (direct (final x)) ∧ ((final x).align.val = 0 ∨ valid (final x).align.val) ∧
        (final x).offset.val % rules.pages.load.val = (final x).vaddr.val % rules.pages.load.val from
      sound_header paged wide s.1 s.2.1 s.2.2 (before here)
    rcases kept here with h|⟨n,g',f,rfl⟩
    · have line := heads.line
      have later := L.later.1
      have whole : base.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans small (Nat.dvd_of_mod_eq_zero heads.page))
      rw [(front h).2.2]
      refine ⟨⟨le_rfl,?_,?_,.inl rfl,by simp [direct,final],?_,rfl⟩,.inl rfl,by
        show 0 % rules.pages.load.val = base.val % rules.pages.load.val
        rw [heads.page,Nat.zero_mod]⟩
      · show base.val + c.offset.val < 2^47
        omega
      · show 0 % 4096 = base.val % 4096
        omega
      · show 0 % 1 = base.val % 1
        omega
    obtain ⟨g,-,mg,m,p,-⟩ := origin f
    refine ⟨sound small m ?_ (lt_of_le_of_lt p low),.inr m.align.1,m.page⟩
    obtain ⟨x,hx⟩ := (loads.each g mg).1.starts
    show g.flags.val = 4 ∨ g.flags.val = 5 ∨ g.flags.val = 6
    rw [← flags_exact u ro (loads.each g mg).1 hx,perm_access]
    obtain ⟨s,here,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx.2.2.1)
    apply access_kind
    rintro ⟨a,b⟩
    have w : SectionLoads.writable (grouped s) = true := by
      unfold SectionLoads.writable
      rw [SectionStep.flag (grouped s).flags 1#u64 0 rfl,Nat.testBit_zero]
      rw [Nat.and_one_is_mod] at a
      simpa using a
    have := congrArg UScalar.val (u.split s here hx.2.2.2 w)
    have : s.flags.val &&& 4 = 0 := by simpa using this
    have b : s.flags.val &&& 4 = 4 := b
    omega
  · intro h mem live
    obtain ⟨h,seg,rfl⟩ := List.mem_map.mp mem
    replace seg : h ∈ v₂.val.map final := segs ▸ seg
    obtain ⟨x,here,rfl⟩ := List.mem_map.mp seg
    show a.start (final x) + (final x).filesz.val ≤ a.finish
    rw [kept_start live,top]
    exact reach here live
  · unfold BaldStage.Addresses.loads
    rw [segs,List.map_map]
    refine List.pairwise_map.mpr (clear.imp_of_mem fun {x y} hx hy h _ _ => ⟨.inl (up_le small wide h.1),?_⟩)
    unfold Relr.Mapping.SeparateFiles
    by_cases ex : (final x).filesz.val = 0
    · exact .inr (.inl ex)
    by_cases ey : (final y).filesz.val = 0
    · exact .inr (.inr ey)
    refine .inl (.inl ?_)
    show a.start (final x) + (final x).filesz.val ≤ a.start (final y)
    rw [kept_start ex,kept_start ey]
    exact h.2
  · unfold BaldStage.Addresses.loads
    rw [segs,List.map_map]
    refine List.pairwise_map.mpr (clear.imp fun {x y} h => ?_)
    have up := aligned (x.vaddr.val + x.memsz.val) rules.pages.load.val wide
    exact le_trans ((aligned _ a.page (valid_pos paged.valid)).2.2 _ up.1
      (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans paged.divides (Nat.dvd_of_mod_eq_zero up.2.1)))) h.1

#print axioms layout

end LoadStage
