import LinkReferenceTlsAudit
import DynTlsLayout

/-! The block that a linker derives from its thread-local output sections
serves the parts in them. The linker looks only at sections with contents,
takes the lowest address and the highest end, and the largest alignment. -/
namespace LinkReference.Tls.Audit
open LinkObjects LinkResolve LinkPlan Relr.Elf Relr.Mapping
open Relr.Dynamic.TlsLayout

/-- A thread-local output section with contents. -/
def Holds (s : Mir.Section) : Prop := s.flags &&& 1024 ≠ 0 ∧ s.size ≠ 0

/-- The program header has the file bytes of the section. -/
def Backs (h : Program) (s : Mir.Section) : Prop :=
  h.segment.vaddr ≤ s.addr ∧ s.addr + s.size ≤ h.segment.vaddr + h.segment.filesz ∧
    s.offset = h.segment.offset + (s.addr - h.segment.vaddr)

/-- What the layout of the output sections gives. -/
structure Lanes (ss : List Mir.Section) (loads : List Program) : Prop where
  power : ∀ s ∈ ss, Holds s → s.align = 2^s.align.log2
  low : ∀ s ∈ ss, Holds s → ∀ t ∈ ss, Holds t → s.addr + s.size + t.align ≤ 2^47
  physical : ∀ s ∈ ss, Holds s → s.lma = s.addr
  /-- One LOAD has all of the file bytes. -/
  backed : ∀ s ∈ ss, Holds s → s.nobits = false → ∀ t ∈ ss, Holds t → t.nobits = false → ∃ h ∈ loads, Backs h s ∧ Backs h t
  /-- Each section has addresses of its own. -/
  apart : ∀ (i j : Nat) s t, i ≠ j → ss[i]? = some s → ss[j]? = some t → Holds s → Holds t →
    s.addr + s.size ≤ t.addr ∨ t.addr + t.size ≤ s.addr
  /-- Zero-filled sections come last. -/
  zeros : ∀ s ∈ ss, Holds s → s.nobits = false → ∀ t ∈ ss, Holds t → t.nobits = true → s.addr + s.size ≤ t.addr

/-- The place of a part in its output section. -/
structure Lane (ss : List Mir.Section) (l : Layout) (p : Part) (s : Mir.Section) (off : Nat) : Prop where
  mem : s ∈ ss
  holds : Holds s
  here : atId l p.block.id ∈ l
  inside : off + p.size ≤ s.size
  start : (s.addr + off) % max 1 p.alignment = 0
  align : max 1 p.alignment ∣ s.align
  kind : p.zeroFill = s.nobits
  address : (atId l p.block.id).address = s.addr + off
  file : p.zeroFill = false → (atId l p.block.id).file = s.offset + off

variable {ss : List Mir.Section} {loads : List Program} {h : Mir.Header}

theorem Holds.eligible {s : Mir.Section} (ok : Holds s) : Relr.Dynamic.TlsLayout.eligible false s := ⟨ok.1,.inl ok.2⟩

theorem chosen_holds {s : Mir.Section} (mem : s ∈ ss.filter (Mir.chosen false)) : s ∈ ss ∧ Holds s := by
  obtain ⟨m,c⟩ := List.mem_filter.mp mem
  obtain ⟨flag,size⟩ := (selection false s).1.mp c
  exact ⟨m,flag,size.resolve_right (by simp)⟩

/-- Powers of two divide each other in order. -/
theorem power_dvd {a b : Nat} (pa : a = 2^a.log2) (pb : b = 2^b.log2) (le : a ≤ b) : a ∣ b := by
  rw [pa,pb]
  apply Nat.pow_dvd_pow
  rw [pa,pb] at le
  exact (Nat.pow_le_pow_iff_right (by decide)).mp le

/-- The largest alignment is that of a section, or one. -/
theorem align_from (out : Mir.layout false ss = some h) : h.align = 1 ∨ ∃ s ∈ ss, Holds s ∧ h.align = s.align := by
  obtain ⟨a,ok,rfl,-⟩ := envelope out
  show a.align = 1 ∨ ∃ s ∈ ss, Holds s ∧ a.align = s.align
  by_cases one : a.align = 1
  · exact .inl one
  refine .inr (Classical.byContradiction fun no => ?_)
  have pos := ok.align
  have := (ok.tight a.memEnd a.fileEnd (a.align - 1) (by omega) fun s mem => by
    obtain ⟨-,top,al,file⟩ := ok.ranges s mem
    refine ⟨top,?_,file⟩
    have := chosen_holds mem
    have : a.align ≠ s.align := fun e => no ⟨s,this.1,this.2,e⟩
    omega).2.2
  omega

/-- The initialized part ends with a section, if there is any. -/
theorem file_from (out : Mir.layout false ss = some h) (some_ : h.filesz ≠ 0) :
    ∃ s ∈ ss, Holds s ∧ s.nobits = false ∧ h.vaddr + h.filesz = s.addr + s.size := by
  obtain ⟨a,ok,rfl,-⟩ := envelope out
  simp only [Mir.finish] at some_ ⊢
  refine Classical.byContradiction fun no => ?_
  have := (ok.tight a.memEnd (a.fileEnd - 1) a.align ok.align fun s mem => by
    obtain ⟨-,top,al,file⟩ := ok.ranges s mem
    refine ⟨top,al,fun stored => ?_⟩
    have := file stored
    have := chosen_holds mem
    have : a.fileEnd ≠ s.addr + s.size := fun e => no ⟨s,this.1,this.2,stored,by omega⟩
    omega).2.1
  omega

theorem start_from (out : Mir.layout false ss = some h) :
    ∃ s ∈ ss, Holds s ∧ s.addr = h.vaddr ∧ s.lma = h.paddr ∧ s.offset = h.offset := by
  obtain ⟨a,ok,rfl,-⟩ := envelope out
  obtain ⟨pre,s,post,e,addr,load,off,-⟩ := ok.first
  have := chosen_holds (e ▸ List.mem_append_right pre List.mem_cons_self : s ∈ _)
  exact ⟨s,this.1,this.2,addr,load,off⟩

/-- The segments of a file up to those that are not loaded. -/
theorem find_loaded {ps : List Program} {v : Nat} :
    (ps.map Program.segment).find? (Relr.Mapping.hit v) =
      ((ps.filter (·.segment.kind == 1)).map Program.segment).find? (Relr.Mapping.hit v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases k : p.segment.kind = 1
    · simp only [List.map_cons,List.filter_cons,k,beq_self_eq_true,ite_true,List.find?_cons,ih]
    · have miss : Relr.Mapping.hit v p.segment = false := by simp [Relr.Mapping.hit,k]
      simp only [List.map_cons,List.filter_cons,beq_iff_eq,k,ite_false,List.find?_cons,miss,ih]

/-- Only one LOAD has the file bytes at an address. -/
theorem find_only {v : Nat} (order : loads.Pairwise NextLoad) (kinds : ∀ h ∈ loads, h.segment.kind = 1 ∧ h.segment.filesz ≤ h.segment.memsz)
    {k : Program} (mem : k ∈ loads) (here : Relr.Mapping.hit v k.segment = true) :
    (loads.map Program.segment).find? (Relr.Mapping.hit v) = some k.segment := by
  induction loads with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [List.map_cons,List.find?_cons]
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [here]
    · have : Relr.Mapping.hit v x.segment = false := by
        have next := (first k mem (kinds x (by simp)).1 (kinds k (by simp [mem])).1).1
        have sizes := (kinds x (by simp)).2
        simp only [Relr.Mapping.hit,decide_eq_true_eq] at here
        simp only [Relr.Mapping.hit,decide_eq_false_iff_not]
        rintro ⟨-,-,top⟩
        rcases next with a|⟨-,a,-⟩
        · unfold up at a
          omega
        · omega
      rw [this]
      exact ih rest (fun h m => kinds h (by simp [m])) mem

/-- The block serves every part whose place is known. -/
theorem serves {b : ByteArray} {l : Layout} {ps : List Part} (lanes : Lanes ss loads)
    (rows : headerRows b = (Mir.layout false ss).toList.map fun h => (4,h))
    (loaded : (LinkReference.loads b).filter (·.segment.kind == 1) = loads) (order : loads.Pairwise NextLoad)
    (sound : ∀ h ∈ loads, h.segment.kind = 1 ∧ h.segment.filesz ≤ h.segment.memsz ∧
      h.segment.vaddr + h.segment.memsz < 2^47 ∧ (h.segment.offset + h.segment.filesz ≤ b.size ∨ h.segment.filesz = 0))
    (small : b.size ≤ Relr.Mapping.limit)
    (place : Part → Mir.Section × Nat) (lane : ∀ p ∈ ps, 0 < p.size → Lane ss l p (place p).1 (place p).2)
    (apart : ps.Pairwise fun p q => 0 < p.size → 0 < q.size →
      (place p).1.addr + (place p).2 + p.size ≤ (place q).1.addr + (place q).2 ∨
      (place q).1.addr + (place q).2 + q.size ≤ (place p).1.addr + (place p).2) :
    Serves b ps l (Mir.layout false ss) := by
  have pos : ∀ h ∈ Mir.layout false ss, 0 < h.align ∧ h.align = 2^h.align.log2 := by
    intro h out
    rcases align_from out with one|⟨s,mem,holds,same⟩
    · rw [one]; exact ⟨by decide,by decide⟩
    · rw [same]
      have := lanes.power s mem holds
      exact ⟨by rw [this]; exact Nat.two_pow_pos _,this⟩
  have high : ∀ h ∈ Mir.layout false ss, h.vaddr + h.memsz + h.align ≤ 2^47 := by
    intro h out
    obtain ⟨a,ok,rfl,-,-,top⟩ := envelope out
    rw [top]
    show a.memEnd + a.align ≤ 2^47
    refine Classical.byContradiction fun no => ?_
    have bound (t : Nat) (each : ∀ s ∈ ss, Holds s → s.addr + s.size + t ≤ 2^47) (some_ : ∃ s ∈ ss, Holds s) :
        a.memEnd + t ≤ 2^47 := by
      obtain ⟨s,mem,holds⟩ := some_
      have := each s mem holds
      have := (ok.tight (2^47 - t) (2^47 - t) a.align ok.align fun s mem => by
        have := each s (chosen_holds mem).1 (chosen_holds mem).2
        exact ⟨by omega,(ok.ranges s mem).2.2.1,fun _ => by omega⟩).1
      omega
    obtain ⟨s,mem,holds,-⟩ := start_from out
    rcases align_from out with one|⟨t,mt,ht,same⟩
    · have one : a.align = 1 := one
      have := bound 1 (fun s m h => by
        have := lanes.low s m h s m h
        have := lanes.power s m h
        have : 0 < s.align := by rw [this]; exact Nat.two_pow_pos _
        omega) ⟨s,mem,holds⟩
      omega
    · have same : a.align = t.align := same
      have := bound t.align (fun s m h => lanes.low s m h t mt ht) ⟨s,mem,holds⟩
      omega
  refine ⟨rows,?_,?_,pos,?_,?_,?_,?_⟩
  · intro none_ p mem
    refine Classical.byContradiction fun size => ?_
    have := lane p mem (by omega)
    exact absent.mp none_ _ this.mem this.holds.eligible
  · intro h out
    obtain ⟨s,mem,holds,addr,load,-⟩ := start_from out
    rw [← load,← addr]
    exact lanes.physical s mem holds
  · intro h out
    have top := high h out
    obtain ⟨p,two⟩ := pos h out
    have width : h.vaddr + h.memsz + (h.align - 1) < Mir.limit := by unfold Mir.limit; omega
    obtain ⟨-,_,-,-,least⟩ := placement h two width
    obtain ⟨-,-,-,-,size,-⟩ := envelope out
    refine ⟨size,width,?_⟩
    omega
  · intro h out
    by_cases empty : h.filesz = 0
    · exact .inl empty
    right
    obtain ⟨last,ml,hl,sl,stop⟩ := file_from out empty
    obtain ⟨first,mf,hf,addr,-,off⟩ := start_from out
    have stored : first.nobits = false := by
      cases e : first.nobits with
      | false => rfl
      | true =>
        have := lanes.zeros last ml hl sl first mf hf e
        have := hl.2
        omega
    obtain ⟨k,mk,⟨a₁,a₂,a₃⟩,⟨_,b₂,_⟩⟩ := lanes.backed first mf hf stored last ml hl sl
    obtain ⟨kind,room,low,fits⟩ := sound k mk
    have size := hf.2
    have here : Relr.Mapping.hit h.vaddr k.segment = true := by
      refine decide_eq_true ⟨kind,addr ▸ a₁,?_⟩
      unfold Relr.Mapping.limit
      omega
    unfold mapRange segments
    rw [find_loaded,loaded,find_only order (fun h m => ⟨(sound h m).1,(sound h m).2.1⟩) mk here]
    have good : well b.size k.segment = true := by
      simp only [well,decide_eq_true_eq]
      unfold Relr.Mapping.limit at *
      omega
    simp only [Option.bind_eq_bind,Option.bind_some,good,true_and]
    rw [ite_eq_left (by omega)]
    simp only [translate]
    rw [← off,a₃,addr]
  · intro h out p mem size
    have a := lane p mem size
    obtain ⟨start,top,le,file⟩ := ranges out a.mem a.holds.eligible
    have inside := a.inside
    obtain ⟨_,two⟩ := pos h out
    refine ⟨a.here,by rw [a.address]; exact a.start,Nat.dvd_trans a.align (power_dvd (lanes.power _ a.mem a.holds) two le),?_,?_,?_⟩
    · rw [a.address]; omega
    · rw [a.address]; omega
    split
    · rename_i zero
      have nobits : (place p).1.nobits = true := a.kind ▸ zero
      rw [a.address]
      by_cases empty : h.filesz = 0
      · omega
      obtain ⟨last,ml,hl,sl,stop⟩ := file_from out empty
      have := lanes.zeros last ml hl sl _ a.mem a.holds nobits
      omega
    · rename_i data
      have data : p.zeroFill = false := by simpa using data
      have stored : (place p).1.nobits = false := a.kind ▸ data
      have := file stored
      rw [a.address,a.file data]
      refine ⟨by omega,?_⟩
      obtain ⟨first,mf,hf,addr,-,off⟩ := start_from out
      have own : first.nobits = false := by
        cases e : first.nobits with
        | false => rfl
        | true =>
          have := lanes.zeros _ a.mem a.holds stored first mf hf e
          have := a.holds.2
          omega
      obtain ⟨k,-,⟨a₁,-,a₃⟩,⟨b₁,-,b₃⟩⟩ := lanes.backed first mf hf own _ a.mem a.holds stored
      omega
  · refine apart.imp_of_mem fun {p q} mp mq clear np nq => ?_
    rw [(lane p mp np).address,(lane q mq nq).address]
    exact clear np nq

#print axioms serves

end LinkReference.Tls.Audit
