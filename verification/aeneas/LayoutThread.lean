import LayoutPlaces
import TlsStage

/-! The thread-local block of Bald's layout in the words of the claim about it (`SystemLink.Stages.LayoutImage`). `DynTlsRefines` gives the header that
the shipped code computes from its output sections. -/
open Aeneas Aeneas.Std Result
namespace LayoutPlaces
open LoadStage LayoutStage
open SystemLink.Stages (LayoutImage LayoutRoom Place Setting)
open LinkReference.Tls.Audit (Lanes Holds)
open Relr.Dynamic.TlsLayout

/-- What the layout of the thread-local sections gives, as in `Lanes`. -/
structure Threads (ss : List Mir.Section) (loads : List LinkReference.Program) : Prop where
  power : ∀ s ∈ ss, Holds s → s.align = 2^s.align.log2
  low : ∀ s ∈ ss, Holds s → ∀ t ∈ ss, Holds t → s.addr + s.size + t.align ≤ 2^47
  /-- One LOAD has all of the file bytes. -/
  backed : ∀ s ∈ ss, Holds s → s.nobits = false → ∀ t ∈ ss, Holds t → t.nobits = false →
    ∃ h ∈ loads, LinkReference.Tls.Audit.Backs h s ∧ LinkReference.Tls.Audit.Backs h t
  /-- Zero-filled sections come last. -/
  zeros : ∀ s ∈ ss, Holds s → s.nobits = false → ∀ t ∈ ss, Holds t → t.nobits = true → s.addr + s.size ≤ t.addr

theorem threads_of_lanes {ss : List Mir.Section} {loads : List LinkReference.Program} (l : Lanes ss loads) : Threads ss loads :=
  ⟨l.power,l.low,l.backed,l.zeros⟩

/-- The section with the lowest address has the alignment of the whole block. -/
def Leading (ss : List Mir.Section) : Prop := ∀ s ∈ ss, Holds s → (∀ t ∈ ss, Holds t → s.addr ≤ t.addr) → ∀ t ∈ ss, Holds t → s.addr % t.align = 0

/-- No two thread-local sections share memory in a thread, `.tbss` included. -/
def Discrete (os : List Out.Section) : Prop := ∀ (i j : Nat) o o', i < j → os[i]? = some o → os[j]? = some o' → o.flags.val.testBit 1 → o.flags.val.testBit 10 →
  o'.flags.val.testBit 1 → o'.flags.val.testBit 10 → o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val

theorem copies_apart {uses : Nat → Use} {before : List Out.Section} {a : BaldStage.Addresses} {i : LayoutImage} (S : Sited before a) (D : Drawn a i)
    (own : Discrete a.outputs) : LayoutImage.apart ((i.threads (rooms uses before)).map fun (_,p) => (p.addr,p.size)) = true := by
  refine LayoutImage.pairs_apart ?_
  rw [List.pairwise_map]
  unfold LayoutImage.threads LayoutImage.all rooms
  rw [List.pairwise_filter,List.pairwise_iff_getElem]
  intro x y hx hy lt bx by_
  rw [List.length_zip] at hx hy
  simp only [List.getElem_zip,D.places,List.getElem_mapIdx,List.getElem_map] at bx by_ ⊢
  simp only [D.places,List.length_mapIdx,List.length_map] at hx hy
  have hx' : x < a.outputs.length := by omega
  have hy' : y < a.outputs.length := by omega
  have fx := List.getElem?_eq_getElem hx'
  have fy := List.getElem?_eq_getElem hy'
  have ex := List.getElem?_eq_getElem (l := before) (i := x) (by omega)
  have ey := List.getElem?_eq_getElem (l := before) (i := y) (by omega)
  have both {n : Nat} {o o' : Out.Section} (f : before[n]? = some o) (f' : a.outputs[n]? = some o')
      (b : ((place o').size != 0 && (room (uses n) o).thread) = true) : o'.flags.val.testBit 1 ∧ o'.flags.val.testBit 10 := by
    obtain ⟨flags,-⟩ := S.same.2 n o o' f f'
    simp only [Bool.and_eq_true,bne_iff_ne] at b
    have alloc : o'.flags.val.testBit 1 := by
      by_contra no
      exact b.1 (by simp [place,no])
    have := b.2
    rw [flags] at alloc ⊢
    exact ⟨alloc,by simpa [room,alloc] using this⟩
  have lx := both ex fx bx
  have ly := both ey fy by_
  have := own x y _ _ lt fx fy lx.1 lx.2 ly.1 ly.2
  simp only [place,lx.1,ly.1,ite_true]
  omega

/-- The row of PT_TLS. -/
def threadHeader (t : Mir.Header) : SystemLink.Stages.Header := (⟨7,t.offset,t.vaddr,t.filesz,t.memsz⟩,4,t.align)

/-- Both sides round the end of the template up. -/
theorem pointer_same (t : Mir.Header) {n : Nat} (pow : t.align = 2^n) (width : t.vaddr+t.memsz+(t.align-1) < Mir.limit) :
    SystemLink.Machine.x86.threadPointer t.vaddr t.memsz t.align = Mir.threadPointer t := by
  have pos : 0 < t.align := by rw [pow]; exact Nat.two_pow_pos _
  have sum : t.vaddr+t.memsz+t.align-1 = t.vaddr+t.memsz+(t.align-1) := by omega
  show (t.vaddr+t.memsz+t.align-1)/t.align*t.align = _
  unfold Mir.threadPointer
  rw [sum]
  rw [pow] at width ⊢
  rw [rounded]
  simp only [Nat.mod_eq_of_lt width]
  have := Nat.div_add_mod' (t.vaddr+t.memsz+(2^n-1)) (2^n)
  omega

theorem block {uses : Nat → Use} {before : List Out.Section} {a : BaldStage.Addresses} {i : LayoutImage} {q : Setting} (S : Sited before a) (D : Drawn a i)
    (own : a.block = Mir.layout false (a.outputs.map TlsStage.view)) (lanes : Threads (a.outputs.map TlsStage.view) a.loads)
    (lead : Leading (a.outputs.map TlsStage.view))
    (rows : i.headers.filter (·.1.kind == 7) = a.block.toList.map threadHeader)
    (pointer : q.shared = false → ∀ t ∈ a.block, i.pointer = Mir.threadPointer t) : i.block q (rooms uses before) = true := by
  -- The section behind a room of the block.
  have thread {r : LayoutRoom} {p : Place} (mem : (r,p) ∈ i.threads (rooms uses before)) : ∃ s ∈ a.outputs.map TlsStage.view, Holds s ∧
      s.addr = p.addr ∧ s.size = p.size ∧ r.align ∣ s.align ∧ r.zero = s.nobits := by
    obtain ⟨m,b⟩ := List.mem_filter.mp mem
    obtain ⟨k,o,o',f,f',rfl,rfl⟩ := found D m
    obtain ⟨flags,kind,-,div⟩ := S.same.2 k o o' f f'
    have m' := List.mem_of_getElem? f'
    simp only [Bool.and_eq_true,bne_iff_ne] at b
    have mapped : o'.flags.val.testBit 1 := by
      by_contra no
      exact b.1 (by simp [place,no])
    have mapped' : o.flags.val.testBit 1 := by rw [← flags]; exact mapped
    have bit : o'.flags.val.testBit 10 := by rw [flags]; simpa [room,mapped'] using b.2
    have size : o'.size.val ≠ 0 := by simpa [place,mapped] using b.1
    have holds : Holds (TlsStage.view o') := ⟨by
      show o'.flags.val &&& 1024 ≠ 0
      intro z
      have := congrArg (·.testBit 10) z
      simp [Nat.testBit_and,bit] at this
      exact absurd this (by decide),size⟩
    refine ⟨_,List.mem_map_of_mem m',holds,by simp [place,mapped,TlsStage.view],by simp [place,mapped,TlsStage.view],?_,?_⟩
    · have two := lanes.power _ (List.mem_map_of_mem m') holds
      have pos : 0 < o'.align.val := by
        have two : o'.align.val = _ := two
        rw [two]; exact Nat.two_pow_pos _
      simp only [room,mapped',ite_true,TlsStage.view]
      have e : max 1 o'.align.val = o'.align.val := by omega
      rwa [e] at div
    · simp only [room,mapped',ite_true,TlsStage.view,kind]
      rfl
  unfold LayoutImage.block
  rw [rows]
  cases e : a.block with
  | none =>
    simp only [Option.toList_none,List.map_nil,List.isEmpty_iff]
    refine List.eq_nil_iff_forall_not_mem.mpr fun (r,p) mem => ?_
    obtain ⟨s,ms,holds,-⟩ := thread mem
    exact absent.mp (own.symm.trans e) s ms holds.eligible
  | some t =>
    have out := own.symm.trans e
    obtain ⟨b,ok,is,-,size,top⟩ := envelope out
    obtain ⟨first,mf,hf,addr,-,off⟩ := LinkReference.Tls.Audit.start_from out
    have low : ∀ s ∈ a.outputs.map TlsStage.view, Holds s → first.addr ≤ s.addr := fun s m h => addr ▸ (ranges out m h.eligible).1
    -- Its alignment is that of a section, or one.
    have power : t.align = 2^t.align.log2 ∧ t.vaddr % t.align = 0 ∧ t.vaddr+t.memsz+(t.align-1) < Mir.limit := by
      have high (n : Nat) (each : ∀ s ∈ a.outputs.map TlsStage.view, Holds s → s.addr+s.size+n ≤ 2^47) : t.vaddr+t.memsz+n ≤ 2^47 := by
        have := each first mf hf
        have := (ok.tight (2^47-n) (2^47-n) b.align ok.align fun s mem => by
          have h := LinkReference.Tls.Audit.chosen_holds mem
          have := each s h.1 h.2
          exact ⟨by omega,(ok.ranges s mem).2.2.1,fun _ => by omega⟩).1
        omega
      unfold Mir.limit
      rcases LinkReference.Tls.Audit.align_from out with one|⟨s,mem,holds,same⟩
      · have := high 0 fun s m h => by have := lanes.low s m h s m h; omega
        rw [one]
        exact ⟨by decide,Nat.mod_one _,by omega⟩
      · have := high s.align fun u m h => lanes.low u m h s mem holds
        rw [same]
        exact ⟨lanes.power s mem holds,addr ▸ lead first mf hf low s mem holds,by omega⟩
    obtain ⟨two,aligned,width⟩ := power
    have pos : t.align ≠ 0 := by rw [two]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    simp only [Option.toList_some,List.map_cons,List.map_nil,threadHeader,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨size,pos⟩,aligned⟩,?_⟩,?_⟩,?_⟩
    · by_cases empty : t.filesz = 0
      · exact .inl empty
      right
      obtain ⟨last,ml,hl,sl,stop⟩ := LinkReference.Tls.Audit.file_from out empty
      have stored : first.nobits = false := by
        cases z : first.nobits with
        | false => rfl
        | true =>
          have := lanes.zeros last ml hl sl first mf hf z
          have := low last ml hl
          have := hl.2
          omega
      obtain ⟨h,mh,⟨a₁,a₂,a₃⟩,⟨-,b₂,-⟩⟩ := lanes.backed first mf hf stored last ml hl sl
      obtain ⟨x,mx,like⟩ := load_mem D mh
      have some_ : h.segment.filesz ≠ 0 := by have := hf.2; omega
      refine List.any_eq_true.mpr ⟨x,mx,?_⟩
      simp only [LayoutImage.stored,like.vaddr,like.filesz,like.offset some_,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      omega
    · refine List.all_eq_true.mpr fun (r,p) mem => ?_
      obtain ⟨s,ms,holds,pa,pz,al,zero⟩ := thread mem
      obtain ⟨start,stop,le,file⟩ := ranges out ms holds.eligible
      have div := LinkReference.Tls.Audit.power_dvd (lanes.power s ms holds) two le
      simp only [Bool.and_eq_true,beq_iff_eq]
      refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans al div),?_⟩
      rw [zero,← pa,← pz]
      cases z : s.nobits with
      | false =>
        have := file z
        simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
        omega
      | true =>
        simp only [ite_true,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨?_,stop⟩
        by_cases empty : t.filesz = 0
        · omega
        obtain ⟨last,ml,hl,sl,stop⟩ := LinkReference.Tls.Audit.file_from out empty
        rw [stop]
        exact lanes.zeros last ml hl sl s ms holds z
    · cases sh : q.shared with
      | true => exact .inl rfl
      | false => exact .inr ((pointer sh t e).trans (pointer_same t two width).symm)

#print axioms block
#print axioms copies_apart

end LayoutPlaces
