import FrameLoads
import FrameStages

/-! The headers and loads that `FrameIndexed.written` needs, from the claims about the stages. -/
open bald_output_apply_types LinkReference Relr.Mapping BaldStage
namespace FrameLoaded
variable {σ : Type} [Foreign σ]

/-- **The program headers lead to both sections.** `stop` bytes of records and four zero bytes lie in the first one, and the
second one is an index of `count` rows. -/
theorem mapped {d : Demand} {raw : List ByteArray} {m : Match} {s : Sections} {a : Addresses} {t : Target} {g : Plan}
    {b : ByteArray} (addressed : Addressed d raw m s a t g) (table : Table a b) (room : a.finish ≤ b.size)
    (small : b.size ≤ limit) (bounded : Stripped.bounded b = true) {p : bald_layout_placement.Segment}
    (named : a.index = some p) {o e : bald_layout_merge_types.OutputSection} (framed : Framed s a p o e) {stop count : Nat}
    (exact : e.size.val = 12+count*8) (fits : stop+4 ≤ o.size.val) (some_ : 24 ≤ o.size.val) :
    ∃ (h : LinkReference.Program) (rest : Nat), h.segment.vaddr = e.addr.val ∧ h.segment.offset = e.offset.val ∧
      stop+4 ≤ rest ∧ FrameIndexed.Loaded b o.addr.val o.offset.val rest stop count h := by
  obtain ⟨bits,read,f,fm,cf⟩ := framed.kinds o (by simp)
  obtain ⟨bits',read',k,km,ck⟩ := framed.kinds e (by simp)
  have mem : ∀ {h}, h ∈ a.loads → h ∈ loads b ∧ h.segment.kind = 1 := by
    intro h hm
    rw [← table.loaded] at hm
    exact ⟨(List.mem_filter.mp hm).1,by simpa using (List.mem_filter.mp hm).2⟩
  have one := table.index
  rw [named] at one
  obtain ⟨h,lone,is⟩ : ∃ h, (loads b).filter (·.segment.kind == 0x6474e550) = [h] ∧
      (h.segment,h.flags) = (⟨0x6474e550,p.offset.val,p.vaddr.val,p.filesz.val,p.memsz.val⟩,4) := by
    simpa [List.map_eq_singleton_iff] using one
  obtain ⟨seg,flags⟩ := Prod.mk.inj is
  obtain ⟨va,off,fs,ms⟩ := framed.header
  have start : h.segment.vaddr = e.addr.val := by rw [seg,va]
  have place : h.segment.offset = e.offset.val := by rw [seg,off]
  obtain ⟨upto,at_⟩ := cf.stored bits
  obtain ⟨upto',at_'⟩ := ck.stored bits'
  have low := cf.start; have low' := ck.start
  have apart := framed.apart
  refine ⟨h,f.segment.vaddr+f.segment.filesz-o.addr.val,start,place,by omega,?_⟩
  rw [at_]
  exact FrameLoads.loaded (FrameStages.planned addressed table room small) bounded lone flags
    ⟨by rw [seg,← exact,← fs],by rw [seg,← exact,← ms]⟩ (mem fm).1 (mem fm).2 (by rw [cf.flags,read]) low (by omega) (by omega)
    (mem km).1 (mem km).2 (by rw [ck.flags,read']) (by omega) (by omega) (by rw [place,start,at_']) (by omega)

/-- A place in a load, or in a part of the program. -/
inductive Within (a : Addresses) (t : Target) (g : Plan) (u : Nat) : Prop
  | load {h} : h ∈ a.loads → h.segment.vaddr ≤ u → u ≤ h.segment.vaddr+h.segment.memsz → Within a t g u
  | part {p} : p ∈ (g.whole t a.block).parts → (LinkPlan.atId (g.layout a t) p.block.id).address ≤ u →
      u ≤ (LinkPlan.atId (g.layout a t) p.block.id).address+p.size → Within a t g u

/-- **Every distance in the unwind index has a value**, unless the program is too large for it. -/
theorem reaches {d : Demand} {raw : List ByteArray} {m : Match} {s : Sections} {a : Addresses} {t : Target} {g : Plan}
    (addressed : Addressed d raw m s a t g) (asked : d.index = true)
    (narrow : ¬LinkReference.Equivalence.Wide d (g.whole t a.block)) {u v : Nat} (one : Within a t g u) (two : Within a t g v) :
    ∃ w, Frames.relative u v = .ok w := by
  obtain ⟨base,-,parts,loads_,-⟩ := addressed.compact
  have small : LinkReference.Equivalence.room (g.whole t a.block) < 2^31 := by
    by_contra big; exact narrow ⟨asked,by omega⟩
  have kind : ∀ h ∈ a.loads, h.segment.kind = 1 := by
    intro h hm; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm; rfl
  have window : ∀ {u}, Within a t g u → base ≤ u ∧ u ≤ base+LinkReference.Equivalence.room (g.whole t a.block) := by
    intro u h
    cases h with
    | load hm lo hi => have := loads_ _ hm (kind _ hm); omega
    | part pm lo hi => have := parts _ pm; omega
  have x := window one; have y := window two
  have fits : (decide (-2147483648 ≤ (u : Int)-v) && decide ((u : Int)-v < 2147483648)) = true := by
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]; omega
  exact ⟨_,by simp only [Frames.relative,Relr.Elf.need,fits,ite_true]; rfl⟩

#print axioms mapped
#print axioms reaches
end FrameLoaded
