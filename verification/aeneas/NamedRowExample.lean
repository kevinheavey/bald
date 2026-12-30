import OutputWitness
import RowFollows

/-! The inputs of `.bss` in the link of `OutputWitness`: a byte of the first object, the empty `.bss` of the second, which the reference leaves out,
and a COMMON symbol of eight bytes. A name for the start or the end of the section has its value from there. -/
open Aeneas Aeneas.Std Result
namespace NamedRowExample
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness PlacedWitness
open LinkResolve hiding Common Demand
open BinDelivers (pieces)
set_option maxRecDepth 100000

def held : List Part := [part 2,part 5]

theorem thin : RowFollows.Thin held (pieces meant (mine 2) (tail 2)) := by
  have empty : (cargo spare).2.room = 0 ∧ (cargo spare).2.align = 1 := by rw [cargo_ ghost]; decide
  exact .part (.skip empty.1 empty.2 (.part .nil))

theorem homes_ : ∀ q ∈ held, out q.block.id = 2 := by
  intro q mq
  simp only [held,List.mem_cons,List.not_mem_nil,or_false] at mq
  rcases mq with rfl | rfl
  · exact outs.2.2.1
  · exact outs.2.2.2.2.2.1

/-- **The inputs of `.bss` follow each other** from its start to its end, at 16. -/
theorem followed : ∃ t, Selects demand t ∧ NamedBounds.Follows (PlacedWitness.plan t) 0 held 16 := by
  obtain ⟨t,knows,scanned,every⟩ := known
  exact ⟨t,knows.selects,(RowFollows.follows_row (rows_ knows scanned every) thin homes_ (fun _ _ => rfl) (by rw [held_.2.2.1]; decide)).1⟩

/-- The number of an input called `.bss`. -/
def numbers : List Nat := [3,863288492018]

theorem called : ∀ p ∈ decoded.2.1, numbers.contains p.block.id = true ↔ Named.outputName p.name = LinkReserved.ascii ".bss" := by
  have each {p : Part} {s : Shape} (has : Has p s) (h : numbers.contains s.id = true ↔ Named.outputName s.title = LinkReserved.ascii ".bss") :
      numbers.contains p.block.id = true ↔ Named.outputName p.name = LinkReserved.ascii ".bss" := by rw [has.1,has.2.1]; exact h
  intro p mp
  rcases parted mp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact each p0 (by decide +kernel)
  · exact each p1 (by decide +kernel)
  · exact each p2 (by decide +kernel)
  · exact each p3 (by decide +kernel)
  · exact each p4 (by decide +kernel)
  · exact each p5 (by decide +kernel)

/-- **The section holds what GNU ld puts beside its first input.** -/
theorem beside : ∃ t, Selects demand t ∧ held.Perm (Named.leading (t.job.parts.filter fun p => numbers.contains p.block.id)) := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have i2 := ids.2.2.1
  have i5 := ids.2.2.2.2.2.1
  have mem (n : Nat) (low : n < 6) : part n low ∈ t.job.parts := every _ (List.getElem_mem _)
  have others : ∀ p ∈ t.job.parts, out p.block.id = 2 → p ∈ held := by
    intro p mp h
    obtain ⟨o0,o1,_,o3,o4,_⟩ := outs
    rcases parted (inside knows mp) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [o0] at h; cases h
    · rw [o1] at h; cases h
    · simp [held]
    · rw [o3] at h; cases h
    · rw [o4] at h; cases h
    · simp [held]
  have second : part 2 ∈ t.job.parts.filter fun p => numbers.contains p.block.id := List.mem_filter.mpr ⟨mem 2 (by decide),by rw [i2]; decide⟩
  refine ⟨t,knows.selects,RowFollows.row_leads (rows_ knows scanned every) (unique_ knows scanned) (fun p mp => called p (inside knows mp)) (fun p first => ?_)
    (List.ne_nil_of_mem second) ?_ fun q => ⟨fun mq => ⟨?_,homes_ q mq⟩,fun h => others q h.1 h.2⟩⟩
  · have mp := List.mem_of_mem_head? (Option.mem_def.mpr first)
    have yes := (List.mem_filter.mp mp).2
    rcases parted (inside knows (List.mem_filter.mp mp).1) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ids.1] at yes; exact absurd yes (by decide)
    · rw [ids.2.1] at yes; exact absurd yes (by decide)
    · exact outs.2.2.1
    · rw [ids.2.2.2.1] at yes; exact absurd yes (by decide)
    · rw [ids.2.2.2.2.1] at yes; exact absurd yes (by decide)
    · exact outs.2.2.2.2.2.1
  · refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_singleton _⟩
    have := congrArg (fun p : Part => p.block.id) (List.mem_singleton.mp h)
    exact absurd (i2.symm.trans (this.trans i5)) (by decide)
  · simp only [held,List.mem_cons,List.not_mem_nil,or_false] at mq
    rcases mq with rfl | rfl
    · exact mem 2 (by decide)
    · exact mem 5 (by decide)

/-- A name for the end of `.bss`, with the value that Bald's layout gives it. -/
def ending (t : Target) : SectionBounds.Binding where
  edge := ⟨LinkReserved.ascii ".bss",⟨LinkReserved.ascii "stop",by decide,by decide,by decide⟩,true,numbers⟩
  target := ⟨0x402018,numbers.map fun id => (id,(atId ((PlacedWitness.plan t).layout addresses t) id).address)⟩

/-- **This value is what the reference asks for.** -/
theorem ended : ∃ t, Selects demand t ∧ Named.Spans t.job ((PlacedWitness.plan t).layout addresses t) (ending t) := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have R := rows_ knows scanned every
  have follows := RowFollows.follows_row R thin homes_ (g := PlacedWitness.plan t) (fun _ _ => rfl) (size := 16) (by rw [held_.2.2.1]; decide)
  obtain ⟨_,parts,_⟩ := cut_ knows scanned every
  have merged := merged knows scanned every
  have both : ∀ q ∈ held, q ∈ t.job.parts ∧ 4202504 % max 1 q.alignment = 0 := by
    intro q mq
    simp only [held,List.mem_cons,List.not_mem_nil,or_false] at mq
    rcases mq with rfl | rfl
    · exact ⟨every _ (List.getElem_mem _),by rw [p2.2.2.2.2.1]; decide⟩
    · exact ⟨every _ (List.getElem_mem _),by rw [p5.2.2.2.2.1]; decide⟩
  have perm : held.Perm (t.job.parts.filter fun p => numbers.contains p.block.id) := by
    refine (List.perm_ext_iff_of_nodup ?_ (((unique_ knows scanned).of_map _).filter _)).mpr fun q => ?_
    · refine List.nodup_cons.mpr ⟨fun h => ?_,List.nodup_singleton _⟩
      have := congrArg (fun p : Part => p.block.id) (List.mem_singleton.mp h)
      exact absurd (ids.2.2.1.symm.trans (this.trans ids.2.2.2.2.2.1)) (by decide)
    · rw [List.mem_filter]
      constructor
      · intro mq
        refine ⟨(both q mq).1,?_⟩
        simp only [held,List.mem_cons,List.not_mem_nil,or_false] at mq
        rcases mq with rfl | rfl
        · rw [ids.2.2.1]; decide
        · rw [ids.2.2.2.2.2.1]; decide
      · rintro ⟨mq,yes⟩
        rcases parted (inside knows mq) with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [ids.1] at yes; exact absurd yes (by decide)
        · rw [ids.2.1] at yes; exact absurd yes (by decide)
        · simp [held]
        · rw [ids.2.2.2.1] at yes; exact absurd yes (by decide)
        · rw [ids.2.2.2.2.1] at yes; exact absurd yes (by decide)
        · simp [held]
  exact ⟨t,knows.selects,NamedBounds.spans (o := outputs_[2]) (k := 2) rfl (.inl perm) (fun q mq =>
    ⟨BaldStage.at_part merged (by rw [parts]; exact (both q mq).1),follows.2 q mq,(both q mq).2⟩) follows.1 rfl rfl⟩

/-! ## A request -/

/-- An object that refers to `__start_x`, and its section `x`. -/
def asker : Object := ⟨[],[],[⟨key (LinkReserved.ascii "__start_x"),false⟩],some 0,[],[],[],[],{}⟩
def named_x : Part := ⟨⟨asker,3,[],false,false,[],none⟩,8,2,false,LinkReserved.ascii "x",8,[],0,[],false,none⟩

theorem asks : (SectionBounds.requests {} ⟨[asker],[],.lazy⟩ [named_x]).map (·.name.bytes) = [LinkReserved.ascii "__start_x"] := by decide +kernel

/-- **A request names the inputs of its section.** -/
theorem asked : ∃ e ∈ SectionBounds.requests {} ⟨[asker],[],.lazy⟩ [named_x], ∃ keep : Part → Bool,
    e.ids = ((SectionBounds.surviving ⟨[asker],[],.lazy⟩ [named_x]).filter keep).map (·.block.id) := by
  obtain ⟨e,me,_⟩ := List.mem_map.mp (show LinkReserved.ascii "__start_x" ∈ _ by rw [asks]; exact List.mem_singleton.mpr rfl)
  exact ⟨e,me,_,RowFollows.requested me⟩

#print axioms followed
#print axioms beside
#print axioms ended
#print axioms asked
end
end NamedRowExample
