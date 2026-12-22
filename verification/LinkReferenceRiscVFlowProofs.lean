import LinkReferenceRiscVFlow

/-! A high-part deletion justified by local control flow has an
entry, a closed set of successors and no unaccounted external edge. -/
namespace LinkReference.RiscV.Flow
open Arch LinkPlan LinkObjects LinkResolve

theorem selected {j rs hi lows} (ok : consumers j rs hi = some lows) :
    hoisted j hi ∧ ∃ slots live, decode j rs hi = some slots ∧
      region j rs hi slots = some live ∧
      ∀ off ∈ lows, ∃ s ∈ live, s.pc = off ∧ s.action = .low := by
  cases dec : decode j rs hi with
  | none => simp [consumers,dec] at ok
  | some slots =>
    have h : hoisted j hi := by
      by_cases g : hoisted j hi
      · exact g
      simp [decode,guard,g] at dec
      contradiction
    cases reg : region j rs hi slots with
    | none => simp [consumers,dec,reg] at ok
    | some live =>
      simp [consumers,dec,reg] at ok
      subst lows
      refine ⟨h,slots,live,rfl,reg,?_⟩
      intro off mem
      obtain ⟨s,filtered,rfl⟩ := List.mem_map.mp mem
      obtain ⟨inside,low⟩ := List.mem_filter.mp filtered
      exact ⟨s,inside,rfl,by simpa using low⟩

theorem entry {j rs hi slots live} (ok : region j rs hi slots = some live) :
    (∃ s ∈ live, s.pc = hi.offset + 4) ∧
    (∃ s ∈ live, s.action = .restore) ∧ (∃ s ∈ live, s.action = .low) := by
  have checked := (Option.filter_eq_some_iff.mp ok).2
  simp [valid] at checked
  exact ⟨checked.1.1.1.2,checked.1.1.2,checked.1.2⟩

private theorem node {j rs hi slots live s} (ok : region j rs hi slots = some live)
    (mem : s ∈ live) :
    s ∈ slots ∧ s.action ≠ .unknown ∧ s.action ≠ .ret ∧
    (∀ dest ∈ s.edges, ∃ next ∈ live, next.pc = dest) ∧
    (s.pc = hi.offset+4 ∨ ∃ prev ∈ slots, prev.pc+prev.width = s.pc ∧
      (prev.action = .ret ∨ (prev ∈ live ∧ prev.action ≠ .restore))) ∧
    alternateEntry j (rs.filter fun r => !internal j hi live r) hi.owner s.pc s.width = false := by
  have checked := (Option.filter_eq_some_iff.mp ok).2
  simp only [valid,Bool.and_eq_true] at checked
  have x := List.all_eq_true.mp checked.2 s mem
  simp at x
  exact ⟨x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2⟩

theorem closed {j rs hi slots live s} (ok : region j rs hi slots = some live)
    (mem : s ∈ live) :
    s ∈ slots ∧ (∀ dest ∈ s.edges, ∃ next ∈ live, next.pc = dest) ∧
    (s.edges = [] → s.action = .restore) := by
  obtain ⟨decoded,known,active,edges,_⟩ := node ok mem
  refine ⟨decoded,edges,?_⟩
  cases act : s.action <;> simp_all [Slot.edges]
  split <;> simp

theorem predecessor {j rs hi slots live s} (ok : region j rs hi slots = some live)
    (mem : s ∈ live) (later : s.pc ≠ hi.offset + 4) :
    ∃ prev ∈ slots, prev.pc+prev.width = s.pc ∧
      (prev.action = .ret ∨ (prev ∈ live ∧ prev.action ≠ .restore)) :=
  (node ok mem).2.2.2.2.1.resolve_left later

theorem incoming_edge {j rs hi slots live s r t d} (ok : region j rs hi slots = some live)
    (mem : s ∈ live) (row : r ∈ rs) (term : t ∈ r.terms) (winner : t.winner j = some d)
    (same : d.sectionId = hi.owner)
    (inside : let x : Int := ↑d.value + if t.code == 41 then 0 else t.addend
              ↑s.pc ≤ x ∧ x < ↑s.pc + ↑s.width) :
    frameAdvance j r ∨ internal j hi live r := by
  have excluded := (node ok mem).2.2.2.2.2
  simp only [alternateEntry,Bool.or_eq_false_iff] at excluded
  by_cases frame : frameAdvance j r
  · exact .inl frame
  right
  apply Classical.byContradiction
  intro external
  have operand : t ∈ incoming j (rs.filter fun r => !internal j hi live r) :=
    List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨row,by simp [external]⟩,by simp [frame]⟩,term⟩
  have no := List.any_eq_false.mp excluded.2 t operand
  simp [winner,same] at no
  simp only [beq_iff_eq] at inside
  exact Int.not_lt.mpr (no inside.1) inside.2

/-- A raw branch into the live region must be the recognized
conditional skip over a JAL inside that region. -/
theorem fixed_entry {j rs hi slots live s p edges e} (ok : region j rs hi slots = some live)
    (mem : s ∈ live) (part : p ∈ j.parts) (owner : p.block.id = hi.owner)
    (read : Implicit.read p rs = some edges) (edge : e ∈ edges)
    (inside : ↑s.pc ≤ e.target ∧ e.target < ↑s.pc + ↑s.width) :
    ∃ src ∈ live, (src.action = .skip ∧ src.pc = e.start) ∧
      e.target = ↑(src.pc+src.width+4) := by
  have checked := (Option.filter_eq_some_iff.mp ok).2
  simp only [valid,Bool.and_eq_true] at checked
  have raw := List.all_eq_true.mp checked.1.1.1.1.1 p part
  simp only [owner,bne_self_eq_false,Bool.false_or,read,Option.any_some] at raw
  have control := List.all_eq_true.mp raw e edge
  rcases Bool.or_eq_true_iff.mp control with outside | recognized
  · have disjoint := List.all_eq_true.mp outside s mem
    simp [inside] at disjoint
  simpa only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] using recognized

/-- Every accepted low is the hinted ADDI for the same optional
symbol, with no displacement and the high register as source. -/
theorem matching {j hi r} (ok : field j hi r = .low) :
    r.code = 27 ∧ r.width = 4 ∧ r.relax ∧ r.key = hi.key ∧ r.addend = 0 ∧
    r.original &&& 0x707f = 0x13 ∧ r.original / 32768 % 32 = register hi ∧
    r.original / 128 % 32 ≠ register hi := by
  simp only [field] at ok
  split at ok <;> try contradiction
  rename_i eligible
  split at ok
  · rename_i low
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at low
    simp at eligible
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨key,_⟩,code⟩,relax⟩,width⟩,op⟩,source⟩,_⟩,_⟩,dest⟩ := low
    exact ⟨code,width,relax,key,eligible.2,op,source,dest⟩
  split at ok <;> try contradiction
  split at ok <;> contradiction

/-- The only non-continuing operation in the live region reloads
the high register from sp, in either LD or C.LDSP form. -/
theorem restores {hi w} (ok : literal hi w = .restore) :
    w / 128 % 32 = register hi ∧
    (w &&& 0xff07f = 0x13003 ∨ (hi.flags % 2 = 1 ∧ w &&& 0xe003 = 0x6002)) := by
  simp [literal] at ok
  grind

end LinkReference.RiscV.Flow
