import LinkReferenceAArch64Dispatch
import LinkReferenceArchOutput

/-! Dispatch changes only the address of the test. Its relocation,
condition and registers survive. Both additional B instructions in
the file target the intended offsets, without using the link register. -/
namespace LinkReference.AArch64.Dispatch
open Arch LinkObjects LinkPlan Relr.Elf

theorem routed {p q : InputPlan} {owners : List Nat} {i stop : Nat} {r : Fixup}
    (ok : dispatch p owners = .ok q) (atRow : p.rows[i]? = some r)
    (front : r.leadingEnd = some stop) (chosen : owners.contains r.owner = true) :
    ∃ t ∈ q.rows, t.owner = r.owner ∧ t.code = r.code ∧ t.original = r.original ∧
      t.operand = r.operand ∧ t.addend = r.addend ∧ t.offset+8 ≤ stop ∧
      ∃ writes, transfer r.owner r.offset t.offset = .ok writes ∧
        ∀ s ∈ writes, s ∈ sites q.job.source (oracle q.job.source.input) := by
  obtain ⟨pairs,plan,next⟩ := bind_read ok
  obtain ⟨j,placed,done⟩ := bind_read next
  cases done
  obtain ⟨n,slot⟩ := List.mem_iff_getElem?.mp (List.mk_mem_indexed_iff_getElem?.mpr atRow)
  obtain ⟨⟨t,ws⟩,inside,step⟩ := (read_slots plan).2 n _ slot
  have found := List.mem_of_getElem? inside
  have writes := (installed placed).2.2
  refine ⟨t,List.mem_map_of_mem found,?_⟩
  simp only [route,front,chosen,Bool.not_true,Bool.false_eq_true,ite_false] at step
  obtain ⟨_,size,next⟩ := bind_read step
  obtain ⟨_,sent,done⟩ := bind_read next
  cases done
  have bound := checked size
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
  exact ⟨rfl,rfl,rfl,rfl,rfl,bound.1.2,_,sent,
    fun s mem => writes s (List.mem_flatMap.mpr ⟨_,found,mem⟩)⟩

theorem transfer_read {arch j b owner site test ws} (file : (image arch j).encode = some b)
    (ok : transfer owner site test = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) :
    let base := (atId (layout j) owner).file
    let entry := number b (base+site) 4
    let back := number b (base+(test+4)) 4
    entry / 67108864 = 5 ∧ back / 67108864 = 5 ∧
      ↑site + branchDelta entry = (test : Int) ∧
      ↑test + 4 + branchDelta back = (site : Int) + 4 := by
  obtain ⟨a,go,next⟩ := bind_read ok
  obtain ⟨b,ret,last⟩ := bind_read next
  cases last
  obtain ⟨op1,d1⟩ := branch_read go
  obtain ⟨op2,d2⟩ := branch_read ret
  dsimp only
  rw [word_read file (live (word owner site a) (by simp)) (by omega),
    word_read file (live (word owner (test+4) b) (by simp)) (by omega),d1,d2]
  exact ⟨op1,op2,by omega,by omega⟩

end LinkReference.AArch64.Dispatch
