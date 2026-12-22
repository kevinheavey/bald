import LinkReferenceRiscVReturn
import LinkReferenceRiscVProofs
import LinkReferenceArchProofs

/-! Every accepted gap reaches the original successor from the end
of the edited caller. No bridge changes a register, a function extent
or any other input's placement. -/
namespace LinkReference.RiscV.Returns
open Arch LinkObjects LinkPlan Relr.Elf

/-- The scan starts after a real input continuation. No later
returning call or conditional branch in the input can be missed
because its relocation happened to be listed first. -/
theorem last_resume {p rs} (ok : sequential p rs) :
    ∃ r ∈ rs, r.owner = p.block.id ∧ resumes r ∧
      (∀ t ∈ rs, t.owner = p.block.id → resumes t → t.offset+t.width ≤ r.offset+r.width) ∧
      Stream.all p rs (r.offset+r.width) nextField (fun _ => fallsThrough) := by
  simp only [sequential] at ok
  split at ok
  · contradiction
  rename_i start last
  obtain ⟨mem,bound⟩ := List.max?_eq_some_iff.mp last
  obtain ⟨r,row,rfl⟩ := List.mem_map.mp mem
  simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at row
  refine ⟨r,row.1,row.2.1,row.2.2,?_,ok⟩
  intro t mt owner valid
  apply bound _ (List.mem_map_of_mem (a := t) ?_)
  simp [mt,owner,valid]

theorem endpoint {align l pairs left right id n}
    (ok : distance align l pairs (left,right) = .ok (id,n)) :
    id = left ∧ ∃ a b, (a,b) ∈ pairs ∧ a.part.block.id = left ∧ b.part.block.id = right ∧
      (atId l left).address + a.part.size + n = (atId l right).address ∧
      (n = 0 ∨ Packing.roundTo (Flow.alignment a b) ((atId l left).address + a.part.size) =
        (atId l right).address) := by
  unfold distance at ok
  split at ok <;> try contradiction
  rename_i a b found
  have pair := List.mem_of_find?_eq_some found
  have ids := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq] at ids
  dsimp only at ok
  split at ok
  · rename_i eq
    cases ok
    exact ⟨rfl,a,b,pair,ids.1,ids.2,by simpa using eq,Or.inl rfl⟩
  obtain ⟨_,check,done⟩ := bind_read ok
  have h := checked check
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  cases done
  exact ⟨rfl,a,b,pair,ids.1,ids.2,by omega,Or.inr h.2⟩

theorem layout_same {align paths j l out} (ok : complete align paths j l = .ok out) :
    layout out = layout j := by
  unfold complete at ok
  split at ok
  · cases ok
    rfl
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,check,done⟩ := bind_read ok
  cases done
  exact of_decide_eq_true (checked check)

/-- Every width assignment accepted by the solver admits the
required boundary transfers without another placement change. -/
theorem feasible_layout {align j rs choices s}
    (ok : solve align j rs choices = .ok s) :
    ∃ out, complete align (edges j rs false) s.output (layout s.output) = .ok out ∧
      layout out = layout s.output := by
  obtain ⟨_,_,step⟩ := bind_read ok
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨job,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,safe,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,done⟩ := bind_read step
  cases done
  simp only [feasible] at safe
  split at safe
  · rename_i empty
    exact ⟨job,by simp [complete,empty,pure,Except.pure],rfl⟩
  obtain ⟨out,encoded,_⟩ := bind_read safe
  exact ⟨out,encoded,layout_same encoded⟩

theorem bridge_image {arch j b} {gaps : List (Nat × Nat)} {p placed : Part} {n : Nat}
    (imageOK : (image arch j).encode = some b)
    (gap : gaps.lookup p.block.id = some n) (positive : 0 < n)
    (ok : bridge gaps p = .ok placed)
    (live : ∀ s ∈ placed.block.sites, s ∈ sites j.source (oracle j.source.input)) :
    let pos := (atId (layout j) p.block.id).file + p.size
    let w := number b pos 4
    placed.labels = p.labels ∧
      ((n = 2 ∧ number b pos 2 = 1) ∨ (n = 4 ∧ w = 0x13) ∨
        (w % 4096 = 0x6f ∧ jalDelta w = n)) := by
  simp only [bridge,gap,show (n == 0) = false by simp; omega,Bool.false_eq_true,ite_false] at ok
  dsimp only
  split at ok
  · rename_i two
    have eq := beq_iff_eq.mp two
    cases ok
    refine ⟨rfl,.inl ⟨eq,half_read imageOK (fun s h => live s ?_) (by decide)⟩⟩
    exact List.mem_append_left _ h
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨rfl,.inr (.inl ⟨beq_iff_eq.mp h,word_read imageOK (live _ ?_) (by decide)⟩)⟩
    simp
  obtain ⟨w,enc,done⟩ := bind_read ok
  cases done
  have hit := live (word p.block.id p.size w) (by simp)
  obtain ⟨fits,rd,delta⟩ := jal_read (by decide) enc
  rw [word_read imageOK hit fits]
  exact ⟨rfl,.inr (.inr ⟨rd,delta⟩)⟩

end LinkReference.RiscV.Returns
