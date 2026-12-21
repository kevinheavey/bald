import LinkReferenceRiscVGotProofs

/-! Read BRANCH, JAL, RVC_BRANCH and RVC_JUMP from the final file.
A RELAX hint may narrow JAL only when the link register is x0. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkPlan Relr.Elf

def ControlResult (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let delta := branchTarget j r - r.place j
  let rd := r.original / 128 % 32
  let w := number b (r.file j) 4
  let h := number b (r.file j) 2
  let jump := h / 8192 = 5 ∧ h % 4 = 1 ∧ cjDelta h = delta
  match r.code with
  | 16 => w % 128 = 0x63 ∧ w / 4096 % 8192 = r.original / 4096 % 8192 ∧ branchDelta w = delta
  | 44 => h % 4 = 1 ∧ h / 8192 = r.original / 8192 ∧
      h / 128 % 8 = r.original / 128 % 8 ∧ cbDelta h = delta
  | 45 => jump
  | 17 => if r.width = 2 then rd = 0 ∧ jump
    else w % 4096 = 111 + rd*128 ∧ jalDelta w = delta
  | _ => False

private theorem branch_bound {inst delta w} (ok : branch inst delta = .ok w) : w < 2^32 := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read more
  cases done
  simp only [Nat.reducePow]
  omega

private theorem cb_bound {inst delta w} (ok : cb inst delta = .ok w) :
    w < 2^16 ∧ w % 4 = 1 := by
  obtain ⟨_,test,more⟩ := bind_read ok
  have limits := checked test
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at limits
  obtain ⟨_,_,done⟩ := bind_read more
  cases done
  omega

theorem control_read {arch j b align r ws} (ok : (image arch j).encode = some b)
    (kind : r.code = 16 ∨ r.code = 17 ∨ r.code = 44 ∨ r.code = 45)
    (enc : control align j r = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) : ControlResult j b r := by
  obtain ⟨_,_,more⟩ := bind_read enc
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,next⟩ := bind_read more
  unfold ControlResult
  dsimp only [Fixup.file]
  rcases kind with h|h|h|h <;> simp [h] at next ⊢
  · obtain ⟨w,br,done⟩ := bind_read next
    cases done
    rw [word_read ok (live _ (by simp)) (branch_bound br)]
    exact branch_read br
  · obtain ⟨_,_,next⟩ := bind_read next
    have rd : r.original % 2^32 / 128 % 32 = r.original / 128 % 32 := by omega
    split at next
    · rename_i narrow
      obtain ⟨_,reg,more⟩ := bind_read next
      obtain ⟨w,br,done⟩ := bind_read more
      cases done
      have bits := cj_read br
      rw [ite_eq_left narrow,half_read ok live (by omega),← rd]
      exact ⟨beq_iff_eq.mp (checked reg),bits⟩
    rename_i wide
    obtain ⟨w,br,done⟩ := bind_read next
    cases done
    obtain ⟨fits,bits⟩ := jal_read (by omega) br
    rw [ite_eq_right wide,word_read ok (live _ (by simp)) fits,← rd]
    exact bits
  · obtain ⟨w,br,done⟩ := bind_read next
    cases done
    obtain ⟨fits,op⟩ := cb_bound br
    rw [half_read ok live fits]
    exact ⟨op,cb_read br⟩
  obtain ⟨_,_,more⟩ := bind_read next
  obtain ⟨w,br,done⟩ := bind_read more
  cases done
  have bits := cj_read br
  rw [half_read ok live (by omega)]
  exact bits

/-- Start with selection of the RV64 backend. Both the original
and rewritten GOT plans use the final, reflowed branch coordinates. -/
theorem control_image {objects relax gp arch initial rs out b r}
    (picked : choose objects relax gp = .ok arch)
    (linked : arch.relocate initial rs = .ok out)
    (file : (image arch out).encode = some b)
    (row : r ∈ rs) (kind : r.code = 16 ∨ r.code = 17 ∨ r.code = 44 ∨ r.code = 45) :
    ∃ k result last edits placed,
      ((k = initial ∧ result = rs) ∨
        (relax = true ∧ ∃ use, GotRelax.direct initial rs use = .ok (k,result))) ∧
      padding k result last = .ok edits ∧ resize edits k = .ok placed ∧
      last.filterMap (widen k placed edits) = last ∧
      layout out = layout placed ∧ ControlResult out b (moveFixup k edits r) := by
  obtain ⟨_,_,next⟩ := bind_read picked
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,_,chosen⟩ := bind_read next
  cases chosen
  obtain ⟨k,result,plan,done⟩ := GotRelax.selected (GotRelax.preserves _ _ _) linked
  have mem : r ∈ result := by
    rcases plan with ⟨_,rfl⟩ | ⟨_,_,direct⟩
    · exact row
    exact GotRelax.retained direct row (by omega)
  obtain ⟨last,edits,placed,pads,resized,stable,done⟩ := settled done
  obtain ⟨input,placement,encoded⟩ := materialized done
  obtain ⟨ws,enc,live⟩ := encoded _ (List.mem_map_of_mem (f := moveFixup k edits) mem)
  refine ⟨k,result,last,edits,placed,plan,pads,resized,stable,placement,?_⟩
  let flags := (objects.map fun b => number b 48 4).foldl (· ||| ·) 0
  apply control_read (r := moveFixup k edits r) (align := if flags % 2 == 1 then 2 else 4) file kind _ live
  have branch : ((moveFixup k edits r).code == 16 || (moveFixup k edits r).code == 17 ||
      (moveFixup k edits r).code == 44 || (moveFixup k edits r).code == 45) = true := by
    change (r.code == 16 || r.code == 17 || r.code == 44 || r.code == 45) = true
    rcases kind with h|h|h|h <;> simp [h]
  have skip : ¬ ((moveFixup k edits r).code == 18 || (moveFixup k edits r).code == 19) = true := by
    change ¬ (r.code == 18 || r.code == 19) = true
    rcases kind with h|h|h|h <;> simp [h]
  rw [encode,ite_eq_right skip,ite_eq_left branch] at enc
  simpa only [control,targetOK,branchTarget,unresolvedWeak,Fixup.destination,
    Fixup.winner,Fixup.place,input,placement] using! enc

end LinkReference.RiscV
