import LinkReferenceLoongArchProofs
import LinkReferenceRelaxWidths

/-! Recover control transfers from the final ELF, through optional GOT
bypass, width selection, mandatory padding and instruction materialization. -/
namespace LinkReference.LoongArch
open Arch LinkObjects LinkPlan Relr.Elf

theorem forecasts (j rs) : RiscV.Forecasts (solve j rs) rs := by
  intro choices s ok
  obtain ⟨_,pads,step⟩ := bind_read ok
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,step⟩ := bind_read step
  obtain ⟨_,_,done⟩ := bind_read step
  cases done
  exact ⟨rfl,RiscV.pad_result pads⟩

theorem settled {relax j rs out} (ok : run relax j rs = .ok out) :
    ∃ edits placed choices, RiscV.padding j rs choices = .ok edits ∧
      RiscV.resize edits j = .ok placed ∧
      materialize placed (rs.map (RiscV.moveFixup j edits)) (encode placed ·) = .ok out := by
  obtain ⟨s,best,done⟩ := bind_read ok
  cases done
  obtain ⟨_,_,solved⟩ := (RiscV.width_search (forecasts j rs) _).1 s (congrArg Except.toOption best)
  obtain ⟨edits,pads,step⟩ := bind_read solved
  obtain ⟨placed,resize,step⟩ := bind_read step
  obtain ⟨_,write,step⟩ := bind_read step
  obtain ⟨_,_,done⟩ := bind_read step
  cases done
  exact ⟨_,_,_,pads,resize,write⟩

private theorem retained {j rs next rows use r}
    (ok : direct j rs use = .ok (next,rows)) (mem : r ∈ rs) (kind : control r.code) :
    r ∈ rows := by
  unfold direct at ok
  split at ok
  · cases ok
    exact mem
  obtain ⟨_,_,step⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read step
  cases done
  refine List.mem_map.mpr ⟨r,mem,?_⟩
  have diff : r.code ≠ gotPair := by
    intro eq
    rw [eq] at kind
    contradiction
  simp [diff]

theorem bypass_bound (j rs) : (bypasses j rs).Bounded := by
  intro rows acc limit bound chosen plan result ok
  simp only [bypasses,Option.some.injEq] at bound
  subst limit
  have count : chosen.length ≤ rows.length + acc.length := by
    clear ok
    induction plan with
    | leaf => simp
    | @step o r rows acc result _ _ ih =>
      cases o <;> simp only [RelaxSearch.add,List.length_cons] at * <;> omega
  simp [bypasses,Option.bind_eq_some_iff,Except.toOption] at ok
  obtain ⟨_,_,_,_,_,rfl⟩ := ok
  simpa [bypasses,RelaxSearch.covers] using count

private theorem successful {α : Type} {x : ResultOf α} {a : α}
    (ok : x.toOption = some a) : x = .ok a := by
  cases x <;> simp_all [Except.toOption]

private theorem selected {relax j rs out r} (ok : relocate relax j rs = .ok out)
    (mem : r ∈ rs) (kind : control r.code) :
    ∃ initial rows, r ∈ rows ∧ run relax initial rows = .ok out := by
  unfold relocate at ok
  split at ok
  · rename_i yes
    subst relax
    split at ok
    · rename_i n result found
      cases ok
      obtain ⟨chosen,_,done⟩ := (RelaxSearch.Problem.optimal _ (bypass_bound j rs)
        (eligible j rs)).1 _ found
      simp [bypasses,Option.bind_eq_some_iff] at done
      obtain ⟨initial,rows,step,ran,_⟩ := done
      exact ⟨_,_,retained (successful step) mem kind,successful ran⟩
    exact ⟨_,_,mem,ok⟩
  exact ⟨_,_,mem,ok⟩

def TransferRead (j : Job) (b : ByteArray) (r : Fixup) : Prop :=
  let d := r.destination j - r.place j
  let w := number b (r.file j) 4
  let lo := number b (r.file j+4) 4
  if 64 ≤ r.code ∧ r.code ≤ 66 then
    w/67108864 = r.original/67108864 ∧ branchDelta r.code w = d ∧
      (r.code = 64 → w%1024 = r.original%1024) ∧ (r.code = 65 → w/32%32 = r.original/32%32)
  else if r.width = 8 then
    w%32 = r.original%32 ∧ lo%1024 = r.original/2^32%1024 ∧ callDelta r.code w lo = d
  else
    r.width = 4 ∧ w/67108864 = 20 + r.original/2^32%32 ∧ branchDelta 66 w = d

private theorem fits {code original delta a b} (ok : callPair code original delta = .ok (a,b)) :
    a < 2^32 ∧ b < 2^32 := by
  obtain ⟨_,_,step⟩ := bind_read ok
  obtain ⟨_,_,done⟩ := bind_read step
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at done
  rcases done with ⟨rfl,rfl⟩
  unfold upper
  split <;> omega

theorem transfer_read {arch j b r ws} (file : (image arch j).encode = some b)
    (enc : transfer r (r.place j) (r.destination j) = .ok ws)
    (live : ∀ s ∈ ws, s ∈ sites j.source (oracle j.source.input)) : TransferRead j b r := by
  obtain ⟨_,_,next⟩ := bind_read enc
  simp only [TransferRead,Fixup.file]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at next
  split at next
  · rename_i branchKind
    obtain ⟨w,br,done⟩ := bind_read next
    cases done
    obtain ⟨bound,read⟩ := branch_read br
    rw [ite_eq_left branchKind,word_read file (live _ (by simp)) bound]
    exact read
  rename_i callKind
  rw [ite_eq_right callKind]
  obtain ⟨⟨hi,lo⟩,pair,step⟩ := bind_read next
  have read := call_read pair
  split at step
  · rename_i full
    cases step
    obtain ⟨a,c⟩ := fits pair
    rw [ite_eq_left full,word_read file (live _ (by simp)) a,Nat.add_assoc,
      word_read file (live _ (by simp)) c]
    exact read
  rename_i short
  obtain ⟨_,check,step⟩ := bind_read step
  obtain ⟨w,br,done⟩ := bind_read step
  cases done
  obtain ⟨bound,opcode,delta,_⟩ := branch_read br
  rw [ite_eq_right short,word_read file (live _ (by simp)) bound]
  have width := checked check
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at width
  exact ⟨width.1,by omega,delta⟩

theorem transfer_image {flags relax j rs out b r}
    (linked : (backend flags relax).relocate j rs = .ok out)
    (file : (image (backend flags relax) out).encode = some b)
    (mem : r ∈ rs) (kind : control r.code) :
    ∃ initial edits placed, RiscV.resize edits initial = .ok placed ∧
      layout out = layout placed ∧ TransferRead out b (RiscV.moveFixup initial edits r) := by
  obtain ⟨initial,rows,row,ran⟩ := selected linked mem kind
  obtain ⟨edits,placed,_,_,resize,done⟩ := settled ran
  obtain ⟨input,placement,encoded⟩ := materialized done
  obtain ⟨ws,enc,live⟩ := encoded _ (List.mem_map_of_mem (f := RiscV.moveFixup initial edits) row)
  refine ⟨_,_,_,resize,placement,transfer_read file ?_ live⟩
  have tag : control (RiscV.moveFixup initial edits r).code = true := kind
  rw [encode,ite_eq_left tag] at enc
  simpa only [Fixup.destination,Fixup.winner,Fixup.place,input,placement] using! enc

end LinkReference.LoongArch
