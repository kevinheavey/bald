import EdgeStage
import BaldJoinLayout
import BaldStageEntries
import LayoutStage

/-! Where the parts of an ordinary program lie, in the words of `EdgeStage`: `Sits` and `Rests` follow from stages 83 and 84. -/
open Aeneas Aeneas.Std Result
namespace EdgeParts
open LinkObjects LinkPlan LinkReference BaldStage
open LinkResolve hiding Demand
open EdgeStage (Out)
variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {d : BaldStage.Demand} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses} {g : Plan} {sizes : List Nat}

private theorem fold_or (q : Part → Nat) : ∀ (ps : List Part) (n i : Nat), n.testBit i = true → (ps.foldl (fun f p => f ||| q p) n).testBit i = true := by
  intro ps
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p ps ih => exact fun n i h => ih _ _ (by rw [Nat.testBit_or,h]; rfl)

/-- A part keeps its permission to run when it gets those of its neighbors. -/
theorem joined_code (all : List Part) (ids : List Nat) (p : Part) (c : p.flags.testBit 2 = true) : (Named.joined all ids p).flags.testBit 2 = true := by
  unfold Named.joined
  split
  · exact fold_or _ _ _ _ (by rw [Nat.testBit_or,c]; rfl)
  · exact c

private theorem four (n : Nat) : (n &&& 4 == 4) = n.testBit 2 := by
  have := Nat.and_two_pow n 2
  rw [show (4 : Nat) = 2^2 from rfl,this]
  cases n.testBit 2 <;> rfl

theorem four_ne (n : Nat) : n &&& 4 ≠ 0 ↔ n.testBit 2 = true := by
  have := Nat.and_two_pow n 2
  rw [show (4 : Nat) = 2^2 from rfl,this]
  cases n.testBit 2 <;> simp

/-- The address stage keeps the flags and the type of each section, and at least its size (`LayoutStage.Sited.same`). -/
def Same (s : Sections) (a : Addresses) : Prop :=
  a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val

/-- A part that merging leaves whole lies in its output section, at its address. -/
theorem home {t : Target} (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a)
    {p : Part} (mem : p ∈ t.job.parts) (whole : p.flags &&& 16 = 0 ∨ p.flags &&& 3 ≠ 2) (live : 0 < p.size) :
    ∃ o, a.outputs[(g.place p.block.id).1]? = some o ∧ (p.zeroFill = false → o.sh_type.val ≠ 8) ∧
      (p.flags &&& 4 ≠ 0 → o.flags.val.testBit 2 = true) ∧ o.addr.val ≤ (atId (g.layout a t) p.block.id).address ∧
      (atId (g.layout a t) p.block.id).address + p.size ≤ o.addr.val + o.size.val := by
  -- The part before the entries, with stored zeros or without.
  have there : Named.stored g.stored p ∈ (Named.store t.job g.stored).parts := by
    rw [store_parts]; exact List.mem_map_of_mem mem
  have id_ := stored_id g.stored p
  have alike : (Named.stored g.stored p).size = p.size ∧ (Named.stored g.stored p).flags = p.flags ∧
      (p.zeroFill = false → (Named.stored g.stored p).zeroFill = false) := by
    unfold Named.stored; split <;> simp
  have found : ∃ q ∈ (g.cut t).parts, q.block.id = p.block.id ∧ q.size = p.size ∧ q.flags = p.flags ∧
      (p.zeroFill = false → q.zeroFill = false) := by
    unfold Plan.cut Frames.Audit.cut
    split
    · exact ⟨_,there,id_,alike⟩
    · rename_i some_
      obtain h|divides := merged.divides
      · rw [h] at some_; exact absurd rfl some_
      have alone : g.entries.filter (·.owner == (Named.stored g.stored p).block.id) = [] := by
        refine List.filter_eq_nil_iff.mpr fun e me eq => ?_
        obtain ⟨-,q,mq,own,span⟩ := divides.2.1 e me
        rw [store_parts] at mq
        obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mq
        have eq := (beq_iff_eq.mp eq).symm.trans own
        rw [id_,stored_id] at eq
        obtain rfl := List.inj_on_of_nodup_map unique mem mr eq
        have cut := span.1
        unfold Sharing.eligible at cut
        simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,alike.2.1] at cut
        rcases whole with w|w
        · exact cut.1.1.1.1.1.1.1.1.1 w
        · exact w cut.1.1.1.1.1.1.1.1.2
      let fields := (Named.stored g.stored p).block.sites.map (Entities.move (oracle (Named.store t.job g.stored).source.input) g.entries)
      refine ⟨{Named.stored g.stored p with block.sites := fields},List.mem_flatMap.mpr ⟨_,there,?_⟩,id_,alike⟩
      unfold Entities.parts
      simp only [alone,List.isEmpty_nil,ite_true]
      exact List.mem_singleton.mpr rfl
  obtain ⟨q,mq,id_,size,flags,zero⟩ := found
  have mq' : q ∈ g.parts t := List.mem_append_left _ mq
  obtain ⟨⟨o',here',inside,-,-,kind⟩⟩ := fits arranged merged mq'
  obtain ⟨o,here⟩ : ∃ o, a.outputs[(g.place q.block.id).1]? = some o :=
    ⟨_,List.getElem?_eq_getElem (by rw [same.1]; exact (List.getElem?_eq_some_iff.mp here').1)⟩
  obtain ⟨flags',type',big⟩ := same.2 _ _ _ here' here
  obtain ⟨perm,kind⟩ := kind (size ▸ live)
  rw [← flags'] at perm
  rw [← type'] at kind
  have at_ := at_part (a := a) merged mq'
  rw [id_] at at_
  have base : g.base a q = ⟨q.block.id,o.addr.val + (g.place q.block.id).2,coordinate q (o.offset.val + (g.place q.block.id).2)⟩ := by
    unfold Plan.base; rw [here]
  rw [id_] at here inside base
  refine ⟨o,here,fun z e => ?_,fun c => ?_,?_,?_⟩
  · have := kind.mpr e; rw [zero z] at this; cases this
  · have := joined_code (g.cut t).parts g.joined q (by rw [flags]; exact (four_ne _).mp c)
    unfold partPermissions access at perm
    rw [four,four,this] at perm
    cases h : o.flags.val.testBit 2
    · rw [h] at perm; simp only [ite_true,Bool.false_eq_true,ite_false] at perm; split at perm <;> split at perm <;> omega
    · rfl
  · rw [at_,base]; exact Nat.le_add_right ..
  · rw [at_,base]; show o.addr.val + _ + _ ≤ _; omega

private theorem three (n : Nat) : n &&& 3 = (n &&& 1) + 2 * (n >>> 1 &&& 1) := by
  rw [show (3 : Nat) = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.and_one_is_mod,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  omega

variable {j : Job} {t : Target} {after : List Out}

/-- What the output sections have to be like: one with a part of the image has a place in memory, which is among `after`. -/
def Kept (a : Addresses) (g : Plan) (t : Target) (after : List Out) : Prop :=
  ∀ p ∈ t.job.parts, 0 < p.size → ¬(isTls p.flags = true ∧ p.zeroFill = true) → ∀ o, a.outputs[(g.place p.block.id).1]? = some o →
    o ∈ after ∧ LayoutStage.Takes o

/-- **Writable data lies in its output section.** -/
theorem sits (is : t.job = Named.unframed j) (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) (kept : Kept a g t after) :
    EdgeStage.Sits j (g.layout a t) after := by
  intro p mp ⟨perm,live,tls,unwind⟩
  have mem : p ∈ t.job.parts := by rw [is]; exact List.mem_filter.mpr ⟨mp,by rw [unwind]; rfl⟩
  have writable : p.flags &&& 3 ≠ 2 := by
    rw [three]
    unfold partPermissions at perm
    have : p.flags &&& 1 = 1 := by
      by_contra no
      rw [show (p.flags &&& 1 == 1) = false from beq_eq_false_iff_ne.mpr no] at perm
      simp only [Bool.false_eq_true,ite_false] at perm
      split at perm <;> omega
    omega
  obtain ⟨o,here,data,-,low,high⟩ := home unique arranged merged same mem (.inr writable) live
  obtain ⟨among,takes⟩ := kept p mem live (by rw [tls]; simp) o here
  exact ⟨o,among,takes.1,takes.2,fun z e => data z (congrArg UScalar.val e),low,high⟩

/-- **So do the parts that merging leaves whole.** -/
theorem rests (is : t.job = Named.unframed j) (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) (kept : Kept a g t after) :
    EdgeStage.Rests j (g.layout a t) after := by
  intro p mp own
  unfold Named.rests at own
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at own
  obtain ⟨⟨⟨live,whole⟩,unwind⟩,own⟩ := own
  have mem : p ∈ t.job.parts := by rw [is]; exact List.mem_filter.mpr ⟨mp,by rw [unwind]; rfl⟩
  obtain ⟨o,here,-,code,low,high⟩ := home unique arranged merged same mem (.inl whole) live
  obtain ⟨among,takes⟩ := kept p mem live (fun ⟨x,y⟩ => by rw [x,y] at own; cases own) o here
  refine ⟨o,among,takes.1,takes.2,fun c e => ?_,low,high⟩
  have e := congrArg UScalar.val e
  rw [UScalar.val_and] at e
  exact (four_ne _).mpr (code c) e

#print axioms home
#print axioms sits
#print axioms rests
end EdgeParts
