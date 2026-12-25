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

/-- A part keeps its permissions when it gets those of its neighbors. -/
theorem joined_bit (i : Nat) (all : List Part) (ids : List Nat) (p : Part) (c : p.flags.testBit i = true) : (Named.joined all ids p).flags.testBit i = true := by
  unfold Named.joined
  split
  · exact fold_or _ _ _ _ (by rw [Nat.testBit_or,c]; rfl)
  · exact c

private theorem four (n : Nat) : (n &&& 4 == 4) = n.testBit 2 := by
  have := Nat.and_two_pow n 2
  rw [show (4 : Nat) = 2^2 from rfl,this]
  cases n.testBit 2 <;> rfl

private theorem odd (n : Nat) : (n &&& 1 == 1) = n.testBit 0 := by
  have := Nat.and_two_pow n 0
  rw [show (1 : Nat) = 2^0 from rfl,this]
  cases n.testBit 0 <;> rfl

theorem four_ne (n : Nat) : n &&& 4 ≠ 0 ↔ n.testBit 2 = true := by
  have := Nat.and_two_pow n 2
  rw [show (4 : Nat) = 2^2 from rfl,this]
  cases n.testBit 2 <;> simp

/-- The flag of thread-local sections. -/
theorem tls_bit (n : Nat) : isTls n = n.testBit 10 := by
  unfold isTls
  rw [show (0x400 : Nat) = 2^10 from rfl,Nat.and_two_pow]
  cases n.testBit 10 <;> rfl

/-- The address stage keeps the flags and the type of each section, and at least its size (`LayoutStage.Sited.same`). -/
def Same (s : Sections) (a : Addresses) : Prop :=
  a.outputs.length = s.outputs.length ∧ ∀ (k : Nat) o o', s.outputs[k]? = some o → a.outputs[k]? = some o' →
    o'.flags = o.flags ∧ o'.sh_type = o.sh_type ∧ o.size.val ≤ o'.size.val

/-- A part that merging leaves whole lies in its output section, at its address. -/
theorem home {t : Target} (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a)
    {p : Part} (mem : p ∈ t.job.parts) (whole : p.flags &&& 16 = 0 ∨ p.flags &&& 3 ≠ 2) (live : 0 < p.size) :
    ∃ o, a.outputs[(g.place p.block.id).1]? = some o ∧ (isTls p.flags = false → LayoutStage.Takes o) ∧ (p.zeroFill = false → o.sh_type.val ≠ 8) ∧
      (p.flags &&& 4 ≠ 0 → o.flags.val.testBit 2 = true) ∧ (p.flags.testBit 0 = true → o.flags.val.testBit 0 = true) ∧ o.addr.val ≤ (atId (g.layout a t) p.block.id).address ∧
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
  obtain ⟨⟨o',here',inside,-,-,kind⟩,memory⟩ := fits arranged merged mq'
  obtain ⟨on,own⟩ := memory _ here'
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
  refine ⟨o,here,fun plain => ⟨flags' ▸ on,fun ⟨x,_⟩ => ?_⟩,fun z e => ?_,fun c => ?_,fun c => ?_,?_,?_⟩
  · rw [flags,plain,← flags',tls_bit,x] at own; cases own
  · have := kind.mpr e; rw [zero z] at this; cases this
  · have := joined_bit 2 (g.cut t).parts g.joined q (by rw [flags]; exact (four_ne _).mp c)
    unfold partPermissions access at perm
    rw [four,four,this] at perm
    cases h : o.flags.val.testBit 2
    · rw [h] at perm; simp only [ite_true,Bool.false_eq_true,ite_false] at perm; split at perm <;> split at perm <;> omega
    · rfl
  · have := joined_bit 0 (g.cut t).parts g.joined q (by rw [flags]; exact c)
    unfold partPermissions access at perm
    rw [odd,odd,this] at perm
    cases h : o.flags.val.testBit 0
    · rw [h] at perm; simp only [ite_true,Bool.false_eq_true,ite_false] at perm; split at perm <;> split at perm <;> omega
    · rfl
  · rw [at_,base]; exact Nat.le_add_right ..
  · rw [at_,base]; show o.addr.val + _ + _ ≤ _; omega

private theorem three (n : Nat) : n &&& 3 = (n &&& 1) + 2 * (n >>> 1 &&& 1) := by
  rw [show (3 : Nat) = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.and_one_is_mod,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  omega

variable {j : Job} {t : Target} {after : List Out}

/-- `after` has every output section that takes memory. -/
def Kept (a : Addresses) (after : List Out) : Prop := ∀ o ∈ a.outputs, LayoutStage.Takes o → o ∈ after

/-- **Writable data lies in its output section.** What belongs to `.bss` by its name lies there, and nothing else does (`called`). -/
theorem sits (is : t.job = Named.unframed j) (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) (kept : Kept a after)
    (called : ∀ p ∈ t.job.parts, 0 < p.size → ∀ o, a.outputs[(g.place p.block.id).1]? = some o →
      (Named.outputName p.name = LinkReserved.ascii ".bss" ↔ EdgeStage.bss_ o)) :
    EdgeStage.Sits j (g.layout a t) after := by
  intro p mp ⟨perm,live,tls,unwind⟩
  have mem : p ∈ t.job.parts := by rw [is]; exact List.mem_filter.mpr ⟨mp,by rw [unwind]; rfl⟩
  have one : p.flags &&& 1 = 1 := by
    unfold partPermissions at perm
    by_contra no
    rw [show (p.flags &&& 1 == 1) = false from beq_eq_false_iff_ne.mpr no] at perm
    simp only [Bool.false_eq_true,ite_false] at perm
    split at perm <;> omega
  have writable : p.flags &&& 3 ≠ 2 := by rw [three]; omega
  obtain ⟨o,here,takes,data,-,w,low,high⟩ := home unique arranged merged same mem (.inr writable) live
  have takes := takes tls
  exact ⟨o,kept o (List.mem_of_getElem? here) takes,takes.1,takes.2,w (by rw [← odd,one]; rfl),fun z e => data z (congrArg UScalar.val e),
    called p mem live o here,low,high⟩

/-- **So do the parts that merging leaves whole.** An ordinary program has no thread-local ones (`lone`). -/
theorem rests (is : t.job = Named.unframed j) (lone : ∀ p ∈ t.job.parts, isTls p.flags = false) (unique : (t.job.parts.map (·.block.id)).Nodup)
    (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (same : Same s a) (kept : Kept a after) :
    EdgeStage.Rests j (g.layout a t) after := by
  intro p mp own
  unfold Named.rests at own
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at own
  obtain ⟨⟨⟨live,whole⟩,unwind⟩,-⟩ := own
  have mem : p ∈ t.job.parts := by rw [is]; exact List.mem_filter.mpr ⟨mp,by rw [unwind]; rfl⟩
  obtain ⟨o,here,takes,-,code,-,low,high⟩ := home unique arranged merged same mem (.inl whole) live
  have takes := takes (lone p mem)
  refine ⟨o,kept o (List.mem_of_getElem? here) takes,takes.1,takes.2,fun c e => ?_,low,high⟩
  have e := congrArg UScalar.val e
  rw [UScalar.val_and] at e
  exact (four_ne _).mpr (code c) e

/-- The numbered sections with memory are those that the layout went through. -/
theorem keeps {outs outs' : Slice LoadStage.Step.Section} {order : Slice LoadBody.Id} {ss ss' : List LoadStage.Step.Section}
    (n : LayoutStage.Numbered outs outs' order ss ss') (flags : ∀ (k : Nat) s s', outs.val[k]? = some s → outs'.val[k]? = some s' → s'.flags = s.flags)
    (is : a.outputs = outs'.val.map LoadStage.staged) : Kept a (ss'.map LoadStage.staged) := by
  intro o mem takes
  rw [is] at mem
  obtain ⟨s',ms,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp ms
  obtain ⟨s,was⟩ : ∃ s, outs.val[k]? = some s :=
    ⟨_,List.getElem?_eq_getElem (by rw [← n.others.1]; exact (List.getElem?_eq_some_iff.mp here).1)⟩
  obtain ⟨i,-,-,at_⟩ := n.at (n.whole k s was (by rw [← flags k s s' was here]; exact takes.1))
  exact List.mem_map_of_mem (List.mem_of_getElem? (at_.trans here))

/-- A part of the cut job comes from a part of the job with the same flags. -/
theorem source {t : Target} {q : Part} (mem : q ∈ (g.cut t).parts) : ∃ p ∈ t.job.parts, q.flags = p.flags := by
  have old {q : Part} (mq : q ∈ (Named.store t.job g.stored).parts) : ∃ p ∈ t.job.parts, q.flags = p.flags := by
    rw [store_parts] at mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    exact ⟨p,mp,by unfold Named.stored; split <;> rfl⟩
  unfold Plan.cut Frames.Audit.cut at mem
  split at mem
  · exact old mem
  · obtain ⟨r,mr,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,mp,is⟩ := old mr
    refine ⟨p,mp,Eq.trans ?_ is⟩
    unfold Entities.parts at here
    dsimp only at here
    split at here
    · obtain rfl := List.mem_singleton.mp here; rfl
    · obtain ⟨e,-,rfl⟩ := List.mem_map.mp here; rfl

/-- **The fields `aligned`, `carried` and `apart` of `Addressed`.** The output section of each part takes memory. -/
theorem spots (lone : ∀ p ∈ t.job.parts, isTls p.flags = false) (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (sited : LayoutStage.Sited s.outputs a) :
    (∀ p ∈ (g.cut t).parts, ∀ o, a.outputs[(g.place p.block.id).1]? = some o →
      o.addr.val % max 1 o.align.val = 0 ∧ o.addr.val + o.size.val < 2^47) ∧
    (∀ p ∈ (g.cut t).parts, 0 < p.size → ∀ o, a.outputs[(g.place p.block.id).1]? = some o → ∃ h ∈ a.loads, Carries o h) ∧
    ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts, (g.place p.block.id).1 ≠ (g.place q.block.id).1 →
      ∀ o o', a.outputs[(g.place p.block.id).1]? = some o → a.outputs[(g.place q.block.id).1]? = some o' →
        o.addr.val + o.size.val ≤ o'.addr.val ∨ o'.addr.val + o'.size.val ≤ o.addr.val := by
  have takes {p : Part} (mem : p ∈ (g.cut t).parts) {o} (here : a.outputs[(g.place p.block.id).1]? = some o) :
      LayoutStage.Takes o ∧ p.size ≤ o.size.val := by
    obtain ⟨⟨x,was,inside,-⟩,memory⟩ := fits arranged merged (List.mem_append_left _ mem)
    obtain ⟨on,own⟩ := memory _ was
    obtain ⟨flags,-,big,-⟩ := sited.same.2 _ _ _ was here
    obtain ⟨r,mr,is⟩ := source mem
    refine ⟨⟨by rw [flags]; exact on,fun ⟨y,_⟩ => ?_⟩,by omega⟩
    rw [is,lone r mr,← flags,tls_bit,y] at own; cases own
  refine ⟨fun p mp o here => sited.aligned o (List.mem_of_getElem? here) (takes mp here).1,fun p mp live o here => ?_,
    fun p mp q mq ne o o' here here' => sited.apart _ _ o o' ne here here' (takes mp here).1 (takes mq here').1⟩
  obtain ⟨yes,big⟩ := takes mp here
  exact sited.carried o (List.mem_of_getElem? here) yes (by omega)

#print axioms keeps
#print axioms spots
#print axioms home
#print axioms sits
#print axioms rests
end EdgeParts
