import LinkArchivePlan

/-! The claim about whole links is about this one. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def inputOf (r : ResultOf (LinkResolve.Input × List Part × List Absolute)) : LinkResolve.Input × List Part × List Absolute := match r with | .ok x => x | .error _ => (⟨[],[],.lazy⟩,[],[])
evaluated decoding : ResultOf (LinkResolve.Input × List Part × List Absolute) := decodeWith [obj] [memb] j1.options .reference
evaluated decoded : LinkResolve.Input × List Part × List Absolute := inputOf decoding
theorem decodes : decodeWith [obj] [memb] j1.options .reference = .ok decoded := by rw [decoding_is,← decoded_is]; rfl
theorem members {ms} (h : archiveGroup 1 [.regular lib] .reference = .ok ms) : ms = [memb] := by
  have k : archiveGroup 1 [.regular lib] .reference = .ok [memb] := by cbv
  exact (Except.ok.inj (k.symm.trans h)).symm
evaluated chosen : List LinkResolve.Object := LinkResolve.select decoded.1
evaluated first : ResultOf Objects.FileInfo := Objects.readInfoAs 8 1 obj
evaluated second : ResultOf Objects.FileInfo := Objects.readInfoAs 8 1 memb

/-- The file has one section in memory, `.text`. -/
def Plain (b : ByteArray) : Bool := match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => f.sections.toList.all (fun s => s.flags &&& 2 == 0 || s.flags == 6 && s.kind == 1 && s.index == 1) &&
    match f.sections[Objects.sectionNames b]? with
    | none => false
    | some t => match Objects.nameAt b t (number b (number b 40 8 + 64*1) 4) with
      | .ok n => n == LinkReserved.ascii ".text"
      | .error _ => false
theorem plain_obj : Plain obj = true := by cbv
theorem plain_memb : Plain memb = true := by cbv
theorem contribution {i : LinkResolve.Input} {x : Contribution} {bs : List ByteArray} (plain : ∀ b ∈ bs, Plain b = true) (h : Contributes bs i x) :
    x.name = LinkReserved.ascii ".text" ∧ x.header.flags = 6 ∧ x.header.kind = 1 := by
  obtain ⟨k,b,f,t,_,file,read,mem,flags,names,name,_⟩ := h
  have p := plain b (List.mem_of_getElem? file)
  unfold Plain at p
  simp only [read,names,Bool.and_eq_true,List.all_eq_true] at p
  have q := p.1 x.header (Array.mem_toList_iff.mpr mem)
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at q
  obtain ⟨⟨fl,kind⟩,index⟩ := q.resolve_left flags
  have r := p.2
  rw [index] at name
  rw [name] at r
  exact ⟨beq_iff_eq.mp r,fl,kind⟩
theorem comparable {inputs i ps a ms} (h : archiveGroup 1 [.regular lib] .reference = .ok ms) (d : decodeWith [obj] ms j1.options .reference = .ok (i,ps,a)) :
    Comparable files inputs req .reference ms i ps := by
  cases members h
  have e := Except.ok.inj (decodes.symm.trans d)
  obtain rfl : decoded.1 = i := congrArg (·.1) e
  obtain rfl : decoded.2.1 = ps := congrArg (·.2.1) e
  clear e d
  have sel : LinkResolve.select decoded.1 = chosen := chosen_is
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sel]; decide +kernel
  · have c := fun {x} => contribution (i := decoded.1) (x := x) (bs := [obj,memb]) (by simp [plain_obj,plain_memb])
    have n : Named.outputName (LinkReserved.ascii ".text") = LinkReserved.ascii ".text" := by decide +kernel
    refine ⟨fun x y hx hy _ => ?_,fun x y hx hy _ => ?_,fun x hx o => ?_,fun x y hx hy _ _ _ => ?_,fun x hx o => ?_,fun x hx t => ?_,fun x hx t => ?_⟩
    all_goals obtain ⟨index_step,f1,k1⟩ := c hx
    · obtain ⟨member_step,f2,k2⟩ := c hy; unfold Contribution.access; rw [index_step,f1,member_step,f2]; decide +kernel
    · obtain ⟨member_step,f2,k2⟩ := c hy; rw [f1,f2]
    · rw [f1]; decide
    · obtain ⟨member_step,f2,k2⟩ := c hy; unfold Contribution.access; rw [index_step,f1,member_step,f2]; decide +kernel
    · rw [index_step] at o; exact absurd o (by decide +kernel)
    · rw [index_step] at t; exact absurd t (by unfold Traced; decide +kernel)
    · rw [index_step] at t; exact absurd t (by decide +kernel)
  · have none_ : ∀ q ∈ decoded.2.1, q.block.unwind = false := by decide +kernel
    exact fun p _ _ x _ t _ q hq u => absurd (none_ q hq) (by rw [u]; decide)
  · have none_ : ∀ q ∈ decoded.2.1, q.flags &&& 16 = 0 := by decide +kernel
    exact fun e _ p hp _ => none_ p hp
  · rintro ⟨o,ho,r,hr,strong,missing,_⟩
    rw [sel] at ho missing
    have all : ∀ o ∈ chosen, ∀ r ∈ o.refs, ∃ x ∈ chosen, LinkResolve.provides r.key x = true := by decide +kernel
    obtain ⟨x,hx,p⟩ := all o ho r hr
    exact absurd p (by rw [missing x hx]; decide)
  · rintro ⟨x,hx,a,ha,_,_,_,_,_,_,_,_,_,_,weak,_⟩
    rw [sel] at hx
    have all : ∀ o ∈ chosen, ∀ d ∈ o.defs, d.weak = false := by decide +kernel
    exact absurd weak (by rw [all x hx a ha]; decide)
  · unfold Unassigned Assigned
    rw [sel]
    decide +kernel
  · unfold Lasting
    rw [sel]
    decide +kernel

theorem words_ : (Command.expand .gnu 16 args : Snapshot _).run files = .ok ["-static","-o","out","c.o","lib.a"] := by kernel_rfl
theorem leveled : levels ["-static","-o","out","c.o","lib.a"] := by
  have no : ∀ w ∈ ["-static","-o","out","c.o","lib.a"], w.startsWith "-O" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  exact fun w hw o => absurd o (by rw [no w hw]; decide)
theorem plugged : plugins ["-static","-o","out","c.o","lib.a"] := by
  have one : ∀ w ∈ ["-static","-o","out","c.o","lib.a"], w.startsWith "-plugin-opt" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  have two : ∀ w ∈ ["-static","-o","out","c.o","lib.a"], w.startsWith "--plugin-opt" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  exact fun w hw o => o.elim (fun o => absurd o (by rw [one w hw]; decide)) fun o => absurd o (by rw [two w hw]; decide)
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have g : stateOf.job.given = ["--static","--output"] := by kernel_rfl
  rw [g]; decide +kernel
/-- The claim is about this link, whose last input is an archive that it needs. -/
theorem asks : Asks files args ⟨.ordinary,req,false,[0]⟩ := by
  have run {α : Type} {x : Snapshot α} {r} (h : go x files = r) : x.run files = r := (go_is x files).symm.trans h
  have f : stateOf.job.frameHeader = false := by kernel_rfl
  have flat : Flat src.files := by rw [inputs]; intro ys h; simp at h
  rw [← f]
  refine Asks.intro words_ leveled plugged (run interprets) given (by kernel_rfl) (job_ ▸ run go_sources) flat (job_ ▸ run prepares) rfl (by kernel_rfl) (by kernel_rfl) ?_
  exact fun ms i ps a h d => comparable h d

#print axioms asks
end LinkArchive
