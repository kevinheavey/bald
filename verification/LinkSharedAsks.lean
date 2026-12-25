import LinkSharedPlan

/-! The claim about whole links is about the two objects of `LinkShared`, too. -/
namespace LinkShared.Run
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def inputOf (r : ResultOf (LinkResolve.Input × List Part × List Absolute)) : LinkResolve.Input × List Part × List Absolute :=
  match r with | .ok x => x | .error _ => (⟨[],[],.lazy⟩,[],[])
evaluated decoding : ResultOf (LinkResolve.Input × List Part × List Absolute) := decodeWith [one,two] [] j1.options .reference
evaluated decoded : LinkResolve.Input × List Part × List Absolute := inputOf decoding
theorem decodes : decodeWith [one,two] [] j1.options .reference = .ok decoded := by rw [decoding_is,← decoded_is]; rfl
evaluated chosen : List LinkResolve.Object := LinkResolve.select decoded.1

/-- Name, flags, size and type of the sections that take memory. -/
def rows : List (List Nat × Nat × Nat × Nat) := [(LinkReserved.ascii ".text",6,1,1),(LinkReserved.ascii ".data",3,1,1),(LinkReserved.ascii ".bss",3,1,8),
  (LinkReserved.ascii ".bss",3,0,8)]
def Plain (b : ByteArray) : Bool := match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => match f.sections[Objects.sectionNames b]? with
    | none => false
    | some t => f.sections.toList.all fun s => s.flags &&& 2 == 0 || match Objects.nameAt b t (number b (number b 40 8 + 64*s.index) 4) with
      | .ok n => rows.contains (n,s.flags,s.size,s.kind)
      | .error _ => false
theorem plain_one : Plain one = true := by cbv
theorem plain_two : Plain two = true := by cbv
theorem contribution {i : LinkResolve.Input} {x : Contribution} (h : Contributes [one,two] i x) :
    (x.name,x.header.flags,x.header.size,x.header.kind) ∈ rows := by
  obtain ⟨k,b,f,t,_,file,read,mem,flags,names,name,_⟩ := h
  have p : Plain b = true := by
    have := List.mem_of_getElem? file
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl | rfl
    · exact plain_one
    · exact plain_two
  unfold Plain at p
  simp only [read,names,List.all_eq_true] at p
  have q := p x.header (Array.mem_toList_iff.mpr mem)
  simp only [name,Bool.or_eq_true,beq_iff_eq,flags,false_or,List.contains_iff_mem] at q
  exact q

/-- Inputs that share an output section agree with each other. -/
theorem separate {i : LinkResolve.Input} : Separate false [one,two] i := by
  have pair {P : List Nat → Nat → Nat → List Nat → Nat → Nat → Prop} (all_ : ∀ a ∈ rows, ∀ b ∈ rows, P a.1 a.2.1 a.2.2.1 b.1 b.2.1 b.2.2.1) :
      ∀ x y, Contributes [one,two] i x → Contributes [one,two] i y → P x.name x.header.flags x.header.size y.name y.header.flags y.header.size :=
    fun x y hx hy => all_ _ (contribution hx) _ (contribution hy)
  have single {P : List Nat → Nat → Nat → Prop} (all_ : ∀ a ∈ rows, P a.1 a.2.1 a.2.2.1) :
      ∀ x, Contributes [one,two] i x → P x.name x.header.flags x.header.size := fun x hx => all_ _ (contribution hx)
  exact {
    access := pair (P := fun n f _ n' f' _ => Named.outputName n = Named.outputName n' → (f ||| Named.usual n) &&& 5 &&& 1 ≠ 0 → (f' ||| Named.usual n') &&& 5 &&& 4 = 0) (by decide +kernel)
    threads := pair (P := fun n f _ n' f' _ => Named.outputName n = Named.outputName n' → f &&& 0x400 = f' &&& 0x400) (by decide +kernel)
    commons := single (P := fun n f _ => Named.outputName n ∈ [".bss",".lbss"].map LinkReserved.ascii → f &&& 0x400 = 0) (by decide +kernel)
    spare := pair (P := fun n f s n' f' s' => Named.outputName n = Named.outputName n' → (s = 0 ∨ false = true) → s' ≠ 0 →
      (f ||| Named.usual n) &&& 5 &&& ((f' ||| Named.usual n') &&& 5) = (f ||| Named.usual n) &&& 5) (by decide +kernel)
    routines := fun x h m => absurd m (single (P := fun n _ _ => n ∉ [".init",".fini"].map LinkReserved.ascii) (by decide +kernel) x h)
    traces := single (P := fun n _ _ => ¬Equivalence.Traced n) (by unfold Equivalence.Traced; decide +kernel)
    arrays := fun x h m => absurd m (single (P := fun n _ _ => ¬(LinkArrays.family n).isSome) (by decide +kernel) x h) }

theorem comparable {inputs i ps a ms} (h : archiveGroup 2 [] .reference = .ok ms) (d : decodeWith [one,two] ms j1.options .reference = .ok (i,ps,a)) :
    Comparable files inputs req .reference ms i ps := by
  cases h
  have e := Except.ok.inj (decodes.symm.trans d)
  obtain rfl : decoded.1 = i := congrArg (·.1) e
  obtain rfl : decoded.2.1 = ps := congrArg (·.2.1) e
  clear e d
  have sel : LinkResolve.select decoded.1 = chosen := chosen_is
  refine ⟨?_,separate,?_,?_,?_,?_,?_,?_⟩
  · rw [sel]; decide +kernel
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

theorem words_ : (Command.expand .gnu 16 args : Snapshot _).run files = .ok ["-static","-o","out","a.o","b.o"] := by kernel_rfl
theorem leveled : levels ["-static","-o","out","a.o","b.o"] := by
  have no : ∀ w ∈ ["-static","-o","out","a.o","b.o"], w.startsWith "-O" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  exact fun w hw o => absurd o (by rw [no w hw]; decide)
theorem plugged : plugins ["-static","-o","out","a.o","b.o"] := by
  have one : ∀ w ∈ ["-static","-o","out","a.o","b.o"], w.startsWith "-plugin-opt" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  have two : ∀ w ∈ ["-static","-o","out","a.o","b.o"], w.startsWith "--plugin-opt" = false := by simp only [List.forall_mem_cons]; refine ⟨?_,?_,?_,?_,?_,fun _ h => nomatch h⟩ <;> cbv
  exact fun w hw o => o.elim (fun o => absurd o (by rw [one w hw]; decide)) fun o => absurd o (by rw [two w hw]; decide)
theorem given : ∀ o ∈ stateOf.job.given, o ∉ unshared := by
  have g : stateOf.job.given = ["--static","--output"] := by kernel_rfl
  rw [g]; decide +kernel
theorem req_is : req = demand.request := by
  have o : j1.options = demand.request.options := by kernel_rfl
  unfold req
  rw [one_is,two_is,o]
  rfl
/-- The claim is about this link, for which stage 83 shows that its assumptions hold together. -/
theorem asks : Asks files args demand := by
  have run {α : Type} {x : Snapshot α} {r} (h : go x files = r) : x.run files = r := (go_is x files).symm.trans h
  have f : stateOf.job.frameHeader = false := by kernel_rfl
  have flat : Flat src.files := by
    have i : src.files = [.file "a.o" (((ScriptSource.filesOf src.files)[0]?).map Prod.snd |>.getD {}),.file "b.o" (((ScriptSource.filesOf src.files)[1]?).map Prod.snd |>.getD {})] := by kernel_rfl
    rw [i]; intro ys h; simp at h
  have d : demand = ⟨.ordinary,req,stateOf.job.frameHeader,[0,1]⟩ := by rw [f,req_is]; rfl
  rw [d]
  refine Asks.intro words_ leveled plugged (run interprets) given (by kernel_rfl) (job_ ▸ run go_sources) flat (job_ ▸ run prepares) rfl (by kernel_rfl) (by kernel_rfl) ?_
  exact fun ms i ps a h d => comparable h d

#print axioms asks
end LinkShared.Run
