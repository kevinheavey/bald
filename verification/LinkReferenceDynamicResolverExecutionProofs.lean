import LinkReferenceDynamicResolverDemandProofs
import LinkReferenceDynamicResolverProofs

/-! From the writer's relocation or selected symbol to the executed
resolver and the word still present after an arbitrary demand history. -/
namespace LinkReference.Dynamic.Resolver.Execution
open Relr.Elf Relr.Store Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.Machine (Domain Session)
open Relr.Dynamic.Machine.Eager (Answer Runs)

variable {j : Extended.Object} {main : Option Nat} {o root : Mixed.Image}
    {ctx : Extended.Context} {g : Extended.Group j main root initial ctx}
    {fuel : Nat} {cache : Bool} {d : Domain} {s t : Session} {h : List Runtime.Call}
    {sites : List Nat} {es : List Demand} {e : Demand} {p : Nat}
    {m u : File} {xs : List Machine.Eager.Job} {ys : List Answer}

/-- A host image describes its original contents. Its dynamic relocation
destinations, including the entire capacity of a COPY, have unknown live
values. No admitted machine operand overlaps one of those intervals. -/
theorem hostWord {f : Ifunc.Returns} (a : Extended.Group j main root f ctx)
    (member : o ∈ ctx.hosts) {r : Runtime.Record} (row : r ∈ Records o)
    (real : r.padding = false) {bit n : Nat} (ok : Machine.permits (domain a) bit p n) :
    let size := if r.kind == 5 then o.size r.index else if r.kind == 36 then 16 else 8
    p+n ≤ o.src.bias+r.offset ∨ o.src.bias+r.offset+size ≤ p := by
  let size := if r.kind == 5 then o.size r.index else if r.kind == 36 then 16 else 8
  have host : ctx.hosts.any (·.dir.soname == o.dir.soname) := List.any_eq_true.mpr ⟨o,member,by simp⟩
  have absent : (o.src.bias+r.offset,size) ∈ (domain a).unavailable := by
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨o,List.mem_append_left _ member,List.mem_filterMap.mpr ⟨r,row,?_⟩⟩
    simp [real,host,size]
  have masked := (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp ok).2).1
  simpa [size] using List.all_eq_true.mp masked _ absent

/-- The reported numeric word is the little-endian readback at the
end of the schedule, including wraparound for signed addends. -/
theorem readback {v : Nat} (h : read m p 8 = word v) : peek 8 m p = v % 2^64 := by
  have hw := read_write m ⟨p,word v⟩
  simp only [width] at hw
  rw [peek,h,← hw]
  exact read_word m p 8 (v % 2^64) false (Nat.mod_lt _ (by decide : 0 < 2^64))

theorem jobs_iff {x : Machine.Eager.Job} :
    x ∈ jobs g ↔ ∃ a ∈ root::g.libs, ∃ r ∈ Records a,
      Extended.application j main a r ctx ∧
      Machine.Eager.plan (Extended.config initial) (scope g) a r = some x := by
  simp only [jobs,List.mem_flatMap,List.mem_reverse,List.mem_filterMap,List.mem_filter,and_assoc]

private theorem splitRun (run : Runs d fuel m xs ys u) {a : Answer} (ha : a ∈ ys) :
    ∃ pre post before events last,
      ys = pre ++ a::post ∧ Runs d fuel m (pre.map Answer.job) pre before ∧
      Machine.Path d (Machine.beginAt a.job.pc before) events last ∧ events.length ≤ fuel ∧
      last.regs.get 0 = some a.result := by
  induction run with
  | done => cases ha
  | @step mem x rest ev t v zs final path len ret tail ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨[],zs,mem,ev,t,rfl,.done _,path,len,ret⟩
    obtain ⟨pre,post,before,events,last,eq,ran,endPath⟩ := ih ha
    exact ⟨⟨x,v⟩::pre,post,before,events,last,by simp [eq],.step path len ret ran,endPath⟩

def Computed (a : Startup g fuel) (x : Machine.Eager.Job) (v : Nat) :=
  Machine.executable (domain g) a.mem v 1 ∧
  ∃ pre post before events last,
    a.answers = pre ++ ⟨x,v⟩::post ∧
    Runs (domain g) fuel (staged g) (pre.map Answer.job) pre before ∧
    Machine.Path (domain g) (Machine.beginAt x.pc before) events last ∧
    events.length ≤ fuel ∧ last.regs.get 0 = some v

theorem computed (a : Startup g fuel) {x : Machine.Eager.Job} (mem : x ∈ jobs g) :
    Computed a x (Machine.Eager.answers a.answers x.site x.pc) := by
  rw [← a.exactJobs] at mem
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
  rw [(a.targets y hy).1]
  exact ⟨(a.targets y hy).2,splitRun a.runs hy⟩

/-- An IRELATIVE record runs the function at its addend, after exactly the preceding eager
jobs, with no supplied return address. Subsequent calls preserve the result. -/
theorem irelativeSlot (r : Report g fuel sites cache) (ho : o ∈ root::g.libs) {row : Runtime.Record}
    (hr : row ∈ Records o) (kind : row.kind = 37) (index : row.index = 0) :
    let site := o.src.bias+row.offset
    let pc := (o.src.bias+row.addend)%2^64
    ∃ v, PhysicalRecord o row ∧
      Computed r.startup ⟨site,pc,0⟩ v ∧ read r.demands.last.mem site 8 = word v := by
  have pad : row.padding = false := by
    unfold Runtime.Record.padding
    rw [beq_eq_false_iff_ne]
    intro h
    subst row
    contradiction
  have app : Extended.application j main o row ctx := by
    simp [Extended.application,pad,Extended.external,index]
  have job : Machine.Eager.Job.mk (o.src.bias+row.offset) ((o.src.bias+row.addend)%2^64) 0 ∈ jobs g :=
    jobs_iff.mpr ⟨_,ho,row,hr,app,by
      simpa only [Machine.add,Machine.modulus] using Machine.Eager.irelative (cfg := Extended.config initial) (os := scope g) (o := o) kind⟩
  have ho' : o ∈ root::r.startup.final.libs := by rw [r.startup.same]; exact ho
  obtain ⟨raw,stored⟩ := Resolver.irelative r.startup.final ho' hr kind index
  obtain ⟨_,cell,hc,atSite,act⟩ := Resolver.physical r.startup.final ho' hr app
  unfold lower at act
  obtain ⟨k,pk,hk⟩ := Dir.bound act
  unfold recipe at pk
  obtain ⟨_,_,rest⟩ := Dir.bound pk
  simp only [kind,beq_self_eq_true,Bool.or_true,ite_true] at rest
  obtain ⟨_,_,done⟩ := Dir.bound rest
  cases done
  have size : cell.size = 8 := by
    have eq := (Except.ok.inj hk).symm
    simp [Runtime.Cell.size,eq,Recipe.action]
  have tied := (loaded r).1 _ hc
  rw [atSite,size] at tied
  exact ⟨_,raw,computed r.startup job,tied.trans (stored _)⟩

/-- The PC comes from the writer's IRELATIVE addend. -/
theorem localSlot {j : LinkReference.Dynamic.Job} {b : ByteArray} (c : Extended.Checked j main b)
    {a : Extended.Group j main c.root initial ctx} (r : Report a fuel sites cache)
    {x : ResolverSlot} (mem : x ∈ j.resolvers.slots) :
    let layout := (plan j).spots
    let site := x.site layout
    let pc := x.pc layout
    ∃ v, PhysicalRecord c.root ⟨site,37,0,pc,false⟩ ∧
      Computed r.startup ⟨site,pc,0⟩ v ∧ read r.demands.last.mem site 8 = word v := by
  obtain ⟨exec,row⟩ := c.resolvers.2.2.1 x mem
  have fit : x.pc (plan j).spots < 2^64 := by
    simp only [Provider.executable,Bool.and_eq_true,decide_eq_true_eq] at exec
    omega
  simpa only [c.resolvers.1,Nat.zero_add,Nat.mod_eq_of_lt fit] using
    irelativeSlot r (List.mem_cons_self ..) row rfl rfl

private theorem firstCall (p : Nat) (ds : List Demand) :
    first p (ds.map Demand.call) = (ds.find? (fun z => z.site == p)).map Demand.call := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    unfold first at *
    simp only [List.map_cons,List.find?_cons,ih]
    cases h : x.site == p <;> simp [Demand.call,h]

/-- A demand in the middle of a history starts at the state produced
by its actual prefix, not at a fresh copy of the load image. -/
theorem firstExecution {f : Ifunc.Returns} {a : Extended.Group j main root f ctx}
    (prior : Consistent a h s) (steps : Steps (domain a) fuel true s es t)
    (cold : first p h = none) (found : es.find? (fun z => z.site == p) = some e) :
    ∃ pre post before next, es = pre ++ e::post ∧ Steps (domain a) fuel true s pre before ∧
      Turn (domain a) fuel true before e next ∧ e.hit = false := by
  induction steps generalizing h with
  | nil => cases found
  | @cons s x w xs u step _ ih =>
    rw [List.find?_cons] at found
    split at found
    · rename_i same
      have eq := eq_of_beq same
      cases found
      refine ⟨[],xs,s,w,rfl,.nil _,step,?_⟩
      rw [← step.cached,prior.2,eq,cold]; rfl
    · rename_i diff
      have ne : x.site ≠ p := by simpa using diff
      have still : first p (h ++ [x.call]) = none := by
        unfold first at *
        simp [List.find?_append,cold,Demand.call,ne]
      obtain ⟨pre,post,before,next,eq,ran,endPath⟩ := ih (advance prior step) still found
      exact ⟨x::pre,post,before,next,by simp [eq],.cons step ran,endPath⟩

def Delayed (r : Report g fuel sites cache) (site pc stub : Nat) :=
  if cache then
    match r.demands.log.find? (fun z => z.site == site) with
    | none => read r.demands.last.mem site 8 = word stub
    | some y =>
      y.site = site ∧ y.pc = pc ∧ read r.demands.last.mem site 8 = word y.target ∧
      ∃ pre post before events last,
        r.demands.log = pre ++ y::post ∧
        Steps (domain r.startup.final) fuel true (Machine.cold r.startup.mem) pre before ∧
        Machine.Path (domain r.startup.final) (Machine.beginAt pc before.mem) events last ∧
        last.regs.get 0 = some y.target
  else
    read r.demands.last.mem site 8 = word stub ∧
    ∀ pre e post, r.demands.log = pre ++ e::post → e.site = site →
      e.pc = pc ∧ e.hit = false ∧ ∃ before events last,
        Steps (domain r.startup.final) fuel false (Machine.cold r.startup.mem) pre before ∧
        Machine.Path (domain r.startup.final) (Machine.beginAt pc before.mem) events last ∧
        last.regs.get 0 = some e.target ∧
        Steps (domain r.startup.final) fuel false {before with mem := last.mem} post r.demands.last

private theorem sameResolver {f : Ifunc.Returns} {a : Extended.Group j main root f ctx}
    {site pc tramp : Nat} (cell : Runtime.Cell.mk site (.jump tramp (some ⟨.invoke pc,0⟩)) ∈ a.batches.flatten)
    (eq : e.site = site) (found : Machine.resolver (domain a) e.site = some e.pc) : e.pc = pc := by
  obtain ⟨stub,hy⟩ := Machine.resolver_cell found
  have nd := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp a.safe).1
  have same := Runtime.uniqueCell nd hy cell eq
  exact (show stub = tramp ∧ e.pc = pc from by simpa [eq] using same).2

private theorem delayed (r : Report g fuel sites cache) {site pc tramp : Nat}
    (cell : Runtime.Cell.mk site (.jump tramp (some ⟨.invoke pc,0⟩)) ∈ r.startup.final.batches.flatten)
    (stored : read r.demands.last.mem site 8 =
      word (match first site r.loaderCalls with
        | none => tramp | some k => k.answer site pc)) :
    Delayed r site pc tramp := by
  cases cache
  · simp only [Delayed,Bool.false_eq_true,ite_false]
    refine ⟨stored,?_⟩
    intro pre e post whole same
    obtain ⟨cold,before,events,last,path,_,found,run,ret,tail⟩ := uncachedAt
      ⟨r.startup.installed,fun _ => rfl⟩ r.demands.steps whole
    have rpc := sameResolver (a := r.startup.final) cell same found
    rw [rpc] at run
    exact ⟨rpc,cold,before,events,last,path,run,ret,tail⟩
  simp only [Report.loaderCalls,ite_true,firstCall] at stored
  simp only [Delayed,ite_true]
  cases f : r.demands.log.find? (fun z => z.site == site) with
  | none => rw [f] at stored; exact stored
  | some y =>
    have eq : y.site = site := by simpa using List.find?_some f
    obtain ⟨pre,post,before,next,whole,path,step,cold⟩ := firstExecution
      (h := []) ⟨r.startup.installed,fun _ => rfl⟩ r.demands.steps rfl f
    have rpc := sameResolver (a := r.startup.final) cell eq step.found
    obtain ⟨events,last,ran,result,_⟩ := miss step cold
    rw [rpc] at ran
    rw [f] at stored
    exact ⟨eq,rpc,stored,pre,post,before,events,last,whole,path,ran,result⟩

theorem namedSlot (r : Report g fuel sites cache) (ho : o ∈ root::g.libs)
    {row : Runtime.Record} (hr : row ∈ Records o) (app : Extended.application j main o row ctx)
    {ref x : Runtime.Entry} (kind : row.kind = 1 ∨ row.kind = 6 ∨ row.kind = 7)
    (idx : atIndex o row.index = some ref) (global : ref.sym.bindLocal = false)
    (vis : ref.sym.visibility = 0)
    (found : choose false (entries (scope g)) ref.sym = .ok (some x))
    (ty : x.raw.info%16 = 10) :
    let site := o.src.bias+row.offset
    let addend := if row.kind == 7 then 0 else row.addend
    PhysicalRecord o row ∧ Selected ((entries (scope g)).map Entry.sym) ref.sym x.sym ∧
    if delay (Extended.config initial) o row then Delayed r site x.sym.addr (stub o row)
    else ∃ v, Computed r.startup ⟨site,x.sym.addr,addend⟩ v ∧
      read r.demands.last.mem site 8 = word (v+addend) := by
  let f := Machine.Eager.answers r.startup.answers
  have ho' : o ∈ root::r.startup.final.libs := by rw [r.startup.same]; exact ho
  have lookup : choose false (entries (ctx.hosts ++ root::r.startup.final.libs)) ref.sym =
      .ok (some x) := by rw [r.startup.same]; exact found
  obtain ⟨raw,_,_,stored⟩ := Resolver.named r.startup.final ho' hr app kind idx global vis lookup
  obtain ⟨_,cell,hc,site,act⟩ := Resolver.physical r.startup.final ho' hr app
  have shape := symbol_lower (cfg := Extended.config f) kind idx global vis lookup act
  have size : cell.size = 8 := by
    cases delayed : delay (Extended.config f) o row <;> simp [Runtime.Cell.size,shape,delayed]
  have tied := (loaded r).1 _ hc
  rw [site,size,stored,Resolver.indirectResult _ _ _ _ ty] at tied
  have sameDelay : delay (Extended.config (Machine.Eager.answers r.startup.answers)) o row =
      delay (Extended.config initial) o row := rfl
  rw [sameDelay] at tied
  refine ⟨raw,(chosen found).2,?_⟩
  cases lazy : delay (Extended.config initial) o row
  · simp only [lazy,Bool.false_eq_true,ite_false] at tied ⊢
    have plan := (Machine.Eager.named (cfg := Extended.config initial)
      kind lazy idx global vis found ty).2
    exact ⟨_,computed r.startup (jobs_iff.mpr ⟨o,ho,row,hr,app,plan⟩),tied⟩
  · have jump := eq_of_beq (Bool.and_eq_true .. |>.mp lazy).1
    simp only [lazy,ite_true] at tied ⊢
    apply delayed _ _ tied
    have equal : cell = ⟨o.src.bias+row.offset,.jump (stub o row) (some ⟨.invoke x.sym.addr,0⟩)⟩ := by
      have yes : delay (Extended.config f) o row = true := lazy
      simp only [yes,ite_true,route,ty,jump,beq_self_eq_true] at shape
      exact (show Runtime.Cell.mk cell.site cell.action = _ from by rw [site,shape])
    exact equal ▸ hc

end LinkReference.Dynamic.Resolver.Execution
