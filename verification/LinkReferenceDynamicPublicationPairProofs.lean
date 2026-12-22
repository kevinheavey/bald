import LinkReferenceDynamicPublicationPair
import LinkReferenceDynamicResolverExecutionProofs
import LinkReferenceDynamicCopyProofs

namespace LinkReference.Dynamic.Publication.MixedPair
open Relr.Elf Relr.Store Relr.Dynamic Resolver.Execution
open Relr.Dynamic.Runtime (Entry)

variable {j : Job} {main : Option Nat} {b : ByteArray} {libs : List InputFile} {fuel : Nat}
    {i : Nat} {x : CopySlot} {o : Mixed.Image} {g : Extended.Group j main o initial}

def Transfer (s : Side j main b libs fuel) (x : CopySlot) :=
  let f := s.run.boot.final
  let cs := f.batches.flatten
  let m := Runtime.mapped s.run.images
  let t := s.uses.text
  ∃ r ∈ (copyAt s.root x).toList, ∃ a ∈ (required f.libs x).toList,
    a > 0 ∧ r.offset%a = 0 ∧ Copies.Reservation s.root r.offset x.size ∧
    Runtime.Record.mk r.offset 5 r.index 0 false ∈ Resolver.Records s.root ∧
    (∃ u ∈ j.direct, u.source = ".text" ∧ u.branch = false ∧ ∀ bias : Nat,
      LinkLayout.Form.signed.extend (number s.root.src.bytes (t.off+u.offset) 4) + (bias : Int) +
        t.addr + u.offset = (bias : Int) + r.offset + u.addend) ∧
    ∃ d src, Runtime.atIndex s.root r.index = some d ∧ d.sym.addr = r.offset ∧
      d.sym.name = x.source.name ∧ d.sym.versionName = x.source.version ∧
      src ∈ Runtime.entries f.libs ∧ src.sym.owner = x.source.provider ∧ src.size = x.size ∧
      Selected ((Runtime.entries f.libs).map Entry.sym) d.sym src.sym ∧
      Selected ((Runtime.entries s.run.images).map Entry.sym) src.sym d.sym ∧
      read s.run.mem r.offset x.size = read (Runtime.relocated m cs) src.sym.addr x.size ∧
      ∀ history, read (Runtime.loaded m cs history) r.offset x.size =
        read (Runtime.relocated m cs) src.sym.addr x.size

/-- The executable's real instruction reaches the reservation. In
each image the selected provider supplies its entire relocated range,
including pointers, even after resolver execution and lazy demands. -/
theorem transfer (s : Side j main b libs fuel) (row : j.copies[i]? = some x) : Transfer s x := by
  have ix : (i,x) ∈ j.copies.indexed :=
    List.mem_iff_getElem?.mpr ⟨i,by simp [List.indexed,List.getElem?_indexedFrom,row]⟩
  obtain ⟨r,hr,a,ha,pos,res,align,_,physical,d,hd,p,name,ver,_,_,_,src,hs,
    chosen,back,owner,_,_,_,size,_,cell,_⟩ := s.run.copies.2 (i,x) ix
  obtain ⟨u,hu,_,_,branch,hplain,hp⟩ :=
    s.uses.references x (List.mem_of_getElem? row) r hr
  obtain ⟨source,direct⟩ := s.uses.direct u hu
  obtain ⟨_,q,hq,field⟩ := direct hplain
  rw [hp] at hq
  obtain rfl : q = r.offset := by simpa using hq
  have effect (h) := Runtime.effect s.run.boot.final.safe (Runtime.mapped s.run.images) h _ cell
  have full (h) :
      read (Resolver.memoryAfter s.run.boot.final h) r.offset x.size =
        read (Runtime.relocated (Runtime.mapped s.run.images) s.run.boot.final.batches.flatten)
          src.sym.addr x.size := by
    simpa only [Resolver.memoryAfter,Execution.images,List.nil_append,Runtime.Cell.size,Runtime.content,Nat.min_self] using effect h
  refine ⟨r,hr,a,ha,pos,align,res,physical,⟨u,hu,source,branch,fun bias => ?_⟩,
    d,src,by simpa using hd,p,name,ver,hs,owner,size,(selected_iff ..).mp chosen,
    (selected_iff ..).mp back,?_,full⟩
  · omega
  · apply Eq.trans _ (full s.run.calls)
    simpa only [Runtime.Cell.size,Nat.min_self] using s.run.installed _ cell

theorem copies (c : Certificate j main b libs fuel) (row : j.copies[i]? = some x) :
    Transfer c.left x ∧ Transfer c.right x := ⟨transfer c.left row,transfer c.right row⟩

private theorem mapMembers {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) :
    (∀ v ∈ xs, ∃ w ∈ ys, f v = .ok w) ∧ (∀ w ∈ ys, ∃ v ∈ xs, f v = .ok w) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a l ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,ab,rest⟩ := Dir.bound ok
    obtain ⟨bs,tail,last⟩ := Dir.bound rest
    cases last
    obtain ⟨forth,back⟩ := ih tail
    constructor
    · intro v h
      rcases List.mem_cons.mp h with rfl|mem
      · exact ⟨_,List.mem_cons_self,ab⟩
      obtain ⟨w,hw,eq⟩ := forth _ mem
      exact ⟨_,List.mem_cons_of_mem _ hw,eq⟩
    · intro w h
      rcases List.mem_cons.mp h with rfl|mem
      · exact ⟨_,List.mem_cons_self,ab⟩
      obtain ⟨v,hv,eq⟩ := back _ mem
      exact ⟨_,List.mem_cons_of_mem _ hv,eq⟩

def Executed (x : Execution g fuel) (v : Invocation) (e : Event) :=
  v ∈ invocations x.boot.answers x.lazyCalls.log ∧
    event (domain x.boot.final) x.mem fuel v = .ok e ∧
    peek 8 x.mem v.site = (v.target+v.addend)%2^64

/-- Each eager answer, first demand and cache hit on either side
has a counterpart with the same site identity, resolver, returned
implementation and code. Both installed words are physical reads. -/
theorem executions (c : Certificate j main b libs fuel) (e : Event) :
    (∃ v, Executed c.left.run v e) ↔ (∃ w, Executed c.right.run w e) := by
  have occurs {j : Job} {o : Mixed.Image} {g : Extended.Group j main o initial}
      (x : Execution g fuel) : (∃ v, Executed x v e) ↔ e ∈ x.events := by
    obtain ⟨forth,back⟩ := mapMembers x.observed
    constructor
    · rintro ⟨v,hv,ev,_⟩
      obtain ⟨w,hw,eq⟩ := forth v hv
      exact (Except.ok.inj (eq.symm.trans ev)) ▸ hw
    · intro h
      obtain ⟨v,hv,eq⟩ := back _ h
      exact ⟨v,hv,eq,readback (x.stored _ hv)⟩
  rw [occurs,occurs]
  exact c.effects.mem_iff

theorem eagerExecution (x : Execution g fuel) {a : Machine.Eager.Answer} (ha : a ∈ x.boot.answers) :
    Computed x.boot a.job a.result ∧ ∃ e, Executed x (eager a) e := by
  have mem : a.job ∈ jobs g := x.boot.exactJobs ▸ List.mem_map_of_mem ha
  have h := computed x.boot mem
  rw [(x.boot.targets a ha).1] at h
  have hv : eager a ∈ invocations x.boot.answers x.lazyCalls.log :=
    List.mem_append_left _ (List.mem_map_of_mem ha)
  obtain ⟨e,_,he⟩ := (mapMembers x.observed).1 _ hv
  exact ⟨h,e,hv,he,readback (x.stored _ hv)⟩

private theorem afterPrefix {d : Machine.Domain} {s t : Machine.Session} {es post : List Demand}
    {e : Demand} (steps : Steps d fuel true s (es ++ e::post) t) :
    ∃ u v, Steps d fuel true s es u ∧ Turn d fuel true u e v := by
  induction es generalizing s with
  | nil =>
    cases steps with
    | cons head _ => exact ⟨_,_,.nil _,head⟩
  | cons a l ih =>
    cases steps with
    | cons head tail =>
      obtain ⟨u,v,pre,step⟩ := ih tail
      exact ⟨_,_,.cons head pre,step⟩

/-- Repeating the default schedule really takes the cached path for
each delayed resolver. The original result came from a machine return
and the second demand leaves the whole session unchanged. -/
theorem lazyExecution (x : Execution g fuel) {p : Nat} (mem : p ∈ defaultSites (domain x.boot.final)) :
    let d := domain x.boot.final
    ∃ a ∈ x.lazyCalls.log, ∃ b ∈ x.lazyCalls.log, a.site = p ∧ b.site = p ∧ a.hit = false ∧ b.hit = true ∧
      a.pc = b.pc ∧ a.target = b.target ∧ peek 8 x.mem p = a.target ∧
      ∃ s u events last,
        Machine.Path d (Machine.beginAt a.pc s) events last ∧ last.regs.get 0 = some a.target ∧
        Turn d fuel true u b u ∧ b.target = peek 8 u.mem p := by
  obtain ⟨es,ds,log,left,right⟩ := List.map_eq_append_iff.mp x.lazyCalls.schedule
  obtain ⟨v,hv,pv⟩ := List.mem_map.mp (left.symm ▸ mem : p ∈ es.map Demand.site)
  obtain ⟨b,hb,pb⟩ := List.mem_map.mp (right.symm ▸ mem : p ∈ ds.map Demand.site)
  have present : (x.lazyCalls.log.find? (fun z => z.site == p)).isSome :=
    List.find?_isSome.mpr ⟨v,by rw [log]; exact List.mem_append_left _ hv,by simp [pv]⟩
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp present
  have pa : a.site = p := by simpa using List.find?_some found
  have ha := List.mem_of_find?_eq_some found
  obtain ⟨_,_,_,_,_,_,firstStep,cold⟩ :=
    firstExecution (h := []) ⟨x.boot.installed,fun _ => rfl⟩ x.lazyCalls.steps rfl found
  obtain ⟨before,after,hd⟩ := List.append_of_mem hb
  have steps := x.lazyCalls.steps
  rw [log,hd,← List.append_assoc] at steps
  obtain ⟨u,w,prior,second⟩ := afterPrefix steps
  have live := history (h := []) ⟨x.boot.installed,fun _ => rfl⟩ prior
  have hot : b.hit = true := by
    rw [← second.cached,live.2]
    exact List.find?_isSome.mpr ⟨v.call,List.mem_append_right _
      (List.mem_map_of_mem (List.mem_append_left _ hv)),by simp [Demand.call,pv,pb]⟩
  obtain ⟨value,rfl⟩ := hit second hot
  obtain ⟨events,last,path,ret,_⟩ := miss firstStep cold
  have one := firstStep.found
  rw [pa,← pb,second.found] at one
  have saved (e : Demand) (he : e ∈ x.lazyCalls.log) (site : e.site = p)
      {s t} (step : Turn (domain x.boot.final) fuel true s e t) : peek 8 x.mem p = e.target := by
    have h := readback (x.stored (demand e) (List.mem_append_right _ (List.mem_map_of_mem he)))
    have small := step.executable
    simp only [Machine.executable,Bool.and_eq_true,decide_eq_true_eq] at small
    simpa [Execution.mem,demand,site,Nat.mod_eq_of_lt (show e.target < 2^64 by omega)] using h
  have member : b ∈ x.lazyCalls.log := by rw [log]; exact List.mem_append_right _ hb
  have stored := saved a ha pa firstStep
  rw [pb] at value
  exact ⟨a,ha,b,member,pa,pb,cold,hot,(Option.some.inj one).symm,stored.symm.trans
    (saved b member pb second),stored,_,w,events,last,path,ret,second,value⟩

theorem bindings (c : Certificate j main b libs fuel) {l r : Object}
    (pair : (l,r) ∈ c.left.objects.zip c.right.objects) :
    l.symbols.Perm r.symbols ∧ l.bindings.Perm r.bindings := by
  have h := c.same.2 _ pair
  exact h.2.2.2.2.2.2

end LinkReference.Dynamic.Publication.MixedPair
