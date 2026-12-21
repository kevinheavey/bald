import DynRuntimeEffects
import LinkReferenceDynamicResolverStability
import LinkReferenceDynamicCopyProofs

namespace LinkReference.Dynamic.Resolver
open Relr.Elf Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.PltX86 (rip displacement)
variable {j : Job} {main : Option Nat} {b : ByteArray} {answer : Ifunc.Returns}
    {root o : Mixed.Image} {r : Runtime.Record}

/-- A dry writer replay supplies the same scope for arbitrary resolver
returns. No result of the trial oracle is a premise of the loader proofs. -/
theorem linked (ok : Copies.link j main = .ok b) :
    ∃ c : Extended.Checked j main b, ∀ f, Nonempty (Extended.Group j main c.root f) := by
  obtain ⟨_,a,_⟩ := Copies.linked ok
  refine ⟨a.toChecked,fun f => ?_⟩
  obtain ⟨d,_⟩ := Extended.forAnswers a.group f
  exact ⟨d⟩

/-- Every ordinary data word precedes the potentially invoking words
in the decoded dynamic relocations, even if input sections were reversed. -/
theorem ordered (c : Extended.Checked j main b) :
    (Records c.root).Pairwise (fun x y => phase j x ≤ phase j y) :=
  c.resolvers.2.2.2.2.2

theorem definition (c : Extended.Checked j main b) {i : Nat} {e : Export}
    (row : j.exports[i]? = some e) (ty : e.kind = 10) :
    let k := j.imports.length+1+i
    ∃ s, c.root.raw[k]? = some s ∧ s.info%16 = 10 ∧ s.name = e.name ∧ s.shndx ≠ 0 ∧
      s.value = addr (plan j).spots ".text"+e.value ∧ c.root.size k = e.size ∧
      Provider.executable c.root s.value e.size := by
  have ix : (i,e) ∈ j.exports.indexed :=
    List.mem_iff_getElem?.mpr ⟨i,by simp [List.indexed,List.getElem?_indexedFrom,row]⟩
  simpa [Defined] using c.resolvers.2.1 (i,e) ix ty

variable {ctx : Extended.Context}

def memoryAfter (g : Extended.Group j main root answer ctx) (h : List Runtime.Call) :=
  loaded (mapped (ctx.hosts ++ root::g.libs)) g.batches.flatten h

theorem physical (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
    (row : r ∈ Records o) (app : Extended.application j main o r ctx) :
    PhysicalRecord o r ∧ ∃ cell ∈ g.batches.flatten, cell.site = o.src.bias+r.offset ∧
      lower (Extended.config answer) (ctx.hosts ++ root::g.libs) [] o r = .ok cell.action := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨cs,hcs,hb⟩ := (Dir.mapped g.lowered).2 _ _ hi
  unfold Extended.batch at hb
  obtain ⟨_,_,rest⟩ := Dir.bound hb
  obtain ⟨rs,read,next⟩ := Dir.bound rest
  obtain ⟨ls,hl,last⟩ := Dir.bound next
  obtain ⟨_,_,done⟩ := Dir.bound last
  cases done
  have hr : r ∈ rs := by simpa [Records,read,Except.toOption] using row
  have live : r ∈ rs.filter (fun t => Extended.application j main o t ctx) :=
    List.mem_filter.mpr ⟨hr,app⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp live
  obtain ⟨cell,hc,h⟩ := (Dir.mapped hl).2 _ _ hk
  unfold lowerCell at h
  obtain ⟨a,ha,h⟩ := Dir.bound h
  cases h
  exact ⟨raw_record read hr,_,List.mem_flatten.mpr
    ⟨cs,List.mem_of_getElem? hcs,List.mem_of_getElem? hc⟩,rfl,ha⟩

/-- IRELATIVE always invokes bias plus the encoded addend. The
resolver's result occupies the destination even after later calls. -/
theorem irelative (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
    (row : r ∈ Records o) (kind : r.kind = 37) (idx : r.index = 0) :
    let site := o.src.bias+r.offset
    PhysicalRecord o r ∧ ∀ h, Relr.Store.read (memoryAfter g h) site 8 =
      word (answer site ((o.src.bias+r.addend)%2^64)) := by
  have pad : r.padding = false := by
    unfold Runtime.Record.padding
    rw [beq_eq_false_iff_ne]
    intro h
    subst r
    contradiction
  have app : Extended.application j main o r ctx := by simp [Extended.application,Extended.external,idx,pad]
  obtain ⟨raw,c,hc,site,act⟩ := physical g ho row app
  unfold lower at act
  obtain ⟨p,plan,result⟩ := Dir.bound act
  unfold recipe at plan
  obtain ⟨_,_,rest⟩ := Dir.bound plan
  simp only [kind,beq_self_eq_true,Bool.or_true,ite_true] at rest
  obtain ⟨_,_,done⟩ := Dir.bound rest
  cases done
  have eq : c.action = .data (word (answer (o.src.bias+r.offset) ((o.src.bias+r.addend)%2^64))) := by
    exact (Except.ok.inj result).symm
  refine ⟨raw,fun h => ?_⟩
  simpa only [memoryAfter,Runtime.Cell.size,content,eq,site,width] using
    effect g.safe (mapped (ctx.hosts ++ root::g.libs)) h _ hc

theorem slot (c : Extended.Checked j main b) (g : Extended.Group j main c.root answer ctx)
    {x : ResolverSlot} (mem : x ∈ j.resolvers.slots) :
    let m := (plan j).spots
    PhysicalRecord c.root ⟨x.site m,37,0,x.pc m,false⟩ ∧
    ∀ h, Relr.Store.read (memoryAfter g h) (x.site m) 8 = word (answer (x.site m) (x.pc m)) := by
  obtain ⟨exec,row⟩ := c.resolvers.2.2.1 x mem
  have fit : x.pc (plan j).spots < 2^64 := by
    simp only [Provider.executable,Bool.and_eq_true,decide_eq_true_eq] at exec
    omega
  simpa only [c.resolvers.1,Nat.zero_add,Nat.mod_eq_of_lt fit] using
    irelative g (List.mem_cons_self ..) row rfl rfl

theorem named (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
    (row : r ∈ Records o) (app : Extended.application j main o r ctx)
    {ref x : Entry} (kind : r.kind = 1 ∨ r.kind = 6 ∨ r.kind = 7)
    (index : atIndex o r.index = some ref) (global : ref.sym.bindLocal = false)
    (vis : ref.sym.visibility = 0)
    (found : choose false (entries (ctx.hosts ++ root::g.libs)) ref.sym = .ok (some x)) :
    PhysicalRecord o r ∧ x ∈ entries (ctx.hosts ++ root::g.libs) ∧
    Selected ((entries (ctx.hosts ++ root::g.libs)).map Entry.sym) ref.sym x.sym ∧
    ∀ h, Relr.Store.read (memoryAfter g h) (o.src.bias+r.offset) 8 =
      word (Runtime.result (Extended.config answer) o r x h) := by
  obtain ⟨raw,c,hc,site,act⟩ := physical g ho row app
  have ha := symbol_lower (cfg := Extended.config answer) kind index global vis found act
  refine ⟨raw,(chosen found).1,(chosen found).2,fun h => ?_⟩
  have stored := effect g.safe (mapped (ctx.hosts ++ root::g.libs)) h _ hc
  cases lazy : delay (Extended.config answer) o r
  · simpa only [memoryAfter,Runtime.result,lazy,site,ha,content,Runtime.Cell.size,
      Bool.false_eq_true,ite_false,width] using stored
  · cases hit : first (o.src.bias+r.offset) h <;>
      simpa only [memoryAfter,Runtime.result,lazy,site,ha,content,Runtime.Cell.size,ite_true,
        show ((Extended.config answer).policy == Mixed.Policy.noCache) = false by rfl,
        Bool.false_eq_true,ite_false,hit] using stored

/-- An eager named IFUNC uses the startup answer. A lazy one stays
cold until the first call, then uses that call's answer. Only an
absolute relocation adds the symbol addend to the resolved address. -/
theorem indirectResult (f : Ifunc.Returns) (o : Mixed.Image) (r : Runtime.Record)
    (x : Entry) (ty : x.raw.info%16 = 10) (h : List Runtime.Call) :
    let site := o.src.bias+r.offset
    Runtime.result (Extended.config f) o r x h =
      if delay (Extended.config f) o r then
        match first site h with
        | none => stub o r
        | some e => e.answer site x.sym.addr
      else f site x.sym.addr + (if r.kind == 7 then 0 else r.addend) := by
  cases lazy : delay (Extended.config f) o r
  · simp [Runtime.result,lazy,route,ty,Ifunc.Plan.value]
    rfl
  · have jump : r.kind = 7 := eq_of_beq (Bool.and_eq_true _ _ |>.mp lazy).1
    cases hit : first (o.src.bias+r.offset) h <;>
      simp [Runtime.result,lazy,route,ty,Ifunc.Plan.value,hit,
        show ((Extended.config f).policy == Mixed.Policy.noCache) = false by rfl,jump] at *

theorem address (c : Extended.Checked j main b) (g : Extended.Group j main c.root answer ctx)
    {a : ResolverAccess} (mem : a ∈ j.resolvers.accesses) :
    let m := (plan j).spots
    let p := addr m ".text"+a.field
    a.operand.Intact b p ∧
    (∀ bias, rip (bias+(p+a.operand.width)) (number b p 4) = bias+a.slot.site m) ∧
    ∀ h, Relr.Store.read (memoryAfter g h) (a.slot.site m) 8 =
      word (answer (a.slot.site m) (a.slot.pc m)) := by
  obtain ⟨hs,_,op,fit,bits⟩ := c.resolvers.2.2.2.1 a mem
  exact ⟨op,fun bias => bits.symm ▸ displacement fit bias,(slot c g hs).2⟩

theorem branch (c : Extended.Checked j main b) (g : Extended.Group j main c.root answer ctx)
    {p q : Nat} (mem : (p,q) ∈ j.resolvers.calls) :
    let m := (plan j).spots
    let t := addr m ".text"
    bytes b (t+p-1) ∈ [0xe8,0xe9] ∧
    (∀ bias, rip (bias+(t+p+4)) (number b (t+p) 4) = bias+(t+q)) ∧
    GotOperand.jump.Intact b (t+(q+2)) ∧
    ∃ x ∈ j.resolvers.slots,
      (∀ bias, rip (bias+(t+q+6)) (number b (t+q+2) 4) = bias+x.site m) ∧
      ∀ h, Relr.Store.read (memoryAfter g h) (x.site m) 8 = word (answer (x.site m) (x.pc m)) := by
  obtain ⟨op,fit,bits,a,ha,field,jump⟩ := c.resolvers.2.2.2.2.1 (p,q) mem
  obtain ⟨inst,target,stored⟩ := address c g ha
  simp only [field,jump] at inst target
  refine ⟨op,fun bias => ?_,inst,a.slot,(c.resolvers.2.2.2.1 a ha).1,?_,stored⟩
  · rw [bits]
    exact displacement fit bias
  · simpa [Nat.add_assoc,GotOperand.width,GotOperand.trailing] using target

end LinkReference.Dynamic.Resolver
