import LinkReferenceDynamicResolverExecution
import DynRuntimeEffects
import LinkReferenceDynamicResolverStability
import LinkReferenceDynamicCopy

namespace LinkReference.Dynamic.Resolver
open Relr.Elf Relr.Dynamic Relr.Dynamic.Runtime
open Relr.Dynamic.PltX86 (rip displacement)
variable {main : Option Nat} {b : ByteArray} {answer : Ifunc.Returns} {root o : Mixed.Image} {r : Runtime.Record}

variable {ctx : Extended.Context}

theorem physical {j : Extended.Object} (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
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
theorem irelative {j : Extended.Object} (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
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

theorem named {j : Extended.Object} (g : Extended.Group j main root answer ctx) (ho : o ∈ root::g.libs)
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

end LinkReference.Dynamic.Resolver
