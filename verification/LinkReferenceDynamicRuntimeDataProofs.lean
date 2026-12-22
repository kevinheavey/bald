import LinkReferenceDynamicRuntimeAbiProofs
import LinkReferenceDynamicRuntimeOffsetProofs
import LinkReferenceDynamicRuntimeRangeProofs
import LinkReferenceDynamicRuntimeUnwind

/-! A GOT load or its relaxed LEA materializes the address of the
same input global. Before application writes, its plain bytes and
rebased function pointers agree for arbitrary loader schedules. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Elf
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Call Record)
open Relr.Dynamic.PltX86 (rip)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {ref : Bool}
  {bias : Nat} {resolve : Import → Nat}

def loadAddress (m : File) (bias p rex modrm : Nat) :=
  let v := rip (bias+(p+4)) (peek 4 m p)
  if read m (p-3) 3 = [rex,0x8b,modrm] then some (peek 8 m (v-bias))
  else if read m (p-3) 3 = [rex,0x8d,modrm] then some v else none

theorem fixedAddress (u : Schedule s) (history : List Call)
    (bind : Bindings s (u.mem history) bias resolve)
    {f : Position} (caller : Caller s ref f) {r : FixedAccess} (site : r ∈ fixedCode x)
    {rex modrm : Nat} (op : r.operand = .load rex modrm)
    (hit : covers f.label (extent r).1 ((extent r).2-(extent r).1) = true) :
    ∃ l ∈ anchors x r, ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧
      Located q x s.obj s.rows ref s.syms ∧
      loadAddress (u.mem history) bias (f.pc r.offset) rex modrm = some (bias+q.address) := by
  obtain ⟨width,l,mem,q,atQ,label,loc,path⟩ := caller.2.2.1 r site hit
  refine ⟨l,mem,q,atQ,label,loc,?_⟩
  simp only [extent,op,GotOperand.opcode,List.length_cons,List.length_nil,
    covers,Bool.and_eq_true,decide_eq_true_eq] at hit width path
  have stable := caller.1.2.2.2.1.2.2.2.2
  have code := preserved u history stable (q := f.pc r.offset-3) (k := 3)
    (by unfold Position.pc; omega) (by unfold Position.pc; omega)
  have addr {v : Nat} := relative u history bias (q := f.pc r.offset) (v := v) stable
    (by unfold Position.pc; omega) (by unfold Position.pc; omega)
  unfold loadAddress
  rw [code]
  rcases path with ⟨bytes,target,row⟩ | relaxed
  · rw [bytes,ite_eq_left rfl,addr target,Nat.add_sub_cancel_left,bind.relative row]
  · obtain ⟨bytes,target⟩ := relaxed
    rw [bytes,ite_eq_right (by simp),ite_eq_left rfl,addr target]

def FunctionWords (s : Scan x b) (ref : Bool) (mem : File) (bias p : Nat)
    (ls : List RuntimeLabel) :=
  ∀ e ∈ ls.indexed, ∃ q ∈ (position x s.obj s.syms ref e.2).toOption,
    q.label = e.2 ∧ Body x q mem ∧ peek 8 mem (p+8*e.1) = bias+q.address

def DataValue (s : Scan x b) (ref : Bool) (mem : File) (bias p : Nat) : Initializer → Prop
  | .bytes bs => read mem p bs.length = bs
  | .functions ls => FunctionWords s ref mem bias p ls
  | .table ls => ∃ ptr, peek 8 mem p = bias+ptr ∧ FunctionWords s ref mem bias ptr ls

theorem loadedFunctions (u : Schedule s) (history : List Call)
    (bind : Bindings s (u.mem history) bias resolve)
    {p : Nat} {ls : List RuntimeLabel} (table : FunctionTable x s.obj s.rows ref s.syms p ls) :
    FunctionWords s ref (u.mem history) bias p ls := by
  intro e mem
  obtain ⟨q,atQ,label,valid,contents,row⟩ := table.2.2 e mem
  exact ⟨q,atQ,label,loadedCode u history valid contents,bind.relative row⟩

theorem loadedData (u : Schedule s) (history : List Call)
    (bind : Bindings s (u.mem history) bias resolve)
    {p : Nat} {i : Initializer} (h : i.Installed x s.obj s.rows ref s.syms p) :
    DataValue s ref (u.mem history) bias p i := by
  cases i with
  | bytes bs => exact (preserved u history h.1 (Nat.le_refl _) (Nat.le_refl _)).trans h.2
  | functions ls => exact loadedFunctions u history bind h
  | table ls =>
    obtain ⟨r,mem,row,table⟩ := h
    rw [row] at mem
    exact ⟨_,bind.relative mem,loadedFunctions u history bind table⟩

def DataAccess (s : Scan x b) (ref : Bool) (mem : File) (bias p rex modrm : Nat)
    (l : RuntimeLabel) (i : Initializer) :=
  ∃ q ∈ (position x s.obj s.syms ref l).toOption, q.label = l ∧
    loadAddress mem bias p rex modrm = some (bias+q.address) ∧
    DataValue s ref mem bias q.address i

theorem dataAddress (u : Schedule s) (history : List Call)
    (bind : Bindings s (u.mem history) bias resolve)
    {f : Position} (caller : Caller s ref f) {r : FixedAccess} (site : r ∈ fixedCode x)
    {rex modrm : Nat} (op : r.operand = .load rex modrm)
    (hit : covers f.label (extent r).1 ((extent r).2-(extent r).1) = true)
    {l : RuntimeLabel} (unique : anchors x r = [l])
    (ordinary : l.label ≠ ".text" ∧ l.label ≠ ".data.rel.ro") :
    ∃ i ∈ initializerOf x l, DataAccess s ref (u.mem history) bias (f.pc r.offset) rex modrm l i := by
  obtain ⟨v,atV,q,atQ,label,loc,addr⟩ := fixedAddress u history bind caller site op hit
  rw [unique,List.mem_singleton] at atV
  subst v
  have data : DataObject q x s.obj s.rows ref s.syms := by
    simpa only [Located,label,ite_eq_right ordinary.1,ite_eq_left ordinary.2] using loc
  obtain ⟨_,_,_,_,_,i,atI,ok⟩ := data
  rw [label] at atI
  exact ⟨i,atI,q,atQ,label,addr,loadedData u history bind ok⟩

theorem sameData (p : Program x b) {m : Correspondence} (live : m ∈ p.ranges.hits)
    {r : FixedAccess} (site : r ∈ fixedCode x)
    {rex modrm : Nat} (op : r.operand = .load rex modrm)
    (hit : covers m.first.caller.label (extent r).1 ((extent r).2-(extent r).1) = true)
    {l : RuntimeLabel} (unique : anchors x r = [l])
    (ordinary : l.label ≠ ".text" ∧ l.label ≠ ".data.rel.ro")
    (a : Schedule p.left) (z : Schedule p.right) (ac zc : List Call)
    {ab zb : Nat} {ae ze : Import → Nat}
    (left : Bindings p.left (a.mem ac) ab ae) (right : Bindings p.right (z.mem zc) zb ze) :
    ∃ i ∈ initializerOf x l,
      DataAccess p.left true (a.mem ac) ab (m.first.caller.pc r.offset) rex modrm l i ∧
      DataAccess p.right false (z.mem zc) zb (m.second.caller.pc r.offset) rex modrm l i := by
  obtain ⟨first,second,eq,_⟩ := matched p.ranges live
  obtain ⟨i,atI,one⟩ := dataAddress a ac left first.1 site op hit unique ordinary
  rw [eq] at hit
  obtain ⟨j,atJ,two⟩ := dataAddress z zc right second.1 site op hit unique ordinary
  have eq := Option.some.inj ((Option.mem_def.mp atI).symm.trans (Option.mem_def.mp atJ))
  subst j
  exact ⟨i,atI,one,two⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
