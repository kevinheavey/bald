import LinkReferenceDynamicExecTlsProofs

/-! C++ registration passes the address of the executable's private
handle. Connect the original placement to the handle and its contents
through both relative relocation formats and PLT updates. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic Relr.Dynamic.PltX86

namespace Batch.Handle

theorem reserved (g : Group) (size : g.piece.content.length = g.piece.sec.size) (m : Map) :
    let n := offset g
    let out := extend g
    g.piece.sec.size ≤ n ∧ n % 8 = 0 ∧ out.piece.sec.size = n+8 ∧
    out.piece.content.take g.piece.sec.size = g.piece.content ∧
    out.piece.content.drop n = List.replicate 8 0 ∧
    out.bases m = g.bases m ∧
    (definition g).value = n ∧ (definition g).other = 2 ∧
    (pointer g).site m = address m n ∧ (pointer g).value m = address m n := by
  have lt : g.piece.sec.size ≤ offset g := by unfold offset alignTo; omega
  refine ⟨lt,by unfold offset alignTo; omega,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · simp [extend,← size]
  · simp only [extend,List.drop_append,List.nil_append,List.drop_eq_nil_of_le (by omega : g.piece.content.length ≤ offset g),
      List.drop_replicate]
    congr 1
    omega

end Batch.Handle

namespace Libc
open Batch.Handle

variable {x : Image} {b : ByteArray} {scope : List Relr.Dynamic.Symbol} {n : Nat}

theorem handleSelf (c : Certificate x b) (has : x.handle = some n) (bias : Nat) :
    let dest := Batch.Handle.address x.layout.spots n
    (∀ s ∈ c.obj.raw, s.name ≠ Batch.Handle.name) ∧ dest % 8 = 0 ∧
    ∀ scope, applies scope c.obj.mem c.obj.rs →
      ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
        (schedule.map Op.site).count dest = 1 ∧
        peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) dest = (bias+dest) % 2^64 := by
  obtain ⟨hidden,aligned,req,_⟩ := c.handle n (by simp [has])
  exact ⟨hidden,aligned,fun _ ok _ perm => rebaseApplied req ok bias perm⟩

private theorem rebased (c : Certificate x b) {site value : Nat}
    (req : rebaseRequest c.obj site value ∈ c.obj.rs)
    (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) :
    peek 8 (afterCalls c.obj scope calls).mem site = value % 2^64 := by
  have raw := (Lazy.history ok calls).rows _ req
  have root : c.obj.src.bias = 0 := by rw [c.source]; rfl
  rw [root] at raw
  simpa [afterCalls,rebaseRequest] using rebaseStartup raw

/-- The PC-relative argument to either registration routine still
names the same handle after any history of lazy bindings. -/
theorem handleArgument (c : Certificate x b) (has : x.handle = some n)
    {r : Direct} (use : r ∈ x.job.direct) (target : selects n r)
    (ok : Lazy.ready policy scope c.obj) (calls : List Relr.Dynamic.Request) (bias : Nat) :
    let p := addr x.layout.spots ".text"+r.offset
    let dest := Batch.Handle.address x.layout.spots n
    let mem := (afterCalls c.obj scope calls).mem
    rip (bias+(p+4)) (peek 4 mem p) = bias+dest ∧ peek 8 mem dest = dest % 2^64 := by
  intro p dest mem
  obtain ⟨_,_,req,refs⟩ := c.handle n (by simp [has])
  obtain ⟨fit,field,safe⟩ := refs r use target
  have eq : peek 4 mem p = number b p 4 := congrArg Relr.value (preserved c ok calls safe)
  refine ⟨?_,rebased c req ok calls⟩
  rw [eq,show number b p 4 = _ from field]
  exact displacement fit bias

/-- A GOT operand testing the handle reads the same address as the
handle word itself, independently of lookup scope and load bias. -/
theorem handleGot (c : Certificate x b) (has : x.handle = some n)
    {r : FixedAccess} (use : r ∈ x.fixups.fixed) (target : r.anchor = ⟨Batch.Handle.label,n⟩)
    (bias : Nat) :
    let p := addr x.layout.spots ".text"+r.offset
    let dest := Batch.Handle.address x.layout.spots n
    let site := x.fixups.fixedTarget x.layout.spots r
    r.operand.Intact b p ∧
    rip (bias+(p+r.operand.width)) (number b p 4) = bias+site ∧
    ∀ scope, applies scope c.obj.mem c.obj.rs →
      ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
        let mem := relocate scope c.obj.mem c.obj.rs bias schedule
        peek 8 mem site = peek 8 mem dest ∧ peek 8 mem dest = (bias+dest) % 2^64 := by
  intro p dest site
  obtain ⟨code,fit,field,req⟩ := c.installed.2.2 r use
  rw [target] at req
  refine ⟨code,?_,?_⟩
  · rw [show number b p 4 = _ from field]
    exact displacement fit bias
  intro env ok schedule perm
  have self := ((handleSelf c has bias).2.2 env ok schedule perm).2
  have got : peek 8 (relocate env c.obj.mem c.obj.rs bias schedule) site = (bias+dest) % 2^64 :=
    (rebaseApplied req ok bias perm).2
  exact ⟨got.trans self.symm,self⟩

end Libc
end LinkReference.Dynamic
