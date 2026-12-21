import LinkReferenceDynamicProvider
import LinkReferenceDynamic

/-! Check resolver definitions, physical IRELATIVE records and the
complete instruction path from a local call to its resolved word. -/
namespace LinkReference.Dynamic.Resolver
open Relr.Elf Relr.Dynamic
open Relr.Dynamic.PltX86 (disp fits)

def Records (o : Mixed.Image) := (Runtime.records o).toOption.getD []

def Defined (j : Job) (o : Mixed.Image) (i : Nat) (e : Export) :=
  let k := j.imports.length+1+i
  ∃ r ∈ o.raw[k]?.toList, r.info%16 = 10 ∧ r.name = e.name ∧ r.shndx ≠ 0 ∧
    r.value = addr (plan j).spots ".text"+e.value ∧ o.size k = e.size ∧
    Provider.executable o r.value e.size

def Installed (j : Job) (o : Mixed.Image) (x : ResolverSlot) :=
  let m := (plan j).spots
  Provider.executable o (x.pc m) 1 ∧
    Runtime.Record.mk (x.site m) 37 0 (x.pc m) false ∈ Records o

def Operand (j : Job) (b : ByteArray) (a : ResolverAccess) :=
  let m := (plan j).spots
  let p := addr m ".text"+a.field
  let next := p+a.operand.width
  a.slot ∈ j.resolvers.slots ∧ a.slot.source = ".got" ∧ a.operand.Intact b p ∧
    fits (a.slot.site m) next ∧ number b p 4 = disp (a.slot.site m) next

def Branch (j : Job) (b : ByteArray) (p q : Nat) :=
  let text := addr (plan j).spots ".text"
  let next := text+p+4
  bytes b (text+p-1) ∈ [0xe8,0xe9] ∧ fits (text+q) next ∧
    number b (text+p) 4 = disp (text+q) next ∧
    ∃ a ∈ j.resolvers.accesses, a.field = q+2 ∧ a.operand = .jump

def phase (j : Job) (r : Runtime.Record) :=
  if r.plt then 3 else if r.kind == 37 then 2 else if j.mayInvoke r.index then 1 else 0

def Valid (j : Job) (b : ByteArray) (o : Mixed.Image) :=
  o.src.bias = 0 ∧
  (∀ ix ∈ j.exports.indexed, ix.2.kind = 10 → Defined j o ix.1 ix.2) ∧
  (∀ x ∈ j.resolvers.slots, Installed j o x) ∧
  (∀ a ∈ j.resolvers.accesses, Operand j b a) ∧
  (∀ t ∈ j.resolvers.calls, Branch j b t.1 t.2) ∧
  (Records o).Pairwise (fun x y => phase j x ≤ phase j y)

instance (j b o) : Decidable (Valid j b o) := by
  unfold Valid Defined Installed Operand Branch fits
  infer_instance

end LinkReference.Dynamic.Resolver
