import DriverBindingOffers
import DriverBindingOffersExample

/-! Instantiate the bridge below Whole with the two readers of b.o and a
concrete translated table. This does not construct the shard or driver runs. -/
namespace DriverBindingOffers.Example
open Aeneas Aeneas.Std Result bald_output_apply_types
open BaldStage
open LinkShared (second)
open SystemLink.Meaning
open SystemLink.Stages (Chosen)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 10000000

private instance : Foreign Unit :=
  ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

local macro "fillUnused" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact Array.repeat _ 0#u32 | exact "" | exact id | constructor!)

private def file : bald_input_types.ObjectFile (σ := Unit) :=
  { (by fillUnused : bald_input_types.ObjectFile (σ := Unit)) with
    symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] (by scalar_tac)
    first_global := 1#usize }

private def g : bald_resolve_types.Global (σ := Unit) :=
  { (by fillUnused : bald_resolve_types.Global (σ := Unit)) with
    «name» := Slice.from [102#u8] (by scalar_tac)
    «def» := .Section ⟨0#u32,1#u32⟩ }

private def us : List (Parsed Unit) := [⟨file,fun _ => []⟩]
private def m : Match := ⟨[0],none,fun _ n => n,fun _ n => n⟩
private def b : Binding Unit := ⟨[g],[[0#u32]],fun _ _ => false⟩
private def d : Demand := ⟨.ordinary,{regular := [second],options},false,[0]⟩
private def labels : Labels := fun _ => ("b.o",0)

private theorem direct : Direct d [second] us m :=
  ⟨⟨[],rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

private theorem onlyGlobal {f j : Nat} {y : Relr.Elf.Objects.Symbol} (use : SameUse d [second] m f j y)
    (glob : y.binding ≠ 0) : f = 0 ∧ j = 1 ∧ y = z := by
  obtain ⟨_,_,_,_,_,_,⟨ms,group,rfl⟩,raw,slot,held,_,read,_,row⟩ := use.intro
  cases group
  cases f with
  | succ => simp at raw
  | zero =>
    cases slot
    cases held
    cases old.symm.trans read
    change info.symbols[j]? = some y at row
    rw [← Array.getElem?_toList,rows] at row
    match j with
    | 0 => cases row; exact absurd rfl glob
    | 1 => cases row; exact ⟨rfl,rfl,rfl⟩
    | j + 2 => simp at row

private theorem spelt : Spelt [second] us m d b where
  once x mx y my _ _ _ _ _ := by
    simp only [b,List.mem_singleton] at mx my
    exact mx.trans my.symm
  spelt f j y u use glob atG := by
    obtain ⟨rfl,rfl,rfl⟩ := onlyGlobal use glob
    cases atG
    exact ⟨.head _,_,rfl,rfl⟩
  few u mem := by
    simp only [us,List.mem_singleton] at mem
    subst u
    decide +kernel
  small _ _ lt := lt

private theorem number : file.sym_shndx 1#usize = ok 1#u32 := by
  unfold bald_input_types.ObjectFile.sym_shndx
  simp [Slice.index_usize,file,bald_elf_types.SHN_XINDEX]
  rfl

private theorem bound : Bound d [second] us m b options data.1 data.2.1 where
  names f j y use glob := by
    obtain ⟨rfl,rfl,rfl⟩ := onlyGlobal use glob
    exact ⟨g,rfl,.inl ⟨_,sole.wins,_,_,1#usize,1#u32,rfl,rfl,rfl,number,rfl,.inl ⟨rfl,rfl⟩⟩⟩
  undefined _ u mem gone := by
    simp only [b,List.mem_singleton] at mem
    subst u
    rcases gone with h | h <;> cases h
  own _ own := by
    obtain ⟨u,mem,own,_⟩ := own
    simp only [b,List.mem_singleton] at mem
    subst u
    cases own
  groups _ _ _ _ _ _ := by
    rw [show LinkResolve.discarded data.1 = [] by decide +kernel]
    simp [b]

private def report : Chosen := {files := [("b.o",0)],homes := homes labels us b}

theorem passes : report.used p = [0] ∧ ¬ b.Own [102] ∧ report.moved p = [] ∧
    (report.conditions p)[2]? = some ("definitions",true) := by
  have used : report.used p = [0] := by cbv
  obtain ⟨no,ok⟩ := definitions (c := report) (p := p) (labels := labels) direct bound spelt rfl (by
    intro k hk
    rw [used,List.mem_singleton] at hk
    subst k
    exact ⟨0,1,z,regular,by cbv⟩)
  exact ⟨used,no 0 (by rw [used]; exact .head _),ok⟩

-- A different spelling, a bad provider index or a linker-owned definition
-- all remove the expected home, despite the unchanged global ID.
private def changed (u : bald_resolve_types.Global (σ := Unit)) : Chosen :=
  {report with homes := homes labels us {b with globals := [u]}}

example : (changed {g with «name» := Slice.from [103#u8] (by scalar_tac)}).moved p = [0] := by cbv
example : (changed {g with «def» := .Section ⟨1#u32,1#u32⟩}).moved p = [0] := by cbv
example : (changed {g with «def» := .LinkerDefined}).moved p = [0] := by cbv

#print axioms passes

/-- The direct GNU premises, including the entry request and global
provenance, hold on the same table as the definitions test. -/
theorem gnu : Gnu d [second] us m b data.1 data.2.1 (· ∈ bald_resolve_bind_undefined.gnuImage) where
  direct := direct
  ordinary := rfl
  flavor := rfl
  decoded := ⟨⟨[],data.2.2,rfl,decode⟩⟩
  noNote := rfl
  selected n mem := by
    have slots : (LinkResolve.select data.1).map LinkResolve.Object.fileSlot = [none,some 0] := by decide +kernel
    simp [slots] at mem
    subst n
    exact .head _
  noAssignments := rfl
  noArchive := by decide +kernel
  noGroups := by decide +kernel
  noDrops _ _ := rfl
  simple := by decide +kernel
  unassigned := by
    unfold LinkReference.Equivalence.Unassigned LinkReference.Equivalence.Assigned
    decide +kernel
  few := spelt.few
  sources u mem := by
    simp only [b,List.mem_singleton] at mem
    subst u
    exact .inl ⟨0,1,z,regular.use direct,by decide,by decide,rfl⟩
  image _ mem := mem
  requested x mem := by
    change x ∈ [options.start] at mem
    rw [List.mem_singleton] at mem
    subst x
    exact ⟨0,1,z,sole,rfl⟩

#print axioms gnu
end DriverBindingOffers.Example
