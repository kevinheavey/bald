import SystemLinkReader
import CoreLinkLoop

/-! Recover the ordered offers before binding from the symbol table of
each eager object. The reader boundary uses the spelling, st_info and
section index of BaldStage.SameSymbol on directly numbered symbols.
No successful resolution, shard result or selected owner is needed. -/
namespace LinkReference.Equivalence.DriverRepeatOffers
open SystemLink
open CoreLink (Offer Demand ofLetters)
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

abbrev Offers := List (Offer Claim)

/-- Keep aliases in the order in which the summary pushes them. -/
def emit (j : Nat) (name : String) (binding : Nat) (defined : Bool) : Offers :=
  if binding = 0 ∨ defined = false then []
  else (definedNames name).map fun n => ⟨n,j,.regular (binding == 2)⟩

/-- The direct path excludes COMMON and definitions lost to SHF_EXCLUDE. -/
def Ordinary (o : ObjectFile) : Prop :=
  ∀ j, 0 < j → j < o.symbols.size →
    o.symbols[j]!.location ≠ .common ∧ o.loses {} o.symbols[j]! = false

def contribution (o : ObjectFile) (j : Nat) : Offers :=
  let s := o.symbols[j]!
  emit j s.name s.binding (s.location != .undefined)

/-- Membership alone would allow extra copies or permuted visits. -/
theorem ordered {o : ObjectFile} (plain : Ordinary o) :
    (o.summary {}).offers.toList =
      (List.range' 1 (o.symbols.size - 1)).flatMap (contribution o) := by
  unfold ObjectFile.summary
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,
    Id.run_pure,Nat.add_sub_cancel,Nat.div_one]
  apply CoreLink.loop_run (P := fun is (r : Array (Offer Claim) × Array Demand) =>
    r.1.toList = is.flatMap (contribution o))
  · rfl
  intro before j after r split_ ih
  have mem : j ∈ List.range' 1 (o.symbols.size - 1) := by rw [split_]; simp
  obtain ⟨k,lt,eq⟩ := List.mem_range'.mp mem
  obtain ⟨ordinary,kept⟩ := plain j (by omega) (by omega)
  by_cases local_ : o.symbols[j]!.binding = 0
  · exact ⟨r,by simp [local_],by simp [ih,contribution,emit,local_]⟩
  by_cases undef : o.symbols[j]!.location = .undefined
  · refine ⟨(r.1,r.2.push ⟨referenceName o.symbols[j]!.name,j,
      o.symbols[j]!.binding != 2,o.symbols[j]!.binding != 2⟩),by simp [local_,undef],?_⟩
    simp [ih,contribution,emit,undef]
  refine ⟨(r.1 ++ (contribution o j).toArray,r.2),?_,by simp [ih]⟩
  simp [contribution,emit,local_,undef,ordinary,kept]

/-- Section numbers here are direct ELF indices. Index zero has no offer. -/
structure Fields where
  count : Nat
  spelling : Nat → List Nat
  info : Nat → Nat
  sectionIndex : Nat → Nat

def offers (t : Fields) : Offers :=
  (List.range' 1 (t.count - 1)).flatMap fun j =>
    emit j (ofLetters (t.spelling j)) (t.info j / 16) (t.sectionIndex j != 0)

/-- Only the projections needed from the parser, before name interning.
No equality of offer lists or even of symbol records. -/
structure ReadsFields (t : Fields) (f : FileInfo) : Prop where
  count : t.count = f.symbols.size
  symbol : ∀ j z, f.symbols[j]? = some z → j ≠ 0 →
    t.spelling j = z.name ∧ t.info j = z.info ∧ t.sectionIndex j = z.sect

def Direct (f : FileInfo) : Prop :=
  ∀ j z, f.symbols[j]? = some z → j ≠ 0 → z.sect < 0xff00

theorem fromFields {path b o f t} (read : ObjectFile.read path b = .ok o)
    (machine : o.machine = .x86) (plain : Ordinary o)
    (parsed : readInfoAs 8 1 b = .ok f) (direct : Direct f) (fields : ReadsFields t f) :
    offers t = (o.summary {}).offers.toList := by
  have d := (Reader.retained read machine parsed).decoded
  rw [ordered plain,offers,fields.count,d.count]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j mem
  obtain ⟨k,lt,eq⟩ := List.mem_range'.mp mem
  have nz : j ≠ 0 := by omega
  have bound : j < f.symbols.size := by omega
  have atJ := Array.getElem?_eq_getElem bound
  obtain ⟨name,info,sect⟩ := fields.symbol _ _ atJ nz
  obtain ⟨spell,bind,_,loc,_⟩ := d.symbols _ _ atJ nz
  have low := direct _ _ atJ nz
  simp only [contribution,name,info,sect,spell,bind,loc,Relr.Elf.Objects.Symbol.binding]
  by_cases zero : f.symbols[j].sect = 0
  · simp [Short.placed,zero]
  simp [Short.placed,zero,show f.symbols[j].sect ≠ 0x10000fff1 by omega,
    show f.symbols[j].sect ≠ 0x10000fff2 by omega,
    show f.symbols[j].sect ≠ 0x10000ff02 by omega]
  rw [show (f.symbols[j].sect != 0) = true from bne_iff_ne.mpr zero]
  rfl

def table (f : FileInfo) : Fields :=
  ⟨f.symbols.size,fun j => f.symbols[j]!.name,fun j => f.symbols[j]!.info,
    fun j => f.symbols[j]!.sect⟩

theorem tableReads (f : FileInfo) : ReadsFields (table f) f := by
  refine ⟨rfl,?_⟩
  intro j z row _
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  simp [table,getElem!_pos f.symbols j lt]

#print axioms ordered
#print axioms fromFields
#print axioms tableReads
end LinkReference.Equivalence.DriverRepeatOffers
