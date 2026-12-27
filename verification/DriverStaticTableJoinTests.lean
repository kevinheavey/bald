import DriverStaticTableJoin
import DriverCtorOrderTests

/-! Keep the ordered pointer pairs and code of DriverCtorOrder.Tests.
Move the program headers after them, append a resolver returning the first
initializer address and one Rela, and give it a writable zero-fill target. -/
namespace SystemLink.Meaning.DriverStaticTableJoin.Tests
open Relr.Elf LinkReference.Equivalence DriverCtorOrder

def image (info third : Nat) : ByteArray :=
  let base := 0x400000
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+152) ++ digits 8 168 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++
    digits 2 3 ++ digits 2 64 ++ digits 4 0
  let segment := fun kind bits off file mem align =>
    digits 4 kind ++ digits 4 bits ++ digits 8 off ++ digits 8 (base+off) ++ digits 8 (base+off) ++
    digits 8 file ++ digits 8 mem ++ digits 8 align
  ⟨(header ++ List.replicate 56 0 ++ (DriverCtorOrder.Tests.image.extract 120 165).toList ++ digits 3 0 ++
    segment 1 5 0 368 368 4096 ++ segment 1 6 4096 0 8 4096 ++ segment third 4 0 0 0 1 ++
    [0xb8,0xa1,0,0x40,0,0xc3,0,0] ++ digits 8 0x401000 ++ digits 8 info ++ digits 8 0x400150).toArray⟩

private def withStartup (w : Places) : Places :=
  { w with startup := some (0x400158,0x400170)
           edge := w.edge.insert "__rela_iplt_start" 0x400158 |>.insert "__rela_iplt_end" 0x400170 }

def places : Places := withStartup (DriverCtorOrder.Tests.places false false)

def sample (f : File) : Case := ⟨DriverCtorOrder.Tests.program,places,f⟩

-- The added symbols do not affect the constructor bases. Keep the old maps
-- abstract so the kernel need not evaluate the fixture's hash lookups.
private theorem parts (c : Case) (f : File) (keep : Contribution → Bool) :
    ({ c with file := f, places := withStartup c.places } : Case).parts keep = c.parts keep := rfl

private theorem coveredWithStartup (f : File) {c : Case} (name : String)
    (h : Covered c name)
    (start : s!"__{name}_start" ≠ "__rela_iplt_start")
    (stop : s!"__{name}_end" ≠ "__rela_iplt_end")
    (left : s!"__{name}_start" ≠ "__rela_iplt_end")
    (right : s!"__{name}_end" ≠ "__rela_iplt_start") :
    Covered { c with file := f, places := withStartup c.places } name := by
  obtain ⟨xs,a,z,p,order⟩ := h
  refine ⟨xs,a,z,⟨?_,?_,p.covers,p.bases,p.slots,p.aligned,p.positions,p.stop⟩,order⟩
  · simp only [withStartup,Std.HashMap.getElem?_insert,beq_iff_eq,Ne.symm start,Ne.symm left,ite_false]
    exact p.first
  · simp only [withStartup,Std.HashMap.getElem?_insert,beq_iff_eq,Ne.symm stop,Ne.symm right,ite_false]
    exact p.last

private theorem covered (f : File) (name : String)
    (h : Covered (DriverCtorOrder.Tests.sample false false) name)
    (start : s!"__{name}_start" ≠ "__rela_iplt_start")
    (stop : s!"__{name}_end" ≠ "__rela_iplt_end")
    (left : s!"__{name}_start" ≠ "__rela_iplt_end")
    (right : s!"__{name}_end" ≠ "__rela_iplt_start") : Covered (sample f) name := by
  exact coveredWithStartup f name h start stop left right

theorem arrays (f : File) : Arrays (sample f) := by
  have h := DriverCtorOrder.Tests.placed
  constructor
  · apply covered f _ h.preinit <;> decide
  · apply covered f _ h.init <;> decide
  · apply covered f _ h.fini <;> decide

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def result (info third : Nat) := File.open (image info third) places.startup

private theorem success {r : Except String File} (ok : r.toOption.isSome = true) :
    ∃ f, r = .ok f := by
  cases r with
  | error => contradiction
  | ok f => exact ⟨f,rfl⟩

-- Inspect the successful result once, before projecting the file out of it.
private theorem inspected :
    if h : (result 37 0).toOption.isSome then
      let c := sample ((result 37 0).toOption.get h)
      c.view.entries = [⟨0x401000,37,0,0x400150⟩] ∧
        c.view.segments.filter (·.kind == 2) = []
    else False := by decide +kernel

private theorem readable : (result 37 0).toOption.isSome = true := by
  have h := inspected
  split at h
  · assumption
  · contradiction

def good : Case := sample ((result 37 0).toOption.get readable)

private theorem writable (c : Case) (r : Short.Reads (image 37 0) c.view)
    (entries : c.view.entries = [⟨0x401000,37,0,0x400150⟩]) : c.fillable = true := by
  rw [Case.fillable,entries]
  apply Bool.or_eq_true_iff.mpr
  right
  rw [List.all_cons,List.all_nil,Bool.and_true,View.written,r.machine]
  change c.view.allows 2 0x401000 8 = true
  rw [View.allows,r.access]
  decide +kernel

theorem witness : File.open (image 37 0) good.places.startup = .ok good.file ∧
    good.view.entries = [⟨0x401000,37,0,0x400150⟩] ∧
    good.parts (fun d => outputName d.name == ".init_array") = some [(1,0x400078),(0,0x400080)] ∧
    good.applied = true ∧ good.fillable = true ∧ Delivers Stage.tables good := by
  have eq : ∀ (r : Except String File) (h : r.toOption.isSome), r = .ok (r.toOption.get h) := by
    intro r h
    cases r with
    | error => cases h
    | ok => rfl
  have opened : File.open (image 37 0) good.places.startup = .ok good.file :=
    eq (result 37 0) readable
  have view := inspected
  rw [dite_eq_left readable] at view
  change good.view.entries = [⟨0x401000,37,0,0x400150⟩] ∧
    good.view.segments.filter (·.kind == 2) = [] at view
  have reader := reads (c := good) (a := 0x400158) (z := 0x400170) opened
  refine ⟨opened,view.1,?_,?_,writable good reader.1 view.1,
    delivers rfl opened view.2 (by decide +kernel) ?_ rfl (arrays _) ?_⟩
  · exact (parts (DriverCtorOrder.Tests.sample false false) good.file _).trans
      DriverCtorOrder.Tests.initSlots.parts_eq
  · rw [Case.applied,Bool.and_eq_true]
    constructor
    · simp only [good,sample,places,withStartup,Std.HashMap.getElem?_insert]
      decide +kernel
    · apply Bool.or_eq_true_iff.mpr
      right
      rw [view.1,reader.1.machine]
      decide +kernel
  · have kinds : ∀ i : Fin 3, number (image 37 0)
        (number (image 37 0) 32 8 + 56*i.val) 4 ≠ 3 := by decide +kernel
    exact fun i hi => kinds ⟨i,hi⟩
  · apply reader.2.mp
    rw [view.1]
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨.inr rfl,rfl⟩

theorem populated : StaticNoDynamic.Resolvers good := by
  obtain ⟨opened,_,_,applied,_,tables⟩ := witness
  exact resolvers (c := good) (a := 0x400158) (z := 0x400170) rfl opened rfl tables applied

theorem phantomSymbol :
    ¬ Delivers Stage.tables { good with places := { places with count := 1 } } := by
  intro h
  have facts := (tables_iff (c := { good with places := { places with count := 1 } })
    (b := image 37 0) (a := 0x400158) (z := 0x400170) rfl witness.1 rfl).mp h
  exact Nat.one_ne_zero facts.2.2.1

private theorem badInfo (info : Nat) (ok : (result info 0).toOption.isSome = true)
    (bad : records (image info 0) 0x400158 0x400170 = false) :
    ∃ f, result info 0 = .ok f ∧ ¬ Delivers Stage.tables (sample f) := by
  obtain ⟨f,opened⟩ := success ok
  refine ⟨f,opened,fun h => ?_⟩
  have facts := (tables_iff (c := sample f) (b := image info 0) (a := 0x400158) (z := 0x400170)
    rfl opened rfl).mp h
  exact Bool.false_ne_true (bad.symm.trans facts.2.2.2.1)

theorem named : ∃ f, result (2^32+37) 0 = .ok f ∧ ¬ Delivers Stage.tables (sample f) :=
  badInfo _ (by decide +kernel) (by decide +kernel)

theorem copy : ∃ f, result 5 0 = .ok f ∧ ¬ Delivers Stage.tables (sample f) :=
  badInfo _ (by decide +kernel) (by decide +kernel)

theorem interpreter : ∃ f, result 37 3 = .ok f ∧ ¬ Delivers Stage.tables (sample f) := by
  obtain ⟨f,opened⟩ := success (r := result 37 3) (by decide +kernel)
  refine ⟨f,opened,fun h => ?_⟩
  have facts := (tables_iff (c := sample f) (b := image 37 3) (a := 0x400158) (z := 0x400170)
    rfl opened rfl).mp h
  exact facts.2.1 2 (by decide +kernel) (by decide +kernel)

example : (result 37 2).toOption.isNone = true := by decide +kernel
example : (File.open (image 37 0) (some (0x400158,0x40016f))).toOption.isNone = true := by decide +kernel
example : records (image 8 0) 0x400158 0x400170 = true := by decide +kernel
example : records (image (2^32) 0) 0x400158 0x400170 = true := by decide +kernel

#print axioms arrays
#print axioms witness
#print axioms populated
#print axioms phantomSymbol
#print axioms named
#print axioms copy
#print axioms interpreter
end SystemLink.Meaning.DriverStaticTableJoin.Tests
