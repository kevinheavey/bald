import DriverTraceAbsent
import DriverReadPagesPair
import DriverFramesPairExample
import DriverRouteMixPair

/-! The PC32 GNU pair, with either the stripped directory or the separate
symbol table job. Open the bytes returned by each queue. -/
namespace LinkReference.Equivalence.DriverTraceAbsent.Pair
open SystemLink DriverPositiveExample DriverReadPages
open SystemLink.Meaning hiding table
open DriverReadPages.Pair (table)
open DriverWriteJoin (output slices)
open DriverFramesPair.Example (regularPair)
open Relr.Elf hiding table
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem plan : Plan table := by
  refine ⟨by decide,?_,by decide,table[3],by simp [table],rfl⟩
  simp [table,Fits]

theorem stripped : Serialized PC.own table := by
  have h := serialized PC.image_machine (DriverNoUnwindHeader.emitted PC.writes)
  rw [DriverReadPages.Pair.pair.2.2.1] at h
  exact h

/-- The two final slices are the result of the joined jobs at every
split point, including splits through the middle of the relocation. -/
theorem joined (k : Nat) : Serialized (output k) table := by
  obtain ⟨elf,ph,_⟩ := slices k
  have front : (output k).extract 0 64 ++ (output k).extract 64 288 =
      DriverWriteJoin.file.elf ++ DriverWriteJoin.file.phdr := by rw [elf,ph]
  rw [ByteArray.extract_append_extract] at front
  have bytes := congrArg (fun a : ByteArray => a.data.toList) front
  change ((output k).extract 0 288).data.toList = _ at bytes
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop,List.drop_zero] at bytes

  refine ⟨DriverWriteJoin.file.elf.data.toList.take 32,
    (DriverWriteJoin.file.elf.data.toList.drop 40).take 14,
    DriverWriteJoin.file.elf.data.toList.drop 58,(output k).data.toList.drop 288,
    by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  refine (List.take_append_drop 288 (output k).data.toList).symm.trans ?_
  apply congrArg (fun xs => xs ++ (output k).data.toList.drop 288)
  rw [show 288 = 288 - 0 from rfl,bytes]
  kernel_rfl

private theorem rows {b : ByteArray} (wrote : Serialized b table) (stride : number b 54 2 = 56) :
    LinkReference.loads b = table.map fun s =>
      ⟨seg (program s),s.flags,s.align,s.load⟩ := by
  have read : parsed b = table.map program := decode wrote plan.small plan.fit
  let project (p : Format.Program) : LinkReference.Program := ⟨seg p,p.flags,p.align,p.load⟩
  have eq : LinkReference.loads b = (parsed b).map project := by
    change (List.range (number b 56 2)).map _ =
      ((List.range (number b 56 2)).map
        (fun i => Format.readProgram {} b (number b 32 8 + 56*i))).map project
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    rw [LinkReference.readProgram,stride,Nat.mul_comm i 56]
    have usual : Format.number {} = number := rfl
    simp only [Function.comp_apply,project,seg,header,Format.readProgram,usual,
      Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd,show (8 == 4) = false from rfl,
      Bool.false_eq_true,ite_false]
  rw [eq,read,List.map_map]
  rfl

private theorem openedHeaders {b : ByteArray} (wrote : Serialized b table)
    (elf : b.extract 0 64 = DriverWriteJoin.file.elf) (size : b.size = 8712) :
    DriverOpenStatic.Headers b := by
  have word (p n : Nat) (bound : p + n ≤ 64) :
      number b p n = number DriverWriteJoin.file.elf p n := by
    rw [← elf]
    apply field
    intro i lt
    rw [ByteArray.data_extract,Array.getElem?_extract]
    have room : b.data.size = 8712 := size
    simp [room,show p+i < 64 by omega]
  have stride : number b 54 2 = 56 := by rw [word 54 2 (by decide)]; kernel_rfl
  have start : number b 32 8 = 64 := by rw [word 32 8 (by decide)]; kernel_rfl
  have count : number b 56 2 = 4 := by rw [word 56 2 (by decide)]; kernel_rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [word 0 8 (by decide)]; kernel_rfl
  · rw [word 18 2 (by decide)]; kernel_rfl
  · rw [Stripped.bounded,size,stride,start,count]; decide
  · have dir : number b 40 8 = 8328 := by rw [word 40 8 (by decide)]; kernel_rfl
    have num : number b 60 2 = 6 := by rw [word 60 2 (by decide)]; kernel_rfl
    rw [DriverOpenStatic.SectionsFit,dir,num,size,ite_eq_right (by decide : ¬ (6 : Nat) = 0)]
    decide
  · rw [rows wrote stride]; decide
  · rw [rows wrote stride,size]; decide
  · rw [rows wrote stride]; decide
  · rw [size]; decide

theorem headers (k : Nat) : DriverOpenStatic.Headers (output k) := by
  obtain ⟨_,visible,result⟩ := DriverWriteJoin.run k
  have size : (output k).size = 8712 := (congrArg ByteArray.size visible).trans result.size
  exact openedHeaders (joined k) (slices k).1 size

def Delivered (b : ByteArray) : Prop :=
  ∃ f, File.open b PC.places.startup = .ok f ∧ f.bytes = b ∧
    TraceCoverage.bare f.view = true ∧
    ∀ extra, Delivers .traces ⟨PC.program.grown extra,PC.places,f⟩

theorem delivers {b : ByteArray} {f : File} (written : Serialized b table)
    (read : File.open b PC.places.startup = .ok f) : Delivered b := by
  have absent := bare plan written (fun _ _ => rfl) read
  refine ⟨f,read,File.open_bytes read,absent,fun extra => ?_⟩
  exact TraceCoverage.delivers ((TraceCoverage.quiet_iff _).mpr
    (DriverTraceOwes.inputs PC.bfd.1 regularPair extra PC.places f)) absent

theorem scheduled (k : Nat) : Delivered (output k) := by
  obtain ⟨a,eq⟩ : ∃ a, PC.places.startup = some (a,a) :=
    ⟨(PC.places.startup.getD (0,0)).1,by kernel_rfl⟩
  obtain ⟨f,read,_⟩ := (headers k).opened a
  rw [← eq] at read
  exact delivers (joined k) read

open DriverRouteMix
open DriverFreshExits (argv Pool)

theorem routes {disk : DriverFreshExits.State} (missing : disk.cache.bind PC.files.read = none)
    (pool : Pool) {mix : Nat → List LinkRoutes.Stores → ByteArray} (legal : LinkRoutes.Threads mix) :
    ∃ a b, linker symtab mix disk pool PC.files argv = some a ∧
      linker DriverRouteMix.stripped mix disk pool PC.files argv = some b ∧
      Delivered a ∧ Delivered b := by
  have left := (execution missing pool symtabFree legal).2.1
  have right := (execution missing pool strippedFree legal).2.1
  rw [symtabResult 11] at left
  rw [strippedResult] at right
  exact ⟨_,_,left,right,scheduled 11,delivers stripped PC.opens_own⟩

open DriverRouteReady.Controls (meaning)

/-- These queues have no notes to move across the frame job. Identify
the serial pipeline write for every Ready, independently of its tokens. -/
theorem queueOwes {j : Jobs} (notes : j.content.notes = [])
    (wrote : Serialized j.result table) :
    Owes (driven (calls j)) meaning .traces := by
  apply owes rfl
  · intro disk args p linked
    obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
    rw [DriverAuditExcused.uniqueSelection ask PC.bfd.1]
    exact regularPair
  · intro disk args p extra keep x t l b _ written
    have same : (driven (calls j)).write x t l = some j.result := by
      change some (LinkRoutes.write (LinkRoutes.write (LinkRoutes.write
        (LinkRoutes.write (LinkRoutes.write (LinkRoutes.zeros j.size) j.content.inputs)
          j.frames) j.content.notes) j.tables) j.headers) = _
      rw [Jobs.result,Jobs.queue,notes,List.append_nil]
      rfl
    obtain rfl := Option.some.inj (written.symm.trans same)
    exact ⟨_,_,plan,wrote,fun _ _ => rfl⟩

theorem bothOwe :
    Owes (driven (calls symtab)) meaning .traces ∧
    Owes (driven (calls DriverRouteMix.stripped)) meaning .traces := by
  constructor
  · apply queueOwes rfl
    rw [symtabResult 11]
    exact joined 11
  · apply queueOwes rfl
    rw [strippedResult]
    exact stripped

#print axioms bothOwe
#print axioms stripped
#print axioms joined
#print axioms headers
#print axioms scheduled
#print axioms routes
end LinkReference.Equivalence.DriverTraceAbsent.Pair
