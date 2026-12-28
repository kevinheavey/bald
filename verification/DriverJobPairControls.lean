import DriverJobPair
import DriverReplayTailControls
import LinkReferenceElf

namespace DriverJobPair.Controls
open DriverJobJoin LinkRoutes DriverReplayTail DriverExtent.Examples
open DriverReplayTail.Controls (sample checked)

-- Use the checked tail geometry with a fixed-address ELF64 x86-64 front
-- and a loaded .text piece. The tail is still a layout fixture.
def code : ByteArray := ⟨#[0x31,0xff,0x6a,0x3c,0x58,0x0f,0x05,0x90]⟩

def file : Static := {sample with
  inputs := [(120,code)]
  elf := (LinkReference.Cell.pack 64
    (LinkReference.elfHeader 0 0x400078 1 176 1)).getD ⟨#[]⟩
  phdr := (LinkReference.Cell.pack 56 (LinkReference.programCells 0
    ⟨⟨1,0,0x400000,136,144⟩,5,4096,0x400000⟩)).getD ⟨#[]⟩}

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem validFile : file.Checked := by
  refine ⟨checked.layout,checked.files,checked.split,checked.extent,?_,checked.frames,
    checked.notes,by decide +kernel,by decide +kernel,checked.symbols,checked.strings⟩
  intro q m
  have eq : q = (120,code) := List.mem_singleton.mp m
  subst q
  exact .inl ⟨text,⟨0x400078,120,8⟩,List.mem_cons_self,rfl,rfl,by decide,by decide⟩

-- Job 4 and job 0 both resume. Return tokens consume no dispatch slots.
theorem switches : indices (events file 2) =
    List.replicate 64 4 ++ [0,0] ++ List.replicate 56 4 ++
      List.replicate 6 0 ++ List.replicate 96 3 := by decide +kernel

theorem interleaved : Mixed file.queue (stores (events file 2)) :=
  DriverJobPair.mixed file 2

theorem executed : Threads (schedule file 2) ∧
    schedule file 2 240 file.queue = visible (zeros 240) (events file 2) ∧
    file.Result (zeros 240) (events file 2) :=
  replay file 2 validFile (DriverFreshZeros.mapped_eq (capacity := 256)
    (touches := [0,120,239,255]) (by decide) (by simp))

theorem tailBytes : (schedule file 2 240 file.queue).extract 168 172 = ⟨#[0,102,111,0]⟩ := by
  rw [executed.2.1]
  exact executed.2.2.slices (168,file.tail.strings) (.tail _ List.mem_cons_self)

open CoreLink in
private theorem slices (b : ByteArray) (ps : DriverWriters.Pieces)
    (fits : ∀ q ∈ ps, q.1 + q.2.size ≤ b.size)
    (apart : ps.Pairwise fun x y => x.1 + x.2.size ≤ y.1 ∨ y.1 + y.2.size ≤ x.1) :
    ∀ q ∈ ps, (write b (DriverWriters.stores ps)).extract q.1 (q.1 + q.2.size) = q.2 := by
  have run : ∃ c, Patch.puts b ps = .ok c := by
    clear apart
    induction ps generalizing b with
    | nil => exact ⟨b,rfl⟩
    | cons q qs ih =>
      have one : Patch.put b q.1 q.2 = .ok (q.2.copySlice 0 b q.1 q.2.size) :=
        ite_eq_left (fits q List.mem_cons_self)
      obtain ⟨c,rest⟩ := ih _ (by rw [(Patch.put_exact one).1]; exact fun x m => fits x (.tail _ m))
      exact ⟨c,by simp only [Patch.puts,List.foldlM_cons,bind_ok]; exact ⟨_,one,rest⟩⟩
  obtain ⟨c,ok⟩ := run
  rw [(DriverWriters.puts ok).1]
  exact fun q m => ((Patch.puts_exact ok apart).2.1 q m).2

theorem frontAndText : (schedule file 2 240 file.queue).extract 0 128 =
    file.elf ++ file.phdr ++ code := by
  rw [executed.2.1,executed.2.2.replay.written]
  -- Work with disjoint pieces and the checked header lengths, without
  -- normalizing the packed headers or the intermediate array updates.
  let e := file.elf
  let p := file.phdr
  have he : e.size = 64 := validFile.elf
  have hp : p.size = 56 := validFile.phdr
  let tail := file.tail.pieces file.plan.base
  let ps := file.inputs ++ tail ++ [(0,e),(64,p)]
  have trace : file.serial.foldl write (zeros 240) =
      write (zeros 240) (DriverWriters.stores ps) := by
    have empty (b : ByteArray) : write b [] = b := rfl
    simp only [Static.serial,Static.content,Static.tables,Static.headers,ps,tail,e,p,
      show file.frames = [] from rfl,show file.notes = [] from rfl,
      List.foldl_cons,List.foldl_nil,DriverWriters.stores,List.flatMap_nil,List.flatMap_append,
      write_append,empty]
  let span := fun q : Nat × ByteArray => (q.1,q.2.size)
  have spans : ps.map span =
      [(120,8),(144,24),(168,4),(172,4),(176,64),(0,64),(64,56)] := by
    simp only [ps,List.map_append,List.map_cons,List.map_nil,span,he,hp]
    rfl
  have fits : (ps.map span).all (fun q => q.1 + q.2 ≤ 240) = true := by rw [spans]; decide
  have apart : (ps.map span).Pairwise fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 := by
    rw [spans]
    decide
  have exactBytes := slices (zeros 240) ps
    (fun q m => of_decide_eq_true (List.all_eq_true.mp fits _ (List.mem_map_of_mem m)))
    (List.pairwise_map.mp apart)
  have a := exactBytes (0,e) (List.mem_append_right _ List.mem_cons_self)
  have b := exactBytes (64,p) (List.mem_append_right _ (.tail _ List.mem_cons_self))
  have c := exactBytes (120,code) List.mem_cons_self
  dsimp only at a b c
  rw [he] at a
  rw [hp] at b
  rw [trace,ByteArray.extract_eq_extract_append_extract 120 (by decide) (by decide),
    ByteArray.extract_eq_extract_append_extract 64 (by decide) (by decide),a,b]
  exact congrArg (fun x => e ++ p ++ x) c

-- Swap only the first two .text stores, leaving all return tokens intact.
def swapped : List Event :=
  let es := events file 2
  es.take 64 ++ (es.drop 64 |>.take 2).reverse ++ es.drop 66

theorem rejected : joined (jobs file.queue) swapped = false := by decide +kernel

#print axioms switches
#print axioms interleaved
#print axioms executed
#print axioms tailBytes
#print axioms frontAndText
#print axioms rejected
end DriverJobPair.Controls
