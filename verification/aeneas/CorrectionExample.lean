import CorrectionRows
import RangeStores

/-! Two uses of a DLL's data: four bytes at 0x2000 with the slot at 0x3008, and eight at 0x2010 with the slot at 0x3010. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_fast_reloc
open PeBytes (raw)
open PeLink.Tables (leBytes)
open RangeStores CorrectionRows
namespace CorrectionExample
set_option linter.unusedSimpArgs false

def uses : List Row := [Array.make 3#usize [0x3008#u32,0x2000#u32,32#u32],Array.make 3#usize [0x3010#u32,0x2010#u32,64#u32]]
def room : Slice Std.U8 := .from (List.replicate 36 0xcc#u8) (by simp; scalar_tac)

theorem loop_runs (rs : List Row) : ∀ (bytes : Slice Std.U8) (k : Std.Usize), k.val+12+12*rs.length ≤ bytes.val.length →
    ∃ out, corrections.write_corrections_loop (E := Unit) over (rs.map core.result.Result.Ok) bytes k = ok (.Ok (),out) := by
  induction rs with
  | nil => exact fun bytes k _ => ⟨bytes,loop_done (by simp [corrections.write_corrections_loop.body,over])⟩
  | cons r rs ih =>
    intro bytes k fits
    simp only [List.length_cons] at fits
    have cap : bytes.val.length ≤ Std.Usize.max := bytes.property
    have row : corrections.ROW.val = 12 := by simp [corrections.ROW]
    obtain ⟨n,plus,wrap,is⟩ := Straight.plusSize k corrections.ROW (by omega)
    obtain ⟨out,put,are⟩ := put_row bytes n r (by omega)
    have size : out.val.length = bytes.val.length := by
      have := congrArg List.length are
      rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length,rowBytes_length]; omega),PeBytes.raw_length] at this
    have step : corrections.write_corrections_loop.body (E := Unit) over ((r::rs).map core.result.Result.Ok) bytes k = ok (.cont (rs.map core.result.Result.Ok,out,n)) := by
      unfold corrections.write_corrections_loop.body
      simp [over,plus,wrap,lift,core.result.Result.Insts.CoreOpsTry.branch,put]
    obtain ⟨last,rest⟩ := ih out n (by omega)
    exact ⟨last,(loop_cont step).trans rest⟩

theorem listed {T : Type} : ∀ l : List T, IteratorStream.Reads (over (T := T)).next l l
  | [] => .nil (j := []) rfl
  | _::l => .cons rfl (listed l)

/-- **The list has the version and then both uses.** -/
theorem both_listed : ∃ out, corrections.write_corrections (E := Unit) over room (uses.map core.result.Result.Ok) = ok (.Ok (),out) ∧
    raw out.val = [0,0,1,0x3008,0x2000,32,0x3010,0x2010,64].flatMap (leBytes 4) := by
  obtain ⟨b,put,are⟩ := put_row room 0#usize (Array.make 3#usize [0#u32,0#u32,1#u32]) (by simp [room])
  have size : b.val.length = 36 := by
    have := congrArg List.length are
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length,rowBytes_length]; simp [room]),PeBytes.raw_length,show room.val.length = 36 by simp [room]] at this
  obtain ⟨out,rest⟩ := loop_runs uses b 0#usize (by rw [size]; simp [uses])
  have run : corrections.write_corrections (E := Unit) over room (uses.map core.result.Result.Ok) = ok (.Ok (),out) := by
    unfold corrections.write_corrections
    rw [put]; exact (bind_ok _ _).trans rest
  obtain ⟨ws,same,bytes⟩ := corrections_written over (listed _) (by simp [room,uses]) run
  have same : ws = uses := (List.map_injective_iff.mpr (fun _ _ h => core.result.Result.Ok.inj h) same).symm
  exact ⟨out,run,by rw [bytes,same]; rfl⟩

#print axioms both_listed
end CorrectionExample
