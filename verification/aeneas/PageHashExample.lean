import MachoPageExample

/-! Two pages, one of them with a hash that is out of date, for which the assumptions about page hashes hold. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoLink.Tables (pageHashes)
open MachoSeal (digest)
open MachoPageHash (bytes)
open MachoPageExample (hashed hashed_is agrees)
namespace PageHashExample

/-- A page of ones and four more bytes. -/
def file : Slice Std.U8 := .from (List.replicate 4096 1#u8 ++ [2#u8,3#u8,4#u8,5#u8]) (by rw [List.length_append,List.length_replicate]; scalar_tac)

/-- The hash of the second page is out of date. -/
def stale : Slice (Std.Array Std.U8 32#usize) := .from [hashed ((bytes file).extract 0 4096),Array.repeat 32#usize 0#u8] (by scalar_tac)

theorem length : file.val.length = 4100 := by
  rw [file,Slice.from_val,List.length_append,List.length_replicate]; rfl

/-- **Hashing all pages, in parallel, gives the Lean linker's hashes, and so does hashing the second page again.** -/
theorem rehashed : (∃ out, page_hashes (.mk (fun _ => .at 1 .whole .whole) id fun _ => .alone) file = ok out ∧
      (out.val.map digest).toArray = pageHashes (bytes file) 4100 4096) ∧
    ∃ out, rehash_pages file stale ⟨4096#usize,4100#usize⟩ = ok out ∧ (out.val.map digest).toArray = pageHashes (bytes file) 4100 4096 := by
  have room : file.val.length + 4096 ≤ Std.Usize.max := by rw [length]; scalar_tac
  have all := MachoPageHash.all_pages agrees (.mk (fun _ => .at 1 .whole .whole) id fun _ => .alone) file room
  have again := MachoPageHash.rehash agrees file stale ⟨4096#usize,4100#usize⟩ room (by rw [length]; decide) (by rw [length]; rfl) (by
    intro i h part
    match i, h with
    | 0, _ => rw [length]; exact hashed_is _
    | 1, _ => rcases part with part | part <;> exact absurd part (by decide))
  rw [length] at all again
  exact ⟨all,again⟩

#print axioms rehashed
end PageHashExample
