import LoaderPacked
import PackedReads

/-! The claim about whole links reads all addresses of the packed table from the section that Bald wrote. -/
open Aeneas Aeneas.Std Result bald_output_dyn_relocs
open LinkBytes (bytes)
open LoaderIplt (Image Layout Dynamic)
namespace LoaderPackedRead
variable {σ : Type} [Foreign σ] {layout : Layout σ} {dynamic : Dynamic σ} {out : Image} {id : bald_layout_merge_types.OutputSectionId} {table : LoaderIplt.Section} {ws : Slice Std.U64}

/-- `encodeSites` in `RelrEncode` proves that Bald's encoder makes these words from the addresses `xs`. If a retry of the layout left room but no address, the strict reader refuses the padding,
although a loader does nothing for it. -/
theorem in_file (x64 : layout.arch = .X86_64) (section_ : dynamic.relr_dyn_sec = some id) (at_ : layout.outsecs.val[id.val]? = some table) (bits : table.sh_type ≠ 8#u32)
    (whole : table.size.val % 8 = 0) (fits : ws.val.length ≤ table.size.val/8) (len : out.bytes.len.val = out.bytes.ptr.val.length)
    (room : table.offset.val+table.size.val ≤ out.bytes.ptr.val.length) {xs : List Nat} (encoded : ws.val.map (·.val) = Relr.encode 8 xs) (sorted : xs.Pairwise (· < ·))
    (even : ∀ x ∈ xs, x % 2 = 0) (top : Nat) (below : ∀ x ∈ xs, x ≤ top) (far : top+504*(table.size.val/8+1) < 2^64) (some_ : xs = [] → table.size.val = 0) :
    ∃ out', write_relr out layout dynamic (some ws) = ok (.Ok (),out') ∧ (∀ j, j < table.offset.val ∨ table.offset.val+table.size.val ≤ j → out'.bytes.ptr.val[j]? = out.bytes.ptr.val[j]?) ∧
      Relr.readIncremental (Relr.Elf.payload (bytes out'.bytes.ptr.val) (some ⟨table.addr.val,table.offset.val,table.size.val⟩)) = some xs := by
  obtain ⟨out',run,held⟩ := LoaderPacked.packed x64 section_ at_ bits whole fits len room
  have count : (Relr.encode 8 xs).length = ws.val.length := by rw [← encoded,List.length_map]
  have size : 8*(table.size.val/8) = table.size.val := by omega
  have read := PackedReads.table (l := out'.bytes.ptr.val) (p := table.offset.val) (a := table.addr.val) (n := table.size.val/8) sorted even (by rw [count]; exact fits)
    (by rw [held.long,size]; exact room) (by rw [← encoded,List.length_map]; exact held.word) top below far (fun e => by rw [some_ e])
  rw [size] at read
  refine ⟨out',run,fun j far => held.rest j ?_,read⟩
  simp only [List.length_append,List.length_map,List.length_replicate]
  omega

#print axioms in_file
end LoaderPackedRead
