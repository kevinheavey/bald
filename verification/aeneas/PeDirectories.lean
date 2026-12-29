import PeHeaderStage

/-! Windows reads each data directory of the finished file as Bald gives it to the header writer. The stages of the claim about PE links that
have a directory start from this (clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore HeaderParts HeaderEncode HeaderWrites PeHeaderStage
open PeLink
namespace PeDirectories

/-- The directories that the header writer gets, by IMAGE_DIRECTORY_ENTRY_*. The one for the address slots comes with that of the imports. -/
def handed (i : HeaderInputs) : Nat → Nat × Nat
  | 0 => (word i.export_dir 0,word i.export_dir 1)
  | 1 => ((i.import_dirs.val.getD 0 0#u64).val,(i.import_dirs.val.getD 1 0#u64).val)
  | 2 => (word i.resource_dir 0,word i.resource_dir 1)
  | 3 => (word i.exception_dir 0,word i.exception_dir 1)
  | 5 => (i.reloc_rva.val,i.reloc_size.val)
  | 6 => (word i.debug_dir 0,word i.debug_dir 1)
  | 9 => (word i.tls_dir 0,word i.tls_dir 1)
  | 10 => (word i.load_config_dir 0,word i.load_config_dir 1)
  | 13 => (word i.delay_dir 0,word i.delay_dir 1)
  | _ => (0,0)

/-- The two words of each directory, apart from that of the address slots. -/
private def cell (e : Encoded) : Nat → Std.Array Std.U32 2#usize
  | 0 => e.export | 1 => e.import | 2 => e.resource | 3 => e.exception | 5 => e.reloc | 6 => e.debug | 9 => e.tls | 10 => e.load_config | _ => e.delay

/-- Those that Bald can write. -/
def kinds : List Nat := [0,1,2,3,5,6,9,10,13]

private theorem said {i : HeaderInputs} {e : Encoded} {n : Nat} (h : Encodes i e n) : ∀ k ∈ kinds, Says (cell e k) (handed i k).1 (handed i k).2 := by
  simp only [kinds,List.forall_mem_cons]
  exact ⟨h.exports,h.imports,h.resource,h.exception,h.reloc,h.debug,h.tls,h.load_config,h.delay,by simp⟩

/-- A field is of the directory that it is for, and of no empty one but those that are written in any case. -/
private theorem owned (e : Encoded) : ∀ f ∈ directories e, f.1+f.2.1 ≤ 8 ∨ ∃ j a, f ∈ directory j a ∧ (j = 12 ∨ j ∈ [2,10,13] ∨ (size (cell e j)).val ≠ 0) := by
  have maybe : ∀ j, ∀ f ∈ optional j (cell e j), f.1+f.2.1 ≤ 8 ∨ ∃ j a, f ∈ directory j a ∧ (j = 12 ∨ j ∈ [2,10,13] ∨ (size (cell e j)).val ≠ 0) := by
    intro j f m
    unfold HeaderParts.optional at m
    split at m
    · simp at m
    · rename_i some_; exact .inr ⟨j,_,m,.inr (.inr some_)⟩
  intro f m
  simp only [directories,List.mem_append] at m
  rcases m with (((((((( m | m) | m | m) | m) | m) | m) | m) | m) | m) | m
  · simp at m; rcases m with rfl | rfl <;> exact .inl (by simp)
  · exact maybe 5 f m
  · exact maybe 1 f m
  · split at m
    · simp at m
    · exact .inr ⟨12,_,m,.inl rfl⟩
  · exact maybe 3 f m
  · exact maybe 0 f m
  · exact maybe 9 f m
  · exact maybe 6 f m
  · exact .inr ⟨2,_,m,.inr (.inl (by simp))⟩
  · exact .inr ⟨10,_,m,.inr (.inl (by simp))⟩
  · exact .inr ⟨13,_,m,.inr (.inl (by simp))⟩

private theorem written (e : Encoded) : ∀ k ∈ kinds, (k ∈ [2,10,13] ∨ (size (cell e k)).val ≠ 0) → ∀ f ∈ directory k (cell e k), f ∈ directories e := by
  have maybe : ∀ k, (size (cell e k)).val ≠ 0 → optional k (cell e k) = directory k (cell e k) := fun k h => by unfold HeaderParts.optional; rw [ite_eq_right h]
  intro k mem h f m
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [directories,List.mem_append]
  · rw [← maybe 0 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · rw [← maybe 1 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · simp only [cell] at m; simp [m]
  · rw [← maybe 3 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · rw [← maybe 5 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · rw [← maybe 6 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · rw [← maybe 9 (h.resolve_left (by simp))] at m; simp only [cell] at m; simp [m]
  · simp only [cell] at m; simp [m]
  · simp only [cell] at m; simp [m]

/-- **Each directory is the one that the writer got,** or empty if that has no size. Bald's buffer is zero where nothing has written yet. -/
theorem directory_read {file file' : Slice Std.U8} {i : HeaderInputs} {b : ByteArray} {x : PeLink.Meaning.Output} {r : Runtime}
    (program : Program i.dos_stub) (run : write_headers_inner file i = ok (.Ok (),file')) (finished : Finished i file' b) (formed : PeLink.Meaning.Formed x r b)
    (machine : i.options.image.machine.val = x.view.machine.code)
    (blank : ∀ p, offset i.dos_stub i.options.gnu_ld + 24 + tail i ≤ p → p < table i (offset i.dos_stub i.options.gnu_ld) → file.val[p]? = some 0#u8) :
    ∀ k ∈ kinds, x.view.directory k = if (handed i k).2 = 0 then (0,0) else handed i k := by
  obtain ⟨_,at_,_,_⟩ := headers_exact file file' i program run
  obtain ⟨e,plan,holds,left_⟩ := directories_exact file file' i program run
  obtain ⟨past,_,_⟩ := offset_past i.options.gnu_ld program
  dsimp only [Finished] at finished
  generalize offset i.dos_stub i.options.gnu_ld = pe at *
  have within : ∀ p n, p+n ≤ table i pe → (p+n ≤ pe+8 ∨ pe+92 ≤ p) → Relr.Elf.number b p n = num file'.val p n := by
    intro p n top ok
    refine same b _ n p fun j lo hi => finished j (by omega) ?_
    unfold table at top
    rintro (h | h | ⟨k,h⟩)
    · omega
    · omega
    · unfold table at h; omega
  have low : tail i = 88 ∨ tail i = 104 := by unfold tail; split <;> simp
  have o : PeLink.optional b = pe+24 := by
    unfold PeLink.optional signature
    rw [within _ _ (by unfold table; omega) (.inl (by omega)),at_]
  have ends : tail i = 72 + 4*x.view.machine.width := by
    unfold tail narrow_image; rw [machine]; cases x.view.machine <;> rfl
  have frame : x.view.directories = (PeLink.headers b x.view.machine).directories := by
    have := congrArg View.directories formed.sound.framed.read
    exact this
  have field : ∀ p n v, (p,n,v) ∈ directories e → p+n ≤ 136 → Relr.Elf.number b (pe+24+tail i+p) n = v := by
    intro p n v m top
    rw [within _ _ (by unfold table; omega) (.inr (by omega))]
    exact holds _ m
  have count : Relr.Elf.number b (PeLink.optional b+76+4*x.view.machine.width) 4 = 16 := by
    rw [o,show pe+24+76+4*x.view.machine.width = pe+24+tail i+4 by omega]
    exact field 4 4 16 (by simp [directories]) (by omega)
  intro k mem
  have small : k < 16 := by simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at mem; omega
  have twelve : k ≠ 12 := by simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at mem; omega
  have read : x.view.directory k = (Relr.Elf.number b (pe+24+tail i+(8+8*k)) 4,Relr.Elf.number b (pe+24+tail i+(12+8*k)) 4) := by
    unfold View.directory
    rw [frame]
    have count' := count
    rw [o] at count'
    simp only [PeLink.headers,o,count',Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getElem?_range,small,ite_true,Option.map_some,Option.getD_some,Prod.mk.injEq]
    constructor <;> congr 1 <;> omega
  obtain ⟨sizes_,rvas⟩ := said plan k mem
  rw [read]
  by_cases there : k ∈ [2,10,13] ∨ (size (cell e k)).val ≠ 0
  · have all := written e k mem there
    rw [field (8+8*k) 4 (rva (cell e k)).val (all _ (by simp [directory])) (by omega),
      field (12+8*k) 4 (size (cell e k)).val (all _ (by simp [directory])) (by omega),sizes_,rvas]
    split
    · rename_i z; rw [z]
    · rfl
  · have there := not_or.mp there
    have none_ : (size (cell e k)).val = 0 := Classical.not_not.mp there.2
    rw [ite_eq_left (sizes_.symm.trans none_)]
    have zeros : ∀ p, 8+8*k ≤ p → p < 16+8*k → file'.val[pe+24+tail i+p]? = some 0#u8 := by
      intro p lo hi
      rw [left_ _ (by omega) (by omega) fun f m => ?_]
      · exact blank _ (by omega) (by unfold table; omega)
      · rcases owned e f m with h | ⟨j,a,m,h⟩
        · exact .inr (by omega)
        · have : j ≠ k := by
            rintro rfl
            rcases h with h | h | h
            · exact twelve h
            · exact there.1 h
            · exact h none_
          simp only [directory,List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl | rfl <;> dsimp only <;> omega
    have zero : ∀ p, 8+8*k ≤ p → p+4 ≤ 16+8*k → Relr.Elf.number b (pe+24+tail i+p) 4 = 0 := by
      intro p lo hi
      rw [within _ _ (by unfold table; omega) (.inr (by omega))]
      have : (file'.val.drop (pe+24+tail i+p)).take 4 = List.replicate 4 0#u8 := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_take,List.getElem?_drop,List.getElem?_replicate]
        split
        · rw [Nat.add_assoc]; exact zeros _ (by omega) (by omega)
        · rfl
      unfold num
      rw [this]; rfl
    rw [zero _ (by omega) (by omega),zero _ (by omega) (by omega)]

#print axioms directory_read
end PeDirectories
