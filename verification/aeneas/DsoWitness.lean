import DsoModel
import DsoProvider

/-! A library of 392 bytes that meets every condition of the claim, so that none of the theorems is empty. It has one absolute symbol, `f`.
Bald's parser reads it in the world of `DsoModel`, and a lookup finds `f`. It has no hash table, so Bald goes through the map of names. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_tables bald_dynamic.bald_dso_definitions
open SystemLink (SharedFile Machine)
open SystemLink.Stages (intact tidy firsts answers firsts_get supplier_first)
open Relr.Elf.Objects (FileInfo)
open LinkBytes (bytes bytes_size)
open ParseRun (same)
namespace bald_dynamic
set_option maxRecDepth 8192

section covers
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A library without a `.gnu.hash` section has no hash table that could miss a name. -/
theorem covers_bare {content : cell.MapCell (σ := σ) → Option Map} {d fallback : Slice Std.U8} (assumed : Assumed σ d.val content) (joins : Joins σ)
    (concats : Concats σ) (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {par storage nm as_needed} {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed false = ok (.Ok u)) {f : FileInfo}
    (info : (Machine.format .x86).readInfo 3 62 (bytes d.val) 11 = .ok f) (one : ∃ x, f.sections.toList.filter (·.kind == 6) = [x])
    (bare : ∀ x ∈ f.sections.toList, x.kind ≠ 0x6ffffff6) : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup := by
  intro s source g is
  obtain ⟨e,hs,_,_,comes⟩ := parse_ok assumed.host joins concats arena layouts allocates held small parsed
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  have secs := sections_same comes.headers theirs
  obtain ⟨h,oneH,_⟩ := symbols_same (σ := σ) comes.headers theirs
  obtain ⟨x,one⟩ := one
  rw [secs] at one bare
  obtain ⟨_,g',_,_,oneG⟩ := mapped_single one
  obtain ⟨l,t,s',_,_,isSections,_,_,_,_,_,read,_⟩ := comes.tables g' h oneH oneG
  obtain rfl : s' = s := Option.some.inj (read.source.symm.trans source)
  obtain ⟨⟨x,mem,kind⟩,_⟩ := read.found.hash g (read.hash g is).2
  rw [isSections] at mem
  obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp mem
  exact absurd kind (bare (section_ i hs.val[i]) (List.mem_mapIdx.mpr ⟨i,inside,rfl⟩))
end covers

/-! # The file -/

/-- Its bytes, eight in each number: the header, `.dynsym`, `.dynstr` and `.dynamic` with their contents, and four section headers. -/
def sampleWords : List Nat := [
  0x10102464c457f,0,0x1003e0003,0,0,136,0x38004000000000,0x2000400400000,
  0,0,0,0xfff1001100000001,7,4,
  0x6600,0,0,
  0,0,0,0,0,0,0,0,
  0xb00000000,0,0,64,48,0x100000002,8,24,
  0x300000000,0,0,112,3,0,1,0,
  0x600000000,0,0,120,16,2,8,16]

def sample : ByteArray := ⟨(sampleWords.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w / 256^i)).toArray⟩

def sampleInfo : FileInfo := match (Machine.format .x86).readInfo 3 62 sample 11 with | .ok f => f | .error _ => ⟨#[],0,#[]⟩
def sampleFile : SharedFile := match SharedFile.read "t" "t" sample with | .ok f => f | .error _ => default

theorem sample_info : (Machine.format .x86).readInfo 3 62 sample 11 = .ok sampleInfo := by
  have good : ((Machine.format .x86).readInfo 3 62 sample 11).isOk = true := by decide +kernel
  unfold sampleInfo
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

theorem sample_file : SharedFile.read "t" "t" sample = .ok sampleFile := by
  have good : (SharedFile.read "t" "t" sample).isOk = true := by decide +kernel
  unfold sampleFile
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

theorem sample_tidy : tidy sample = true := by decide +kernel

theorem sample_intact : intact sample sampleFile = true := by
  have names : sampleFile.symbols.toList.flatMap answers = ["f"] := by decide +kernel
  unfold intact
  rw [sample_info]
  dsimp only
  rw [names]
  have one : ((Std.HashSet.ofList ["f"]).size == ["f"].length) = true := by simp [Std.HashSet.size_insert]
  rw [one]
  decide +kernel

/-! # What becomes of it -/

/-- Bald and the reference both read the file, and the same from it. -/
theorem sample_read (wide : System.Platform.numBits = 64) (different : Different) (par storage) :
    ∃ (u : SharedObject (σ := World)) (d fallback : Slice Std.U8), bytes d.val = sample ∧
      SharedObject.parse_with_policy (σ := World) par storage "t" fallback d false false = ok (.Ok u) ∧
      (known u).Reads sampleFile ∧ Looks u sampleFile := by
  have small : sample.size < 2^32 := by decide +kernel
  obtain ⟨d,is⟩ := filed sample small
  obtain ⟨fallback,own⟩ := lettered (s := "t") ⟨by rw [show "t".length = 1 from rfl]; decide,by simp⟩
  have x86 : sampleFile.machine = .x86 := by decide +kernel
  have held {T : Type} {copy : core.marker.Copy T} {o v s} (h : bald_arena_core.StorageOwner.retain_copy_slice (σ := World) copy o v = ok s) : s.val = v.val := by
    rw [← same h]; exact Slice.from_val _ _
  have reference : SharedFile.read "t" (letters fallback.val) (bytes d.val) = .ok sampleFile := by rw [own,is]; exact sample_file
  obtain ⟨u,parsed⟩ := complete (assumed wide different d.val) joins concats arena layouts (returning different d.val) held reference x86
    (by rw [is]; exact sample_tidy) par storage (nm := "t") (by rw [show ("t".toByteArray.size) = 1 from by decide +kernel]; scalar_tac) fallback false
  have few : d.val.length < 24 * 2^32 := by have := congrArg ByteArray.size is; rw [bytes_size] at this; omega
  have tables := covers_bare (assumed wide different d.val) joins concats arena layouts allocates held few parsed (by rw [is]; exact sample_info)
    (by
      have : (sampleInfo.sections.toList.filter (·.kind == 6)).length = 1 := by decide +kernel
      exact List.length_eq_one_iff.mp this)
    (by
      have : (sampleInfo.sections.toList.all fun x => x.kind != 0x6ffffff6) = true := by decide +kernel
      intro x mem; simpa using List.all_eq_true.mp this x mem)
  have intact_ : intact (bytes d.val) sampleFile = true := by rw [is]; exact sample_intact
  exact ⟨u,d,fallback,is,parsed,sound (assumed wide different d.val) joins concats arena layouts allocates held few parsed tables reference x86 intact_,
    looked (assumed wide different d.val) joins concats arena layouts allocates held few parsed tables reference x86 intact_⟩

/-- A list of libraries, as a slice gives it. -/
def listOf {T : Type} : core.iter.traits.collect.IntoIterator (Slice T) T (core.slice.iter.Iter T) where
  iteratorInst := core.iter.traits.iterator.IteratorSliceIter T
  into_iter s := ok ⟨s,0⟩

/-- Bald finds `f` in the library, and its record is about the symbol that the reference has there. -/
theorem sample_found (wide : System.Platform.numBits = 64) (different : Different) (par storage) :
    ∃ (u : SharedObject (σ := World)) (d fallback k : Slice Std.U8) (r : DsoSym), bytes d.val = sample ∧ letters k.val = "f" ∧
      SharedObject.parse_with_policy (σ := World) par storage "t" fallback d false false = ok (.Ok u) ∧
      first_definition listOf (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))) k = ok (some (0,r)) ∧ Of u sampleFile r 0 := by
  obtain ⟨u,d,fallback,is,parsed,_,looks⟩ := sample_read wide different par storage
  obtain ⟨k,name_⟩ := lettered (s := "f") ⟨by rw [show "f".length = 1 from rfl]; decide,by simp⟩
  have val : k.val = [102#u8] := letters_inj (name_.trans (by decide +kernel))
  have free : letters k.val ∉ ({} : SystemLink.Outlook).supplied := by simp
  have supplied_ : sampleFile.supplier {} (letters k.val) = some 0 := by
    have first := supplier_first {} sampleFile free
    rw [firsts_get,name_] at first
    have found : (sampleFile.symbols.toList.find? fun s => "f" ∈ answers s).isSome = true := by decide +kernel
    have few : sampleFile.symbols.size = 1 := by decide +kernel
    rw [← first,← name_] at found
    obtain ⟨i,at_⟩ : ∃ i, sampleFile.supplier {} (letters k.val) = some i := Option.isSome_iff_exists.mp (by simpa using found)
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some at_)
    rw [at_]; congr 1; omega
  have none_ : ¬ ∃ v ∈ sampleFile.versions, letters k.val = v ∨ letters k.val = v ++ "@" ++ v := by
    have : sampleFile.versions = [] := by decide +kernel
    rw [this]; simp
  have ran := first_provider (σ := World) listOf (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))) (it := ⟨_,0⟩) rfl
    (xs := [(0,u)]) (by have := IteratorStream.slice (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))); rwa [Slice.from_val] at this)
    (files := [sampleFile]) (.cons looks .nil) (k := k) (by rw [val]; decide) (by rw [val]; decide) (hash := 0#u32) rfl free
  rcases ran with ⟨_,no⟩ | ⟨n,x,file,r,atX,atFile,run,_,rest⟩
  · rw [no sampleFile (by simp)] at supplied_; cases supplied_
  · match n with
    | 0 =>
      cases atX; cases atFile
      rcases rest with mark | ⟨i,at_,of_⟩
      · exact absurd mark.defined_ none_
      · obtain rfl := Option.some.inj (at_.symm.trans supplied_)
        exact ⟨u,d,fallback,k,r,is,name_,parsed,run,of_⟩
    | n+1 => cases atX

#print axioms sample_read
#print axioms sample_found
end bald_dynamic
