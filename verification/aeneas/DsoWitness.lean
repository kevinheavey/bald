import DsoModel
import DsoProvider

/-! A library of 392 bytes that meets every condition of the claim, so that none of the theorems is empty. It has one absolute symbol, `f`.
Bald's parser reads it in the world of `DsoModel`, and a lookup finds `f`. It has no hash table, so Bald goes through the map of names. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_tables bald_dynamic.bald_dso_definitions
open SystemLink (SharedFile Machine)
open SystemLink.Stages (intact tidy firsts answers firsts_get supplier_first strict wellNamed)
open Relr.Elf.Objects (FileInfo)
open LinkBytes (bytes bytes_size)
open ParseRun (same)
namespace bald_dynamic
set_option maxRecDepth 8192

section covers
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A library without a `.gnu.hash` section has no hash table that could miss a name. -/
theorem covers_bare {content : cell.MapCell (σ := σ) → Option Map} {d fallback : Slice Std.U8} (assumed : Assumed σ d.val content) (joins : Joins σ)
    (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (small : d.val.length < 24 * 2^32) {par storage nm as_needed lld} {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed lld = ok (.Ok u)) {f : FileInfo}
    (info : (Machine.format .x86).readInfo 3 62 (bytes d.val) 11 = .ok f) (one : ∃ x, f.sections.toList.filter (·.kind == 6) = [x])
    (bare : ∀ x ∈ f.sections.toList, x.kind ≠ 0x6ffffff6) : ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup := by
  intro s source g is
  obtain ⟨e,hs,_,_,comes⟩ := parse_ok assumed.host joins arena layouts allocates held small parsed
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  have secs := sections_same comes.headers theirs
  obtain ⟨h,oneH,_⟩ := symbols_same (σ := σ) comes.headers theirs
  obtain ⟨x,one⟩ := one
  rw [secs] at one bare
  obtain ⟨_,g',_,_,oneG⟩ := mapped_single one
  obtain ⟨l,t,s',_,_,isSections,_,_,_,_,_,read,_⟩ := comes.tables g' h oneH oneG
  obtain rfl : s' = s := Option.some.inj (read.source.symm.trans source)
  obtain ⟨x,mem,kind,_⟩ := read.found.hash g (read.hash g is).2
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
theorem sample_read (wide : System.Platform.numBits = 64) (par storage) :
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
  obtain ⟨u,parsed⟩ := complete (assumed wide d.val) joins arena layouts allocates (returning wide d.val) held reference x86
    (by rw [is]; exact sample_tidy) par storage (nm := "t") (by rw [show ("t".toByteArray.size) = 1 from by decide +kernel]; scalar_tac) fallback false
  have few : d.val.length < 24 * 2^32 := by have := congrArg ByteArray.size is; rw [bytes_size] at this; omega
  have tables := covers_bare (assumed wide d.val) joins arena layouts allocates held few parsed (by rw [is]; exact sample_info)
    (by
      have : (sampleInfo.sections.toList.filter (·.kind == 6)).length = 1 := by decide +kernel
      exact List.length_eq_one_iff.mp this)
    (by
      have : (sampleInfo.sections.toList.all fun x => x.kind != 0x6ffffff6) = true := by decide +kernel
      intro x mem; simpa using List.all_eq_true.mp this x mem)
  have intact_ : intact (bytes d.val) sampleFile = true := by rw [is]; exact sample_intact
  exact ⟨u,d,fallback,is,parsed,sound (assumed wide d.val) joins arena layouts allocates held few parsed tables reference x86 intact_,
    looked (assumed wide d.val) joins arena layouts allocates held few parsed tables reference x86 intact_⟩

/-- A list of libraries, as a slice gives it. -/
def listOf {T : Type} : core.iter.traits.collect.IntoIterator (Slice T) T (core.slice.iter.Iter T) where
  iteratorInst := core.iter.traits.iterator.IteratorSliceIter T
  into_iter s := ok ⟨s,0⟩

/-- The library supplies `f` with its first symbol, and it defines no versions. -/
theorem sample_supplies {k : Slice Std.U8} (name_ : letters k.val = "f") : sampleFile.supplier {} (letters k.val) = some 0 ∧
    ¬ ∃ v ∈ sampleFile.versions, letters k.val = v ∨ letters k.val = v ++ "@" ++ v := by
  have free : letters k.val ∉ ({} : SystemLink.Outlook).supplied := by simp
  refine ⟨?_,?_⟩
  · have first := supplier_first {} sampleFile free
    rw [firsts_get,name_] at first
    have found : (sampleFile.symbols.toList.find? fun s => "f" ∈ answers s).isSome = true := by decide +kernel
    have few : sampleFile.symbols.size = 1 := by decide +kernel
    rw [← first,← name_] at found
    obtain ⟨i,at_⟩ : ∃ i, sampleFile.supplier {} (letters k.val) = some i := Option.isSome_iff_exists.mp (by simpa using found)
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some at_)
    rw [at_]; congr 1; omega
  · have : sampleFile.versions = [] := by decide +kernel
    rw [this]; simp

/-- Bald finds `f` in the library, and its record is about the symbol that the reference has there. -/
theorem sample_found (wide : System.Platform.numBits = 64) (par storage) :
    ∃ (u : SharedObject (σ := World)) (d fallback k : Slice Std.U8) (r : DsoSym), bytes d.val = sample ∧ letters k.val = "f" ∧
      SharedObject.parse_with_policy (σ := World) par storage "t" fallback d false false = ok (.Ok u) ∧
      first_definition listOf (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))) k = ok (some (0,r)) ∧ Of u sampleFile r 0 := by
  obtain ⟨u,d,fallback,is,parsed,_,looks⟩ := sample_read wide par storage
  obtain ⟨k,name_⟩ := lettered (s := "f") ⟨by rw [show "f".length = 1 from rfl]; decide,by simp⟩
  have val : k.val = [102#u8] := letters_inj (name_.trans (by decide +kernel))
  have free : letters k.val ∉ ({} : SystemLink.Outlook).supplied := by simp
  obtain ⟨supplied_,none_⟩ := sample_supplies name_
  have ran := first_provider (σ := World) listOf (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))) (it := ⟨_,0⟩) rfl
    (xs := [(0,u)]) (by have := IteratorStream.slice (.from [(0,u)] (by simp; scalar_tac) : Slice (Nat × SharedObject (σ := World))); rwa [Slice.from_val] at this)
    (files := [sampleFile]) (.cons looks .nil) (k := k) (by rw [val]; decide) (by rw [val]; decide) (hash := _) rfl free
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

/-! # A library with a hash table

The same library with a `.gnu.hash` section of 32 bytes: one bucket that starts with symbol 1, a filter that lets everything through, and the hash of `f`. -/

def tabledWords : List Nat := [
  0x10102464c457f,0,0x1003e0003,0,0,168,0x38004000000000,0x2000500400000,
  0,0,0,0xfff1001100000001,7,4,
  0x6600,0,0,
  0x100000001,0x600000001,0xffffffffffffffff,0x2b60b00000001,
  0,0,0,0,0,0,0,0,
  0xb00000000,0,0,64,48,0x100000002,8,24,
  0x300000000,0,0,112,3,0,1,0,
  0x600000000,0,0,120,16,2,8,16,
  0x6ffffff600000000,0,0,136,32,1,8,0]

def tabledBytes : List Std.U8 := tabledWords.flatMap fun w => (List.range 8).map fun i => ⟨BitVec.ofNat 8 (w / 256^i)⟩
def tabledInfo : FileInfo := match (Machine.format .x86).readInfo 3 62 (bytes tabledBytes) 11 with | .ok f => f | .error _ => ⟨#[],0,#[]⟩
def tabledFile : SharedFile := match SharedFile.read "t" "t" (bytes tabledBytes) with | .ok f => f | .error _ => default

theorem tabled_info : (Machine.format .x86).readInfo 3 62 (bytes tabledBytes) 11 = .ok tabledInfo := by
  have good : ((Machine.format .x86).readInfo 3 62 (bytes tabledBytes) 11).isOk = true := by decide +kernel
  unfold tabledInfo
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

theorem tabled_file : SharedFile.read "t" "t" (bytes tabledBytes) = .ok tabledFile := by
  have good : (SharedFile.read "t" "t" (bytes tabledBytes)).isOk = true := by decide +kernel
  unfold tabledFile
  split
  · assumption
  · rename_i h; rw [h] at good; cases good

theorem tabled_tidy : tidy (bytes tabledBytes) = true := by decide +kernel

theorem tabled_strict : strict (bytes tabledBytes) = true := by decide +kernel
theorem tabled_named : wellNamed (bytes tabledBytes) = true := by decide +kernel

theorem tabled_intact : intact (bytes tabledBytes) tabledFile = true := by
  have names : tabledFile.symbols.toList.flatMap answers = ["f"] := by decide +kernel
  unfold intact
  rw [tabled_info]
  dsimp only
  rw [names]
  have one : ((Std.HashSet.ofList ["f"]).size == ["f"].length) = true := by simp [Std.HashSet.size_insert]
  rw [one]
  decide +kernel

/-- One record of the right size. -/
theorem one_row {T : Type} {n : Nat} {R : List Std.U8 → T → Prop} {s : List Std.U8} {t : List T} (rows : Rows n R s t) (one : t.length = 1) : ∃ x, t = [x] ∧ R (s.take n) x := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
  exact ⟨x,rfl,by simpa [Stub.field] using rows.2 0 x rfl⟩

section table
open Stub (unsigned field)
open bald_dso_gnu_hash (Lookup GnuHash)
open HashedNames (entry found admits)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Whatever table Bald reads from this file leads to its definition, in every world with the GNU hash. -/
theorem tabled_covers {content : cell.MapCell (σ := σ) → Option Map} {d fallback : Slice Std.U8} (assumed : Assumed σ d.val content) (joins : Joins σ)
    (arena : Arena σ) (layouts : Layouts σ) (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    (raw : Casts σ U8.Insts.BytemuckPodPod 1 fun l x => l = [x]) (hashes : ∀ t : Slice Std.U8, bald_elf_hash.gnu_hash (σ := σ) t = ok (hashOf t.val))
    (is : d.val = tabledBytes) {par storage nm as_needed lld} {u : SharedObject (σ := σ)}
    (parsed : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d as_needed lld = ok (.Ok u)) :
    ∀ s : Source (σ := σ), u.defs.source = some s → Covers σ s.lookup := by
  intro s source g isG
  have size_ : d.val.length = 488 := by rw [is]; decide +kernel
  obtain ⟨e,hs,_,_,comes⟩ := parse_ok assumed.host joins arena layouts allocates held (by omega) parsed
  have info : (Machine.format .x86).readInfo 3 62 (bytes d.val) 11 = .ok tabledInfo := by rw [is]; exact tabled_info
  obtain ⟨st,strings,theirs⟩ := SystemLink.tabulated (machine := 62) info
  have secs := sections_same comes.headers theirs
  obtain ⟨h,oneH,_⟩ := symbols_same (σ := σ) comes.headers theirs
  have one : ∃ x, tabledInfo.sections.toList.filter (·.kind == 6) = [x] :=
    List.length_eq_one_iff.mp (show (tabledInfo.sections.toList.filter (·.kind == 6)).length = 1 by decide +kernel)
  obtain ⟨x6,one⟩ := one
  rw [secs] at one
  obtain ⟨_,g',_,_,oneG⟩ := mapped_single one
  obtain ⟨l,t,s',_,isData,isSections,isEhdr,_,_,_,_,read,_⟩ := comes.tables g' h oneH oneG
  obtain rfl : s' = s := Option.some.inj (read.source.symm.trans source)
  -- What the section headers say.
  have about (y : bald_elf_abi.Shdr) (mem : y ∈ hs.val) :
      (y.sh_type.val = 11 → y.sh_offset.val = 64 ∧ y.sh_size.val = 48 ∧ y.sh_link.val = 2 ∧ y.sh_info.val = 1) ∧
      (y.sh_type.val = 3 → y.sh_offset.val = 112 ∧ y.sh_size.val = 3) ∧ (y.sh_type.val = 0x6ffffff6 → y.sh_offset.val = 136 ∧ y.sh_size.val = 32) := by
    have all : (tabledInfo.sections.toList.all fun x => (x.kind != 11 || x.start == 64 && x.size == 48 && x.link == 2 && x.info == 1) &&
        (x.kind != 3 || x.start == 112 && x.size == 3) && (x.kind != 0x6ffffff6 || x.start == 136 && x.size == 32)) = true := by decide +kernel
    obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp mem
    have := List.all_eq_true.mp all (section_ i hs.val[i]) (by rw [secs]; exact List.mem_mapIdx.mpr ⟨i,inside,rfl⟩)
    simp only [section_,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,ne_eq] at this
    omega
  obtain ⟨isH,kindH⟩ := List.mem_filter.mp (show h ∈ hs.val.filter (fun s => s.sh_type.val = 11) by rw [oneH]; exact List.mem_singleton_self _)
  have atH := (about h isH).1 (by simpa using kindH)
  -- The bytes of the table.
  obtain ⟨x,mem,kind,d',table,n,c,isD,n_,cast,ident,parse⟩ := read.found.hash g (read.hash g isG).2
  rw [isSections] at mem
  have atX := (about x mem).2.2 kind
  rw [isData] at isD
  obtain ⟨len,cells⟩ := cast_ok assumed.host raw cast (by decide)
  have table_ : table.val = field tabledBytes 136 32 := by
    have long : table.val.length = 32 := by rw [len,n_,atX.2]
    have short : (field tabledBytes 136 32).length = 32 := by decide +kernel
    apply List.ext_getElem (long.trans short.symm)
    intro i a b
    have row := cells.row i _ (List.getElem?_eq_getElem a)
    rw [isD,is,atX.1,Nat.mul_one] at row
    have room : 136 + i < tabledBytes.length := by rw [show tabledBytes.length = 488 by decide +kernel]; omega
    rw [Stub.single _ _ room] at row
    simp only [field,List.getElem_take,List.getElem_drop]
    exact (List.singleton_inj.mp row).symm
  have wide : c ≠ 1#u8 := by
    rw [isEhdr,comes.headers.file.ident,is] at ident
    have : ((field tabledBytes 0 64).take 16)[15]? = some 0#u8 := by decide +kernel
    rw [this] at ident
    rw [← Option.some.inj ident]; decide
  rw [decide_eq_false wide] at parse
  have rows := read.found.rows
  have count := read.found.count
  rw [atH.2.1] at count
  have big : 2^63 ≤ Std.Usize.max := by
    have : Std.Usize.numBits = 64 := by rw [Std.Usize.numBits_def]; exact assumed.host.wide
    rw [Std.Usize.max,this]; decide
  obtain ⟨_,total,spells⟩ := table_ok assumed.words assumed.wides (by simp; omega) big parse
  rw [table_] at spells
  obtain ⟨first,shift,bloom,buckets,chains⟩ := g
  obtain ⟨first_,shift_,filter,bucket,m,chain_⟩ := spells
  simp only [Bool.false_eq_true,ite_false] at first_ shift_ bucket chain_ total
  have v4 : unsigned (field (field tabledBytes 136 32) 4 4) = 1 := by decide +kernel
  have v12 : unsigned (field (field tabledBytes 136 32) 12 4) = 6 := by decide +kernel
  have v8 : unsigned (field (field tabledBytes 136 32) 8 4) = 1 := by decide +kernel
  have v0 : unsigned (field (field tabledBytes 136 32) 0 4) = 1 := by decide +kernel
  rw [v4] at first_
  rw [v12] at shift_
  rw [v0,v8] at bucket chain_
  obtain rfl : first = 1#u32 := UScalar.eq_of_val_eq first_
  obtain rfl : shift = 6#u32 := UScalar.eq_of_val_eq shift_
  have syms : t.syms.val.length = 2 := by omega
  have total : 1 + chains.val.length = 2 := by simpa [syms] using total
  obtain ⟨w1,isBuckets,w1_⟩ := one_row bucket (by have := bucket.1; rw [show (field (field tabledBytes 136 32) (16+1*8) (1*4)).length = 4 by decide +kernel] at this; omega)
  obtain ⟨w2,isChains,w2_⟩ := one_row chain_ (by omega)
  obtain rfl : w1 = 1#u32 := UScalar.eq_of_val_eq (w1_.trans (by decide +kernel))
  have w2_ : w2.val = 177675 := by
    refine Eq.trans w2_ ?_
    have long : 4 ≤ m := by
      have := chain_.1
      rw [isChains] at this
      simp only [field,List.length_take,List.length_cons,List.length_nil] at this; omega
    rw [show (field (field tabledBytes 136 32) (16+1*8+1*4) m).take 4 = field (field tabledBytes 136 32) 28 4 by simp [field,List.take_take,Nat.min_eq_left long]]
    decide +kernel
  obtain rfl : w2 = 177675#u32 := UScalar.eq_of_val_eq w2_
  refine ⟨hashOf,hashes,fun text i some_ => ?_⟩
  -- The only definition is symbol 1, `f`.
  have strtab : t.strtab.val = [0#u8,102#u8,0#u8] := by
    obtain ⟨y,at_,k3,_,are,_⟩ := read.found.names
    rw [isSections] at at_
    have atY := (about y (List.mem_of_getElem? at_)).2.1 k3
    rcases are with are | zero
    · rw [are,isData,is,atY.1,atY.2]; decide +kernel
    · omega
  unfold entry at some_
  rw [read.syms] at some_
  have low : i < 2 := by
    by_contra high
    rw [List.getElem?_eq_none (by omega)] at some_
    exact some_ rfl
  have inside : i < t.syms.val.length := by omega
  rw [List.getElem?_eq_getElem inside] at some_
  have row := rows.row i _ (List.getElem?_eq_getElem inside)
  rw [isData,is,atH.1] at row
  dsimp only at some_
  split at some_
  case isFalse => exact absurd rfl some_
  rename_i shown
  obtain ⟨_,spelt,eligible⟩ := shown
  match i, low with
  | 0, _ =>
    have zero : unsigned (field (field tabledBytes (64+0*24) 24) 4 1) = 0 := by decide +kernel
    have := row.info
    rw [zero] at this
    exact absurd (by omega) eligible.2.2.1
  | 1, _ =>
    have one_ : unsigned (field (field tabledBytes (64+1*24) 24) 0 4) = 1 := by decide +kernel
    have := row.label
    rw [one_] at this
    rw [this,read.strtab,strtab] at spelt
    have text_ : text = [102#u8] := by
      match text, spelt with
      | [], h => simp at h
      | [a], h => simp at h; rw [h]
      | a::b::r, h => have := congrArg List.length h; simp at this
    subst text_
    cases bloom with
    | Narrow b => exact absurd filter.1 (by decide)
    | Wide b =>
      obtain ⟨_,filter⟩ := filter
      rw [v8] at filter
      obtain ⟨w,isB,w_⟩ := one_row filter (by have := filter.1; rw [show (field (field tabledBytes 136 32) 16 (1*8)).length = 8 by decide +kernel] at this; omega)
      obtain rfl : w = 18446744073709551615#u64 := UScalar.eq_of_val_eq (w_.trans (by decide +kernel))
      unfold found admits
      simp only [isB,isBuckets,isChains]
      decide +kernel
end table

/-- Bald accepts the library with the table, reads the same from it as the reference, and a lookup of any name agrees with the reference. That holds in both modes. -/
theorem tabled_read_any (wide : System.Platform.numBits = 64) (lld par storage) :
    ∃ (u : SharedObject (σ := World)) (d fallback : Slice Std.U8), d.val = tabledBytes ∧
      SharedObject.parse_with_policy (σ := World) par storage "t" fallback d false lld = ok (.Ok u) ∧
      (known u).Reads tabledFile ∧ Looks u tabledFile := by
  have long : tabledBytes.length = 488 := by decide +kernel
  obtain ⟨d,is⟩ : ∃ d : Slice Std.U8, d.val = tabledBytes := ⟨.from tabledBytes (by rw [long]; scalar_tac),Slice.from_val _ _⟩
  obtain ⟨fallback,own⟩ := lettered (s := "t") ⟨by rw [show "t".length = 1 from rfl]; decide,by simp⟩
  have x86 : tabledFile.machine = .x86 := by decide +kernel
  have held {T : Type} {copy : core.marker.Copy T} {o v s} (h : bald_arena_core.StorageOwner.retain_copy_slice (σ := World) copy o v = ok s) : s.val = v.val := by
    rw [← same h]; exact Slice.from_val _ _
  have reference : SharedFile.read "t" (letters fallback.val) (bytes d.val) = .ok tabledFile := by rw [own,is]; exact tabled_file
  obtain ⟨u,parsed⟩ := complete_any (assumed wide d.val) joins arena layouts allocates (returning wide d.val) held reference x86
    (by rw [is]; exact tabled_tidy) (fun _ => by rw [is]; exact tabled_strict) par storage (nm := "t") (by rw [show ("t".toByteArray.size) = 1 from by decide +kernel]; scalar_tac) fallback false
  have few : d.val.length < 24 * 2^32 := by rw [is,long]; decide
  have tables := tabled_covers (assumed wide d.val) joins arena layouts allocates held raw_bytes (fun _ => rfl) is parsed
  have intact_ : intact (bytes d.val) tabledFile = true := by rw [is]; exact tabled_intact
  exact ⟨u,d,fallback,is,parsed,sound_any (assumed wide d.val) joins arena layouts allocates held few parsed tables reference x86 intact_ (fun _ => by rw [is]; exact tabled_named),
    looked_any (assumed wide d.val) joins arena layouts allocates held few parsed tables reference x86 intact_ (fun _ => by rw [is]; exact tabled_named)⟩

/-- Bald accepts the library with the table, reads the same from it as the reference, and a lookup of any name agrees with the reference. -/
theorem tabled_read (wide : System.Platform.numBits = 64) (par storage) :
    ∃ (u : SharedObject (σ := World)) (d fallback : Slice Std.U8), d.val = tabledBytes ∧
      SharedObject.parse_with_policy (σ := World) par storage "t" fallback d false false = ok (.Ok u) ∧
      (known u).Reads tabledFile ∧ Looks u tabledFile :=
  tabled_read_any wide false par storage

#print axioms tabled_read_any
#print axioms sample_read
#print axioms sample_found
#print axioms tabled_covers
#print axioms tabled_read
end bald_dynamic
