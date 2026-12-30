import PeLinkMirror
import PeLinkRuns
import PeLinkShownMingw

/-! **An example for import libraries of the older kind**, with the program of `PeLinkShownMingw`: the members of MinGW's `libkernel32.a` that it loads, section by section as they are in the
library, and a record of another library for `MessageBoxA`. -/
namespace PeLink.Meaning.OlderExample
open CoreLink PeLink.Link ShownMingw Mirror
set_option maxRecDepth 100000

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def piece (title : String) (data : List UInt8) (fixups : List Fixup) (align : Nat := 4) (flags : Nat := 0xc0000040) : Section :=
  { name := title, flags, align := some align, size := data.length, data := bytes data, fixups := fixups.toArray, comdat := none }
/-- IMAGE_REL_AMD64_ADDR32NB. -/
def leads (offset target : Nat) : Fixup := { offset, kind := 3, target }
/-- A name that is only for this file, and one for all. -/
def own (title : String) (n : Nat) : Symbol := ⟨title,.inside n,0,3,false,none⟩
def shared (title : String) (n : Nat) : Symbol := ⟨title,.inside n,0,2,false,none⟩
def wanted (title : String) : Symbol := ⟨title,.undefined,0,2,false,none⟩
def member (title : String) (sections : List Section) (symbols : List Symbol) : Loaded :=
  .object { path := "libkernel32.a(" ++ title ++ ")", machine := some .x64, sections := sections.toArray, symbols := symbols.toArray, directives := [], features := 0, handlers := #[] }

/-- The sections that `dlltool` always makes first. -/
def blank (align : Nat) : List Section := [piece ".text" [] [] align 0x60000020,piece ".data" [] [] align,piece ".bss" [] [] align 0xc0000080]

def front : Loaded := member "libkernel32h.o" (blank 16 ++ [piece ".idata$2" (List.replicate 20 0) [leads 0 0,leads 12 3,leads 16 1],piece ".idata$5" [] [],piece ".idata$4" [] []])
  [own ".idata$4" 5,own ".idata$5" 4,shared "_head_lib64_libkernel32_a" 3,wanted "__lib64_libkernel32_a_iname"]
def last : Loaded := member "libkernel32t.o" (blank 16 ++ [piece ".idata$4" (List.replicate 8 0) [],piece ".idata$5" (List.replicate 8 0) [],
    piece ".idata$7" [0x4b,0x45,0x52,0x4e,0x45,0x4c,0x33,0x32,0x2e,0x64,0x6c,0x6c,0,0,0,0] []]) [shared "__lib64_libkernel32_a_iname" 5]
/-- The member for one function. `text` is its hint and its name. -/
def function (title symbol : String) (text : List UInt8) : Loaded :=
  member title ([piece ".text" [0xff,0x25,0,0,0,0,0x90,0x90] [{ offset := 2, kind := 4, target := 1 }] 4 0x60000020,piece ".data" [] [],piece ".bss" [] [] 4 0xc0000080,
      piece ".idata$7" (List.replicate 4 0) [leads 0 2] 4 0xc0000000,piece ".idata$5" (List.replicate 8 0) [leads 0 3] 4 0xc0000000,
      piece ".idata$4" (List.replicate 8 0) [leads 0 3] 4 0xc0000000,piece ".idata$6" text [] 2 0xc0000000])
    [shared symbol 0,shared ("__imp_" ++ symbol) 4,wanted "_head_lib64_libkernel32_a",own ".idata$6" 6]
def console : Loaded := function "libkernel32s00743.o" "GetStdHandle" [0xe8,0x02,0x47,0x65,0x74,0x53,0x74,0x64,0x48,0x61,0x6e,0x64,0x6c,0x65,0,0]
def write : Loaded := function "libkernel32s01563.o" "WriteFile" [0x1c,0x06,0x57,0x72,0x69,0x74,0x65,0x46,0x69,0x6c,0x65,0]
def box : ImportFile := ⟨"windows.0.52.0.lib",.x64,"user32.dll","MessageBoxA",.code,.named "MessageBoxA" 513⟩

/-- The names of all files, each with its file and symbol. -/
def names : List (Global PeLink.Claim) := [("__lib64_libkernel32_a_iname",2,0),("_head_lib64_libkernel32_a",1,2),("GetStdHandle",3,0),("__imp_GetStdHandle",3,1),("WriteFile",4,0),
  ("__imp_WriteFile",4,1),("__imp_MessageBoxA",5,0),("MessageBoxA",5,1)].map fun p => ⟨p.1,some ⟨p.2.1,p.2.2,.regular⟩,true,true⟩

/-- The first file is the linker's own. -/
def link : Link :=
  { options := { (default : Options) with job := { (default : Link.Job) with style := .gnu, machine := some .x64 }, bfd := true }
    entry := none
    resolved := { (default : Resolved) with files := #[.object default,front,last,console,write,.import box], table := table names } }

/-- Where the pieces are. The section `.idata$5` of a function is its slot. -/
def places : List (Thing × Nat) := [(.part 1 3,12288),(.part 1 5,12352),(.part 3 5,12352),(.part 4 5,12360),(.part 2 3,12368),(.part 1 4,12376),(.slot 3 4,12376),(.slot 4 4,12384),
  (.part 2 4,12392),(.slot 5 0,12400),(.part 3 6,12416),(.part 4 6,12432),(.part 2 5,12452)]

theorem finds : link.resolved.table.find? = found names := table_find names
theorem at_ : (image places).at = addressed places := image_at places

abbrev finished : Output := Confirm.read file view

/-- What the file has for a part of `size` bytes at `a`, in the third section. -/
def inFile (a size : Nat) : ByteArray := file.extract (1536+(a-12288)) (1536+(a-12288)+size)

/-- What the claim asks of the contents of a part, as the kernel can check it. -/
def Right (f n a : Nat) (s : Section) (d : ByteArray) (r : Region) : Prop :=
  finished.mapped.region a s.size = some r ∧ d.size = s.data.size ∧ d.size = s.size ∧ a-r.address+d.size ≤ r.stored ∧
    ((fields link (found names) (addressed places) finished f s).toOption.any fun fs =>
      decide ((Patch.wipe d (fs.map (·.span) ++ completed link (found names) f n s)).data = (Patch.wipe s.data (fs.map (·.span) ++ completed link (found names) f n s)).data) &&
      decide ((fs.map (·.span)).Pairwise Apart) &&
      fs.all fun q => decide (q.offset+q.rule.field.width ≤ d.size ∧ q.Holds finished a (Relr.Elf.number d q.offset q.rule.field.width))) = true
instance {f n a s d r} : Decidable (Right f n a s d r) := by unfold Right; infer_instance

theorem Right.holds {f n a : Nat} {s : Section} {r : Region} (h : Right f n a s (file.extract (r.offset+(a-r.address)) (r.offset+(a-r.address)+s.data.size)) r) :
    ∃ d, StandsIn link finished (image places) f n s a d := by
  obtain ⟨region_,size,fits,room,all⟩ := h
  rw [Option.any_eq_true] at all
  obtain ⟨fs,run,all⟩ := all
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at all
  refine ⟨_,⟨r,region_,Nat.le_of_eq fits,.inr room,by rw [size]; rfl,?_⟩,size,fs,?_,?_,all.1.2,all.2⟩
  · -- No byte is left.
    rw [fits] at room ⊢
    rw [Nat.min_eq_left room,Nat.add_assoc]
    simp [Zeros]
  · rw [fields_eq finds at_ rfl]
    cases e : fields link (found names) (addressed places) finished f s with
    | error => rw [e] at run; cases run
    | ok => rw [e] at run; cases run; rfl
  · rw [completed_eq finds]; exact all.1.1

theorem stored_ : Stored link finished (image places) := by
  intro f n a s is h _ full
  rw [at_] at h
  obtain ⟨p,found_,rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some found_
  have same := List.find?_some found_
  simp only [beq_iff_eq] at same
  simp only [places,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases same <;> cases is
  all_goals first | exact absurd rfl full | exact Right.holds (r := view.regions.toList[2]) (by decide +kernel)

/-! ## The pieces -/

theorem places_at {t : Thing} {a : Nat} (h : addressed places t = some a) : (image places).at t = some a := by rw [at_]; exact h
theorem no_pointer {f n a : Nat} (h : (pointer? link (found names) f n).isNone = true) : ((link.pointer? f n).any fun slot => (image places).at slot == some a) = false := by
  rw [pointer_eq finds]
  cases e : pointer? link (found names) f n with
  | none => rfl
  | some => rw [e] at h; cases h

/-- The field at `off` of a piece leads to what is `o` behind the thing `t`. -/
theorem goes {f : Nat} {s : Section} (off : Nat) (q : Fixup) (t : Thing) (o a : Nat) (field : s.fixups.contains q = true) (here : q.offset = off ∧ q.kind = 3 ∧ q.addend = 0)
    (to : (referent link (found names) f q.target).toOption = some (.place t o)) (place : addressed places t = some a) (free : lists link (found names) f q = false)
    (zero : (CoreLink.field s.data off 4).toOption = some 0) : Leads link (image places) f s off (a+o) := by
  have of {α : Type} {r : Result α} {x : α} (h : r.toOption = some x) : r = .ok x := by cases r <;> cases h; rfl
  have does : link.rule? q = .ok (some ⟨.rva,.bytes 4 .either⟩) := by unfold Link.rule?; rw [here.2.1]; rfl
  refine ⟨q,t,o,a,0,.rva,_,.inl rfl,by simpa using field,here.1,does,by rw [referent_eq finds]; exact of to,places_at place,by rw [lists_eq finds]; exact free,of zero,?_⟩
  rw [here.2.2]
  show ((a+o : Nat) : Int)+0+0 = _
  omega

/-- A piece without fields. -/
theorem bare {f n a : Nat} {s : Section} (is : link.section? f n = some s) (place : addressed places (.part f n) = some a) (pointer : (pointer? link (found names) f n).isNone = true)
    (full : s.size ≠ 0) (none_ : s.fixups.size = 0) (rest : completed link (found names) f n s = []) : Bare link (image places) f n s a :=
  ⟨is,places_at place,no_pointer pointer,full,none_,by rw [completed_eq finds]; exact rest⟩

/-- The one field of an entry has four bytes. -/
theorem small : ∀ q ∈ #[leads 0 3].toList, ∀ r, link.rule? q = .ok (some r) → q.offset+r.field.width ≤ 4 := by
  intro q mem r does
  cases List.mem_singleton.mp mem
  cases does
  decide

def imports : List ImportName := [.named "GetStdHandle" 744,.named "WriteFile" 1564]

theorem table_ : Pieces link finished (image places) file 12288 "KERNEL32.dll" 12376 imports where
  row := by
    refine ⟨1,3,_,12352,12452,2,5,_,12452,0,rfl,places_at rfl,no_pointer (by decide +kernel),by decide,
      goes 0 (leads 0 0) (.part 1 5) 0 12352 (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel),
      goes 12 (leads 12 3) (.part 2 5) 0 12452 (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel),
      goes 16 (leads 16 1) (.part 1 4) 0 12376 (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel),
      by decide,by decide,by decide,by decide,bare rfl rfl (by decide +kernel) (by decide) rfl (by decide +kernel),rfl,⟨by decide +kernel,by decide,by decide +kernel,by decide +kernel⟩,?_,
      by decide +kernel⟩
    intro k source at_
    match k with
    | 0 =>
      cases at_
      exact ⟨3,5,_,rfl,places_at rfl,no_pointer (by decide +kernel),by decide,by rw [completed_eq finds]; decide +kernel,by decide +kernel,small,12416,by decide,by decide,
        goes 0 (leads 0 3) (.part 3 6) 0 12416 (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel),fun _ => by decide +kernel,
        3,6,_,12416,0,bare rfl rfl (by decide +kernel) (by decide) rfl (by decide +kernel),rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide +kernel,by decide +kernel⟩
    | 1 =>
      cases at_
      exact ⟨4,5,_,rfl,places_at rfl,no_pointer (by decide +kernel),by decide,by rw [completed_eq finds]; decide +kernel,by decide +kernel,small,12432,by decide,by decide,
        goes 0 (leads 0 3) (.part 4 6) 0 12432 (by decide +kernel) (by decide) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel),fun _ => by decide +kernel,
        4,6,_,12432,0,bare rfl rfl (by decide +kernel) (by decide) rfl (by decide +kernel),rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide,by decide +kernel,by decide +kernel⟩
    | k+2 => cases at_

/-- **The loader reads the pieces of KERNEL32.dll as one row.** -/
theorem offered : Offered (view.mapped file) 8 12288 "KERNEL32.dll" 12376 imports ∧ (view.mapped file).number 12288 20 ≠ 0 :=
  Pieces.offered (x := finished) sound rfl rfl stored_ table_

/-! ## The stage -/

/-- The row that Bald makes for the record comes behind it. -/
def all : List (String × Nat × List ImportName) := [("KERNEL32.dll",12376,imports),("user32.dll",12400,[.named "MessageBoxA" 513])]

theorem older : Older finished file all where
  there := by decide +kernel
  rows := by
    intro k r at_
    match k with
    | 0 => cases at_; exact offered
    | 1 =>
      cases at_
      obtain ⟨p,there,row⟩ := ShownMingw.rows.at (by decide +kernel) (k := 1) rfl
      cases Option.some.inj there
      rw [← Confirm.byte_at] at row
      exact ⟨row.offered.1,row.offered.2.1⟩
    | k+2 => cases at_
  stop := by decide +kernel
  soon := by decide +kernel

theorem slot {f n : Nat} {p : String × ImportName} (h : slotOf link (found names) f n = some p) : link.slotOf f n = some p := by rw [slotOf_eq finds]; exact h
theorem source {f n : Nat} {p : String × ImportName} (low : f < 6 ∧ n < (link.object? f).elim 1 (·.sections.size)) (h : slotOf link (found names) f n = some p) :
    p ∈ link.sources :=
  List.mem_flatMap.mpr ⟨f,List.mem_range.mpr low.1,List.mem_filterMap.mpr ⟨n,List.mem_range.mpr low.2,slot h⟩⟩

theorem from_ : ∀ r ∈ all, r.2.2 ≠ [] ∧ ∀ source ∈ r.2.2, (r.1.toLower,source) ∈ link.sources := by
  intro r mem
  simp only [all,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨by decide,fun s hs => ?_⟩
    simp only [imports,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact source (f := 3) (n := 4) (by decide) (by decide +kernel)
    · exact source (f := 4) (n := 4) (by decide) (by decide +kernel)
  · refine ⟨by decide,fun s hs => ?_⟩
    cases List.mem_singleton.mp hs
    exact source (f := 5) (n := 0) (by decide) (by decide +kernel)

theorem slots (f n a : Nat) (h : (image places).at (.slot f n) = some a) : ∃ r ∈ all, ∃ (k : Nat) (source : ImportName), r.2.2[k]? = some source ∧
    a = r.2.1+finished.view.machine.width*k ∧ link.slotOf f n = some (r.1.toLower,source) := by
  rw [at_] at h
  obtain ⟨p,found_,rfl⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some found_
  have same := List.find?_some found_
  simp only [beq_iff_eq] at same
  simp only [places,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases same
  · exact ⟨_,List.mem_cons_self,0,_,rfl,rfl,slot (by decide +kernel)⟩
  · exact ⟨_,List.mem_cons_self,1,_,rfl,rfl,slot (by decide +kernel)⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,0,_,rfl,rfl,slot (by decide +kernel)⟩

/-- **The stage holds for the program that Bald linked**, with an older library and a record. -/
theorem stage : Imported link finished (image places) :=
  older_imported sound formed.read older (by decide +kernel) from_ slots fun f a h => by rw [at_] at h; simp [addressed,places] at h

/-! ## The addresses

The three `.idata$4` for the imports and the end are right behind each other, since the members ask for four bytes and have eight. -/

theorem entries : (∀ (k : Nat) i, [Laid.Item.mk 8 4 12352,.mk 8 4 12360][k]? = some i → i.address = 12352+8*k) ∧ 12368 = 12352+8*2 :=
  Behind.pieces (front := ⟨0,4,12352⟩) (last := ⟨8,4,12368⟩) (a := 12350) ⟨rfl,rfl,rfl,rfl,trivial⟩ rfl (by decide) (by decide)

/-- **The slots of both functions are the sections `.idata$5` of their members.** -/
theorem slots_held : ∀ s ∈ (offer 8 "KERNEL32.dll" 12376 imports).slots, ∃ m ∈ [(3,4),(4,4)], (link.slotOf m.1 m.2).isSome = true ∧ (image places).at (.slot m.1 m.2) = some s.1 := by
  have row : offer 8 "KERNEL32.dll" 12376 imports ∈ finished.view.imports.toList := by decide +kernel
  obtain ⟨r,mem,same,held⟩ := older.slots_held (l := link) (im := image places) sound _ row
  simp only [all,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · intro s hs
    obtain ⟨m,mem,is,there⟩ := held [(3,4,⟨8,4,12376⟩),(4,4,⟨8,4,12384⟩)] ⟨⟨12376,⟨0,4,12376⟩,⟨8,4,12392⟩,⟨rfl,rfl,rfl,rfl,trivial⟩,rfl,rfl,by decide,by decide⟩,rfl,by
      intro m mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨by rw [slot (f := 3) (n := 4) (p := ("kernel32.dll",.named "GetStdHandle" 744)) (by decide +kernel)]; rfl,places_at rfl⟩
      · exact ⟨by rw [slot (f := 4) (n := 4) (p := ("kernel32.dll",.named "WriteFile" 1564)) (by decide +kernel)]; rfl,places_at rfl⟩⟩ s hs
    refine ⟨(m.1,m.2.1),?_,is,there⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with rfl | rfl <;> simp
  · exact absurd (congrArg Import.library same) (by decide)

#print axioms slots_held
#print axioms stage
#print axioms entries
#print axioms offered
#print axioms stored_
end PeLink.Meaning.OlderExample
