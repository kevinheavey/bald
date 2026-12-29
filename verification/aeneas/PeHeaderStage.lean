import HeaderWrites
import PeLinkStages

/-! The first stage of the claim about PE links that is proved of Bald (clanker-docs/pe-link-claim.md): the headers say what the command
asks for (`Fronted`). `write_headers` gets options, sections and an entry point from the steps before it. `Means` lists what these have to be, and
`Finished` what Bald changes in the headers afterwards. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore HeaderFields HeaderParts HeaderEncode HeaderWrites
open PeLink PeLink.Meaning PeLink.Link
namespace PeHeaderStage

/-- What the writer's inputs stand for in the words of the claim. -/
structure Means (l : PeLink.Meaning.Link) (im : PeLink.Meaning.Image) (i : HeaderInputs) : Prop where
  program : Program i.dos_stub
  machine : i.options.image.machine.val = l.options.machine.code
  library : i.options.image.dll = l.options.library
  base : l.Base i.options.image.base.val
  subsystem : l.Subsystem i.options.image.subsystem.val
  protections : l.protections (protection i.options) = l.protections l.options.job.protections
  fixed : i.options.image.fixed = l.options.job.fixed
  stack : l.Stack (i.options.image.stack_reserve.val,i.options.image.stack_commit.val)
  heap : (i.options.image.heap_reserve.val,i.options.image.heap_commit.val) = l.options.job.heap
  version : l.Version (i.options.image.subsystem_version.1.val,i.options.image.subsystem_version.2.val)
  large : i.options.image.large_address_aware = l.options.job.large.getD (l.options.machine.width == 8)
  /-- The other characteristics say nothing about base relocations, large addresses or DLLs, which have options of their own. -/
  others : ∀ bit ∈ [0,5,13], i.options.image.file_characteristics.val.testBit bit = false
  entryless : l.entry = none → i.entry_rva.val = 0
  entry : ∀ title, l.entry = some title → 0 < i.entry_rva.val ∧ ∃ t p, l.named title = .ok (.place t p) ∧ im.reach t p = some i.entry_rva.val
  /-- A section of the plan is code that the program can write to only if the inputs or `/merge` ask for it. -/
  guarded : (∃ os ∈ i.output_sections.val, os.chars.val.testBit 31 = true ∧ os.chars.val.testBit 29 = true) →
    l.options.job.merges.isEmpty = false ∨ (l.resolved.files.any fun
      | .object o => o.sections.any fun s => s.flags &&& 0xa0000000 == 0xa0000000
      | .«import» _ => false) = true

/-- Where the section table is, given the place of the PE header. -/
def table (i : HeaderInputs) (pe : Nat) : Nat := pe + 24 + tail i + 136

/-- What Bald changes in the headers after it has written them: the time, the place of the symbol table, the checksum and long names of sections. -/
def Later (i : HeaderInputs) (pe at_ : Nat) : Prop :=
  (pe+8 ≤ at_ ∧ at_ < pe+20) ∨ (pe+88 ≤ at_ ∧ at_ < pe+92) ∨ ∃ k, table i pe + 40*k ≤ at_ ∧ at_ < table i pe + 40*k + 8

/-- The finished file has every other byte of the headers in `file`. -/
def Finished (i : HeaderInputs) (file : Slice Std.U8) (b : ByteArray) : Prop :=
  let pe := offset i.dos_stub i.options.gnu_ld
  ∀ at_ < table i pe + 40 * i.section_order.val.length, ¬ Later i pe at_ → Relr.Elf.bytes b at_ = ((file.val[at_]?).map (·.val)).getD 0

private theorem num_step (l : List Std.U8) (p n : Nat) : num l p (n+1) = ((l[p]?).map (·.val)).getD 0 + 256 * num l (p+1) n := by
  unfold num
  rw [← List.drop_drop]
  cases h : l.drop p with
  | nil =>
    have : l[p]? = none := by rw [List.getElem?_eq_none]; simpa using h
    simp [this,Stub.unsigned]
  | cons a t =>
    have : l[p]? = some a := by rw [← List.head?_drop,h]; rfl
    simp [this,Stub.unsigned]

/-- A number in the finished file is that in the header, if its bytes are. -/
private theorem same (b : ByteArray) (l : List Std.U8) (n : Nat) : ∀ p, (∀ i, p ≤ i → i < p+n → Relr.Elf.bytes b i = ((l[i]?).map (·.val)).getD 0) →
    Relr.Elf.number b p n = num l p n := by
  induction n with
  | zero => intro p _; simp [num,Stub.unsigned,Relr.Elf.number,Relr.Store.read,Relr.value]
  | succ n ih =>
    intro p h
    have rest := ih (p+1) fun i lo hi => h i (by omega) (by omega)
    rw [num_step,← rest,← h p (Nat.le_refl _) (by omega)]
    simp [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,Relr.value,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem headers_stage {file file' : Slice Std.U8} {i : HeaderInputs} {l : PeLink.Meaning.Link} {im : PeLink.Meaning.Image} {b : ByteArray} {x : PeLink.Meaning.Output} {r : Runtime}
    (means : Means l im i) (run : write_headers_inner file i = ok (.Ok (),file')) (finished : Finished i file' b) (formed : Formed x r b) :
    Fronted l x im := by
  obtain ⟨len,at_,coff_,e,data,plan,opt_,_,rows⟩ := headers_exact file file' i means.program run
  obtain ⟨past,_,_⟩ := offset_past i.options.gnu_ld means.program
  dsimp only [Finished] at finished
  generalize hpe : offset i.dos_stub i.options.gnu_ld = pe at *
  have framed := formed.sound.framed
  -- Reading a number that stays.
  have here : ∀ p n, (∀ j, p ≤ j → j < p+n → j < table i pe + 40 * i.section_order.val.length ∧ ¬ Later i pe j) → Relr.Elf.number b p n = num file'.val p n :=
    fun p n h => same b _ n p fun j lo hi => finished j (h j lo hi).1 (h j lo hi).2
  have low : tail i = 88 ∨ tail i = 104 := by unfold tail; split <;> simp
  have within : ∀ p n, p+n ≤ table i pe → (p+n ≤ pe+8 ∨ pe+20 ≤ p ∧ p+n ≤ pe+88 ∨ pe+92 ≤ p) → Relr.Elf.number b p n = num file'.val p n := by
    intro p n top ok
    refine here p n fun j lo hi => ⟨by omega,?_⟩
    rintro (h | h | ⟨k,h⟩) <;> omega
  have sig : signature b = pe := by
    unfold signature
    rw [within _ _ (by unfold table; omega) (.inl (by omega)),at_]
  have coffs : ∀ p n v, (p,n,v) ∈ coff i.options (narrow_image i.options.image) i.section_order.val.length → p+n ≤ 8 ∨ 20 ≤ p ∧ p+n ≤ 24 →
      Relr.Elf.number b (pe+p) n = v := by
    intro p n v m ok
    rw [within _ _ (by unfold table; omega) (by omega)]
    exact coff_ _ m
  have opts : ∀ p n v, (p,n,v) ∈ optional_header i e data → p+n ≤ 64 ∨ 68 ≤ p → p+n ≤ tail i → Relr.Elf.number b (pe+24+p) n = v := by
    intro p n v m ok top
    rw [within _ _ (by unfold table; omega) (by omega)]
    exact opt_ _ m
  have o : PeLink.optional b = pe+24 := by unfold PeLink.optional; rw [sig]
  have frame := framed.read
  have get : ∀ {α : Type} (f : View → α), f x.view.frame = f (PeLink.headers b x.view.machine) := fun f => congrArg f frame
  -- The machine.
  have number := means.machine
  have code : x.view.machine.code = l.options.machine.code := by
    have stored := coffs 4 2 _ (by simp only [coff]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) (.inl (by omega))
    rw [← framed.machine,sig,stored,number]
    cases l.options.machine <;> rfl
  have machine : x.view.machine = l.options.machine := by
    revert code; cases x.view.machine <;> cases l.options.machine <;> simp [Machine.code]
  have narrow_ : narrow_image i.options.image = (l.options.machine.width == 4) := by
    unfold narrow_image; rw [number]; cases l.options.machine <;> rfl
  have ends : tail i = 72 + 4*l.options.machine.width := by
    unfold tail; rw [narrow_]; cases l.options.machine <;> rfl
  have wide : l.options.machine.width = 4 ∨ l.options.machine.width = 8 := by cases l.options.machine <;> simp [Machine.width]
  have bytes : x.bytes = b := (output_says formed.read).2
  -- The file header.
  have flags : x.view.characteristics = kind i.options.image (l.options.machine.width == 4) := by
    refine (get (·.characteristics)).trans ?_
    change Relr.Elf.number b (signature b+22) 2 = _
    rw [sig,← narrow_]
    exact coffs 22 2 _ (by simp [coff]) (.inr (by omega))
  have bit : ∀ k ∈ [0,5,13], x.view.characteristics.testBit k =
      (k == 0 && i.options.image.fixed || k == 5 && i.options.image.large_address_aware || k == 13 && i.options.image.dll) := by
    intro k m
    rw [flags]
    have other := means.others k m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    unfold kind flag
    rcases m with rfl | rfl | rfl <;> simp only [Nat.testBit_or,other] <;>
      cases i.options.image.fixed <;> cases i.options.image.large_address_aware <;> cases i.options.image.dll <;>
        cases (l.options.machine.width == 4) <;> decide
  -- The optional header.
  have stable : ∀ p n v, (p,n,v) ∈ optional_header i e data → p+n ≤ 64 ∨ 68 ≤ p → p+n ≤ tail i → Relr.Elf.number b (PeLink.optional b+p) n = v :=
    fun p n v => by rw [o]; exact opts p n v
  have option : ∀ p n v, (p,n,v) ∈ options i.options → p+n ≤ 64 ∨ 68 ≤ p ∧ p+n ≤ 72 → Relr.Elf.number b (PeLink.optional b+p) n = v :=
    fun p n v m ok => stable p n v (by simp only [optional_header,List.mem_append]; exact .inl (.inr m)) (by omega) (by omega)
  have entry : x.view.entry = if i.entry_rva.val = 0 then none else some i.entry_rva.val := by
    refine (get (·.entry)).trans ?_
    change (if Relr.Elf.number b (PeLink.optional b+16) 4 = 0 then none else some (Relr.Elf.number b (PeLink.optional b+16) 4)) = _
    rw [stable 16 4 e.entry_rva.val (by simp [optional_header,sizes]) (.inl (by omega)) (by omega),plan.entry]
  have base_ : x.view.base = i.options.image.base.val := by
    refine (get (·.base)).trans ?_
    change Relr.Elf.number b (PeLink.optional b+32-x.view.machine.width) x.view.machine.width = _
    rw [machine]
    rcases wide with w | w
    · rw [w,show PeLink.optional b+32-4 = PeLink.optional b+28 by omega]
      exact stable 28 4 _ (by simp [optional_header,HeaderParts.base,narrow_,w]) (.inl (by omega)) (by omega)
    · rw [w,show PeLink.optional b+32-8 = PeLink.optional b+24 by omega]
      exact stable 24 8 _ (by simp [optional_header,HeaderParts.base,narrow_,w]) (.inl (by omega)) (by omega)
  have sizes_ : x.view.stack = (i.options.image.stack_reserve.val,i.options.image.stack_commit.val) ∧
      x.view.heap = (i.options.image.heap_reserve.val,i.options.image.heap_commit.val) := by
    have both := And.intro (get (·.stack)) (get (·.heap))
    refine ⟨both.1.trans ?_,both.2.trans ?_⟩
    all_goals
      simp only [PeLink.headers,machine,Prod.mk.injEq,Nat.add_assoc]
      rcases wide with w | w <;> simp only [w] <;> constructor <;>
        exact stable _ _ _ (by simp [optional_header,memory,narrow_,w]) (.inr (by omega)) (by omega)
  -- The section table.
  have guarded : l.Guarded x := by
    rintro ⟨region,mem,writes,runs⟩
    apply means.guarded
    have size : Relr.Elf.number b (signature b+6) 2 = i.section_order.val.length := by
      rw [sig]; exact coffs 6 2 _ (by simp [coff]) (.inl (by omega))
    have start : sectionTable b = table i pe := by
      unfold sectionTable
      rw [sig,coffs 20 2 _ (by simp only [coff]; simp; rfl) (.inr (by omega)),o]
      unfold table tail
      split <;> omega
    have regions : x.view.regions = (Array.range (Relr.Elf.number b (signature b+6) 2)).map fun k => sectionRow b (sectionTable b+40*k) := get (·.regions)
    rw [regions,size,start] at mem
    simp only [Array.toList_map,Array.toList_range,List.mem_map,List.mem_range] at mem
    obtain ⟨k,lt,rfl⟩ := mem
    obtain ⟨os,inside,access⟩ := rows k lt
    have row : Relr.Elf.number b (table i pe+40*k+36) 4 = num file'.val (table i pe+40*k+36) 4 := by
      refine here _ _ fun j lo hi => ⟨by omega,?_⟩
      unfold table at lo hi
      rintro (h | h | ⟨k',h⟩)
      · omega
      · omega
      · unfold table at h; omega
    change (Relr.Elf.number b (table i pe+40*k+36) 4).testBit 31 = true at writes
    change (Relr.Elf.number b (table i pe+40*k+36) 4).testBit 29 = true at runs
    rw [row] at writes runs
    exact ⟨os,inside,(access 31 (by omega) (by omega)) ▸ writes,(access 29 (by omega) (by omega)) ▸ runs⟩
  refine ⟨?_,guarded,?_⟩
  · constructor
    · exact machine
    · refine (get (·.library)).trans ?_
      change (Relr.Elf.number b (signature b+22) 2).testBit 13 = _
      rw [← means.library,← show x.view.characteristics = Relr.Elf.number b (signature b+22) 2 from get (·.characteristics)]
      exact (bit 13 (by simp)).trans (by simp)
    · rw [base_]; exact means.base
    · rw [show x.view.subsystem = i.options.image.subsystem.val from (get (·.subsystem)).trans (option 68 2 _ (by simp [options]) (.inr (by omega)))]
      exact means.subsystem
    · rw [show x.view.protections = protection i.options from (get (·.protections)).trans (option 70 2 _ (by simp [options]) (.inr (by omega)))]
      exact means.protections
    · rw [← means.fixed]; exact (bit 0 (by simp)).trans (by simp)
    · rw [sizes_.1]; exact means.stack
    · rw [sizes_.2]; exact means.heap
    · unfold Output.version
      rw [bytes,option 48 2 _ (by simp [options]; rfl) (.inl (by omega)),option 50 2 _ (by simp [options]; rfl) (.inl (by omega))]
      exact means.version
    · rw [← means.large]; simpa using bit 5 (by simp)
  · rw [entry]
    cases h : l.entry with
    | none => simp [means.entryless h]
    | some title =>
      obtain ⟨pos,t,p,named,at_⟩ := means.entry title h
      exact ⟨t,p,named,by simp [at_],by rw [at_,ite_eq_right (by omega)]⟩

#print axioms headers_stage

/-! `Means` can hold: a console program for x64 without an entry point or sections. -/

def job : Job := {Style.microsoft.job with machine := some .x64, base := 0x140000000, subsystem := some 3}
def link : PeLink.Meaning.Link := ⟨{job, noEntry := true},none,{}⟩

def none2 : Std.Array Std.U64 2#usize := Array.make 2#usize [0#u64,0#u64]

def plan (image : bald_pe_write_plan.ImageOptions) : HeaderInputs :=
  { options := ⟨false,image,4096#u32,0#u32,false,false⟩, dos_stub := none, output_sections := .from [] (by simp), section_order := .from [] (by simp),
    statement_only := .from [] (by simp), text_section := none, entry_rva := 0#u64, image_end := 0x1000#u64, headers_size := 512#u64,
    reloc_rva := 0#u64, reloc_size := 0#u64, import_dirs := Array.make 4#usize [0#u64,0#u64,0#u64,0#u64], exception_dir := none2, export_dir := none2,
    tls_dir := none2, debug_dir := none2, delay_dir := none2, load_config_dir := none2, resource_dir := none2 }

def image : bald_pe_write_plan.ImageOptions :=
  { machine := 0x8664#u16, base := 0x140000000#u64, subsystem := 3#u16, entry := "", dll := false, dll_name := ⟨alloc.vec.Vec.new _⟩, fixed := false,
    dynamic_base := true, nx_compat := true, high_entropy_va := true, large_address_aware := true, file_characteristics := 0#u16,
    dll_characteristics := 0x8000#u16, file_alignment := 512#u32, section_alignment := 4096#u32, stack_reserve := 0x100000#u64, stack_commit := 0x1000#u64,
    heap_reserve := 0x100000#u64, heap_commit := 0x1000#u64, os_version := (6#u16,0#u16), version := (0#u16,0#u16), subsystem_version := (6#u16,0#u16) }

example : Means link {} (plan image) where
  program := fun s h => by cases h
  machine := rfl
  library := rfl
  base := .inl rfl
  subsystem := .inl rfl
  protections := by decide
  fixed := rfl
  stack := .inl rfl
  heap := rfl
  version := ⟨.inl rfl,.inl rfl⟩
  large := rfl
  others := by simp [plan,image]
  entryless := fun _ => rfl
  entry := fun title h => by cases h
  guarded := fun ⟨_,m,_⟩ => by simp [plan] at m

end PeHeaderStage
