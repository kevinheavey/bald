import DriverPcHostsGeometry
import DriverPcItemsRange
import ObjectWitness

/-! The class byte read in bald-layout-bin-serial/src/lib.rs by the first
guard on each row. Both writes of the plain class in
bald-input-section-classify::classify_range call SectionClass::of.
Here the retained column is for gc_names off and no STABS rewrite. The
parser-to-layout handoff of those bytes remains an input. -/

open Aeneas Aeneas.Std Result
open bald_input_parse bald_input_parse.bald_section_class
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts.Geometry (raw)
namespace DriverPcItems
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The same header in the two extractions. -/
def toInput (h : bald_layout_bin_order.bald_elf_abi.Shdr) : bald_input_parse.bald_elf_abi.Shdr :=
  ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,h.sh_link,h.sh_info,
   h.sh_addralign,h.sh_entsize⟩

def Plain (b : ByteArray) (column : List Std.U8) : Prop :=
  (raw b).map (SectionClass.of ∘ toInput) = column.map ok

def classBytes (b : ByteArray) : List Std.U8 :=
  (raw b).map fun h => match (SectionClass.of (toInput h)).match with
    | .ok c => c
    | _ => 0#u8

def classes (b : ByteArray) : List Nat := (classBytes b).map (·.val)

def named (c : Nat) : Bool := ((⟨BitVec.ofNat 8 c⟩ : Std.U8) &&& 4#u8 != 0#u8)

/-- Every translated class call succeeded, including metadata and both
empty NOBITS headers. The error branch of classBytes is unused. -/
theorem every_column (b : ByteArray) : Plain b (classBytes b) := by
  rw [Plain,classBytes,List.map_map]
  apply List.map_congr_left
  intro h _
  obtain ⟨c,run⟩ := class_returns (x := toInput h)
  simp only [Function.comp_apply,run,Result.match.ok]

/-- Only type and flags affect SectionClass::of. -/
private def inputFields (b : ByteArray) : List (Std.U32 × Std.U64) :=
  (raw b).map fun h => (h.sh_type,h.sh_flags)

private def classifyFields (p : Std.U32 × Std.U64) : Result Std.U8 :=
  SectionClass.of ⟨0#u32,p.1,p.2,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩

private theorem fields (b : ByteArray) :
    (inputFields b).map classifyFields = (classBytes b).map ok := by
  rw [← every_column b,inputFields,List.map_map]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply,classifyFields,toInput,SectionClass.of]
  rfl

private theorem fieldCalls :
    classifyFields (0#u32,0#u64) = ok 0#u8 ∧
    classifyFields (1#u32,6#u64) = ok 7#u8 ∧
    classifyFields (4#u32,64#u64) = ok 0#u8 ∧
    classifyFields (1#u32,3#u64) = ok 7#u8 ∧
    classifyFields (8#u32,3#u64) = ok 5#u8 ∧
    classifyFields (2#u32,0#u64) = ok 0#u8 ∧
    classifyFields (3#u32,0#u64) = ok 0#u8 := by
  have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  have merge : bald_elf_types.SHF_MERGE = ok 16#u64 := by unfold bald_elf_types.SHF_MERGE; rfl
  have retain : SHF_GNU_RETAIN = ok 2097152#u64 := by
    unfold SHF_GNU_RETAIN bald_elf_types.SHF_GNU_RETAIN
    rfl
  simp +decide only [ite_true,ite_false,classifyFields,SectionClass.of,alloc,merge,retain,lift,bind_ok,
    bald_elf_types.SHT_PROGBITS,bald_elf_types.SHT_NOTE,bald_elf_types.SHT_NOBITS,
    SectionClass.ALLOC,SectionClass.NAMED,SectionClass.COPIED]
  repeat' constructor
  all_goals
    conv => lhs; arg 1; change ok true
    simp only [bind_ok,ite_true]

private theorem column {b} {xs : List Std.U8} (eq : (inputFields b).map classifyFields = xs.map ok) :
    classBytes b = xs := by
  rw [fields] at eq
  exact List.map_injective_iff.mpr (fun _ _ e => by rwa [Result.ok.injEq] at e) eq

theorem classes_first : classes PC.first = [0,7,0,7,5,0,0,0] := by
  have table : inputFields PC.first = [(0#u32,0#u64),(1#u32,6#u64),(4#u32,64#u64),
      (1#u32,3#u64),(8#u32,3#u64),(2#u32,0#u64),(3#u32,0#u64),(3#u32,0#u64)] := by decide +kernel
  have out : classBytes PC.first = [0#u8,7#u8,0#u8,7#u8,5#u8,0#u8,0#u8,0#u8] := by
    apply column
    simp only [table,List.map_cons,List.map_nil,fieldCalls]
  rw [classes,out]; decide +kernel

theorem classes_second : classes LinkShared.second = [0,7,7,5,0,0] := by
  have table : inputFields LinkShared.second = [(0#u32,0#u64),(1#u32,6#u64),
      (1#u32,3#u64),(8#u32,3#u64),(2#u32,0#u64),(3#u32,0#u64)] := by decide +kernel
  have out : classBytes LinkShared.second = [0#u8,7#u8,7#u8,5#u8,0#u8,0#u8] := by
    apply column
    simp only [table,List.map_cons,List.map_nil,fieldCalls]
  rw [classes,out]; decide +kernel

theorem named_first : (classes PC.first).map named =
    [false,true,false,true,true,false,false,false] := by
  rw [classes_first]
  decide +kernel

theorem named_second : (classes LinkShared.second).map named =
    [false,true,true,true,false,false] := by
  rw [classes_second]
  decide +kernel

theorem Plain.exact {b column} (plain : Plain b column) : classBytes b = column := by
  unfold Plain at plain
  let extract : Result Std.U8 → Std.U8 := fun r => match r.match with
    | .ok c => c
    | _ => 0#u8
  have seen := congrArg (List.map extract) plain
  rw [List.map_map,List.map_map] at seen
  have eq : extract ∘ ok = id := by
    funext c
    simp [extract]
  rw [eq,List.map_id] at seen
  exact seen

theorem named_ok (c : Std.U8) : SectionClass.named c = ok (named c.val) := by
  have eta : (⟨BitVec.ofNat 8 c.val⟩ : Std.U8) = c := by
    change (⟨BitVec.ofNat 8 c.bv.toNat⟩ : Std.U8) = c
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  unfold named
  simp only [eta,SectionClass.named,SectionClass.NAMED,lift,bind_ok]

theorem named_at {b column} {i : Nat} {c : Std.U8} (plain : Plain b column) (at_ : column[i]? = some c) :
    SectionClass.named c = ok (named c.val) ∧ (classes b)[i]? = some c.val := by
  refine ⟨named_ok _,?_⟩
  rw [classes,plain.exact,List.getElem?_map,at_]
  rfl

/-- LayoutBinOrder hides the representation of SectionClass. Given the
byte projection of that column, every header has a successful index and
a successful call of the parser extraction's named accessor. -/
theorem retained_named {α : Type} {b} (column : Slice α) (byte : α → Std.U8)
    (plain : Plain b (column.val.map byte)) (i : Std.Usize) (lt : i.val < (raw b).length) :
    ∃ c, Slice.index_usize column i = ok c ∧
      SectionClass.named (byte c) = ok (named (byte c).val) ∧
      (classes b)[i.val]? = some (byte c).val := by
  have len := congrArg List.length plain.exact
  simp only [classBytes,List.length_map] at len
  rw [len] at lt
  have read := List.getElem?_eq_getElem lt
  refine ⟨_,?_,named_at plain (by rw [List.getElem?_map,read]; rfl)⟩
  unfold Slice.index_usize
  rw [show column[i]? = some column.val[i.val] from read]

theorem object_named {σ : Type} [Foreign σ] {b}
    (obj : bald_input_types.ObjectFile (σ := σ))
    (sections : obj.sections.val = (raw b).map toInput)
    (reads : obj.sections.val.map SectionClass.of = obj.sec_class.val.map ok)
    {i : Nat} {c : Std.U8} (at_ : obj.sec_class.val[i]? = some c) :
    SectionClass.named c = ok (named c.val) ∧ (classes b)[i]? = some c.val := by
  rw [sections,List.map_map] at reads
  exact named_at reads at_

open bald_input_parse.bald_input_section_classify (Object classify_object)
open bald_input_parse.bald_input_storage (LinkStorage)

/-- Neither raw input has SHF_LINK_ORDER, including the relocation gap.
The parser never chooses its parallel branch for these tables. -/
private theorem bounds {b : ByteArray} (pair : b = PC.first ∨ b = LinkShared.second) :
    (raw b).length < 8192 ∧ (raw b).all (fun h => h.sh_flags &&& 0x80#u64 == 0#u64) = true := by
  rcases pair with rfl | rfl <;> decide +kernel

/-- Produce the class column without a successful-classification premise.
The table readability obligation is the last conclusion of reader_ok.
Storage is configured in bald-elf-driver::configure_parse, which installs
hints only for LLD and takes gc_names from the GC switch. -/
theorem pair_column {σ : Type} [Foreign σ] [Calls σ] [Quiet σ] [QuietTables σ] [QuietClasses σ]
    {b : ByteArray} (pair : b = PC.first ∨ b = LinkShared.second)
    (par : bald_par.Par) {storage : LinkStorage (σ := σ)} {q : Object (σ := σ)}
    (sections : q.names.sections.val = (raw b).map toInput)
    (unhinted : LinkStorage.section_hinter storage = ok none)
    (off : LinkStorage.gc_names_enabled storage = ok false)
    (unrewritten : q.has_rewrites = false)
    (tables : ∀ i : Std.Usize, i.val < q.names.sections.val.length →
      ParseReturns.Returns (bald_input_relocations.RelaTables.get q.relas i))
    (lengths : q.names.lengths.val.length = q.names.sections.val.length) :
    ∃ c, classify_object (σ := σ) par storage q = ok (.Ok c) ∧
      Plain b c.classes.val ∧ c.classes.val.map (·.val) = classes b := by
  obtain ⟨short,flags⟩ := bounds pair
  have small : q.names.sections.val.length < 8192 := by rw [sections,List.length_map]; exact short
  have ordered : ¬ Unordered q.names.sections := by
    rintro ⟨h,mem,flag,_⟩
    rw [sections] at mem
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    exact flag (eq_of_beq (List.all_eq_true.mp flags x inside))
  obtain ⟨c,run,plain⟩ := classify_success par small unhinted off unrewritten ordered tables lengths
  rw [sections,List.map_map] at plain
  exact ⟨c,run,plain,by rw [classes,Plain.exact plain]⟩

/-- Nonvacuity of the class projection only. Feed the two original
header tables to the serial classifier under the catalog's GNU storage
witness. Empty auxiliary tables and lazy lengths suffice to exercise
the class writes. No claim about production of the names or RELA rows. -/
theorem class_witness {b : ByteArray} (pair : b = PC.first ∨ b = LinkShared.second)
    (par : bald_par.Par) :
    ∃ q : Object (σ := Sample.World), ∃ c, q.names.sections.val = (raw b).map toInput ∧
      classify_object par Sample.storage q = ok (.Ok c) ∧ c.classes.val.map (·.val) = classes b := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  have cap : (raw b).length ≤ Std.Usize.max :=
    (bounds pair).1.le.trans (by scalar_tac)
  let q : Object (σ := Sample.World) :=
    ⟨toStr "",⟨.from ((raw b).map toInput) (by simpa using cap),.new _,
      .from (List.replicate (raw b).length 0#u32) (by simpa using cap)⟩,62#u16,false,false,
      ⟨.new _,.new _,false,.new _⟩,.new _⟩
  have sections : q.names.sections.val = (raw b).map toInput := Slice.from_val _ _
  have off : Sample.storage.gc_names_enabled = ok false := by
    simp only [LinkStorage.gc_names_enabled,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,
      core.sync.atomic.AtomicBoolAlign1U8.load,bind_ok]
    rfl
  have get (i : Std.Usize) : ParseReturns.Returns (bald_input_relocations.RelaTables.get q.relas i) := by
    have miss : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) q.relas.slots i =
        ok none := congrArg ok (List.getElem?_eq_none (by change 0 ≤ i.val; exact Nat.zero_le _))
    simp only [bald_input_relocations.RelaTables.get,miss,lift,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨c,run,_,seen⟩ := pair_column pair par sections rfl off rfl (fun i _ => get i)
    (by simp [q,Slice.from_val])
  exact ⟨q,c,sections,run,seen⟩

/-- Losing only NAMED on b.o's empty .bss changes the branch, even
though the stale byte still says SHF_ALLOC. -/
theorem stale_bss : SectionClass.named 1#u8 = ok false ∧
    ¬ Plain LinkShared.second ((classBytes LinkShared.second).set 3 1#u8) := by
  refine ⟨(named_ok 1#u8).trans (congrArg ok (by decide +kernel)),fun stale => ?_⟩
  have same := congrArg (List.map fun c : Std.U8 => c.val) stale.exact
  rw [List.map_set] at same
  change classes LinkShared.second = (classes LinkShared.second).set 3 1 at same
  rw [classes_second] at same
  contradiction

#print axioms every_column
#print axioms named_first
#print axioms named_second
#print axioms pair_column
#print axioms class_witness
#print axioms retained_named
#print axioms object_named
#print axioms stale_bss
end DriverPcItems
