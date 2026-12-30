import Evaluate
import EvaluateSorts
import OutputWitness
import StageExamples
import ValuedStage

/-! The values of all symbols in the link of `OutputWitness`. Two objects define `_start` and `f` in `.text`, and `c` is a COMMON symbol. Bald's
functions run on tables that say where these lie, and give them the addresses that the reference has. -/
open Aeneas Aeneas.Std Result
namespace ValuedExample
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness PlacedWitness
open LinkResolve hiding Common Demand
set_option maxRecDepth 100000

/-! ## Globals -/

namespace Globals
open bald_layout_assign_values bald_layout_assign_values.bald_input_types bald_layout_assign_values.bald_layout_placement

set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

/-- `.text` starts at 0x401000, and nothing else has symbols here. -/
def address (placed : Option (SectionId × Placement)) : Result (core.result.Result Std.U64 anyhow.Error) := match placed with
  | some (_,p) => if p.offset = 0#u64 then ok (.Ok 0x401000#u64) else ok (.Ok 0x401001#u64)
  | none => fail .panic

set_option linter.unusedTactic false in
/-- No table has an entry and no test holds. The names that Bald defines itself stand for the end of `.bss`. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun _ _ (placed : Option (SectionId × Placement)) _ _ _ => address placed
    | exact fun (_ : GlobalResolveContext) (_ : Slice Std.U8) => ok (.Ok 0x402018#u64)
    | (intros; first | exact ok false | exact ok none | exact ok () | exact ok (Slice.from [] (by simp)) | exact fail .panic)

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ none
  | exact bald_elf_types.Arch.X86_64 | exact id | constructor!)

/-- An object whose symbol 1 is in section 1. -/
def file : ObjectFile (σ := Unit) := { (by blank : ObjectFile (σ := Unit)) with
  symbols := .from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩] (by scalar_tac) }

def empty : GlobalValues.Context Unit := by blank

/-- `.text` of the first file is at offset 0 of the first output section, and that of the second at offset 1. -/
def row (offset : Std.U64) : Slice Placement := .from [⟨0#u32,0#u64⟩,⟨4294967295#u32,offset⟩] (by scalar_tac)
def context : GlobalValues.Context Unit := { empty with
  files := .from [file,file] (by scalar_tac)
  layout := { empty.layout with sections := { empty.layout.sections with placements := .from [row 0#u64,row 1#u64] (by scalar_tac) } } }

def global (d : bald_resolve_types.Definition) : GlobalValues.Name Unit := { (by blank : GlobalValues.Name Unit) with «def» := d }
def names : List (GlobalValues.Name Unit) := [global (.Section ⟨0#u32,1#u32⟩),global (.Common 8#u64 8#u64),global (.Section ⟨1#u32,1#u32⟩)]
def olds : List SymbolValue := [0#u64,0x402010#u64,0#u64]
def news : List SymbolValue := [0x401000#u64,0x402010#u64,0x401001#u64]

run_def start : GlobalResolveContext.resolve_general context 0#usize (global (.Section ⟨0#u32,1#u32⟩),0#u64)
run_def common : GlobalResolveContext.resolve_general context 1#usize (global (.Common 8#u64 8#u64),0x402010#u64)
run_def second : GlobalResolveContext.resolve_general context 2#usize (global (.Section ⟨1#u32,1#u32⟩),0#u64)
theorem one : GlobalValues.Gives context 0#usize (global (.Section ⟨0#u32,1#u32⟩)) 0#u64 0x401000#u64 := ⟨_,_,start_run⟩
theorem two : GlobalValues.Gives context 1#usize (global (.Common 8#u64 8#u64)) 0x402010#u64 0x402010#u64 := ⟨_,_,common_run⟩
theorem three : GlobalValues.Gives context 2#usize (global (.Section ⟨1#u32,1#u32⟩)) 0#u64 0x401001#u64 := ⟨_,_,second_run⟩

run_def place1 : placed_section file ⟨0#u32,1#u32⟩ (row 0#u64)
run_def place2 : placed_section file ⟨1#u32,1#u32⟩ (row 1#u64)
def symbol : bald_elf_abi.Sym := ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩

theorem seen1 : GlobalStage.Seen context ⟨0#u32,1#u32⟩ 0x401000 :=
  ⟨file,symbol,row 0#u64,_,by run_ok,by run_ok,by run_ok,place1_run,fun _ _ e => (by cases e; decide),by decide,0x401000#u64,rfl,fun _ _ => rfl⟩
theorem seen2 : GlobalStage.Seen context ⟨1#u32,1#u32⟩ 0x401001 :=
  ⟨file,symbol,row 1#u64,_,by run_ok,by run_ok,by run_ok,place2_run,fun _ _ e => (by cases e; decide),by decide,0x401001#u64,rfl,fun _ _ => rfl⟩

theorem driven : GlobalStage.Driven context (fun _ => false) names olds news := by
  refine ⟨rfl,fun n g old at_ was => ?_⟩
  obtain ⟨k,is⟩ : ∃ k, n.val = k := ⟨_,rfl⟩
  have here {m : Std.Usize} (e : m.val = k) : n = m := UScalar.eq_of_val_eq (is.trans e.symm)
  rw [is] at at_ was ⊢
  match k with
  | 0 => cases at_; cases was; obtain rfl := here (m := 0#usize) rfl; exact ⟨_,rfl,one⟩
  | 1 => cases at_; cases was; obtain rfl := here (m := 1#usize) rfl; exact ⟨_,rfl,two⟩
  | 2 => cases at_; cases was; obtain rfl := here (m := 2#usize) rfl; exact ⟨_,rfl,three⟩
  | k + 3 => cases at_
run_def ended : GlobalResolveContext.resolve_general context 3#usize (global .LinkerDefined,0#u64)
theorem four : GlobalValues.Gives context 3#usize (global .LinkerDefined) 0#u64 0x402018#u64 := ⟨_,_,ended_run⟩
end Globals

section
open Globals bald_layout_assign_values
/-- **A name that Bald defines itself**, such as `_end`. -/
theorem own_name : ∃ w id stub, w = 0x402018#u64 ∧ GlobalResolveContext.anchor_value context id w = ok (0x402018#u64,stub) := by
  obtain ⟨s,_,⟨no,_⟩ | ⟨w,id,stub,value,_,anchor⟩⟩ := GlobalValues.linked rfl rfl four
  · have no : (ok false : Result Bool) = ok true := no
    simp at no
  · have value : (ok (.Ok 0x402018#u64) : Result (core.result.Result Std.U64 anyhow.Error)) = ok (.Ok w) := value
    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at value
    exact ⟨w,id,stub,value.symm,anchor⟩
end

abbrev G0 := ArrangeWitness.global (letters "_start") (.Section ⟨0#u32,1#u32⟩)
abbrev G1 := ArrangeWitness.global (letters "c") (.Common 8#u64 8#u64)
abbrev G2 := ArrangeWitness.global (letters "f") (.Section ⟨1#u32,1#u32⟩)

theorem numbered_ {n : Nat} {g} (at_ : binding.globals[n]? = some g) : (n = 0 ∧ g = G0) ∨ (n = 1 ∧ g = G1) ∨ (n = 2 ∧ g = G2) := by
  match n with
  | 0 => cases at_; exact .inl ⟨rfl,rfl⟩
  | 1 => cases at_; exact .inr (.inl ⟨rfl,rfl⟩)
  | 2 => cases at_; exact .inr (.inr ⟨rfl,rfl⟩)
  | n + 3 => simp [binding] at at_

theorem different : G0 ≠ G1 ∧ G0 ≠ G2 ∧ G1 ≠ G2 := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> have h := congrArg (·.def) h <;> simp [ArrangeWitness.global] at h

/-- The globals of the files' symbols. -/
theorem bound_to {f k : Nat} {g} (found : binding.of files f k = some g) : (f = 0 ∧ k = 1 ∧ g = G0) ∨ (f = 0 ∧ k = 2 ∧ g = G1) ∨ (f = 1 ∧ k = 1 ∧ g = G2) := by
  match f, k with
  | 0, 0 => cases found
  | 0, 1 => cases found; exact .inl ⟨rfl,rfl,rfl⟩
  | 0, 2 => cases found; exact .inr (.inl ⟨rfl,rfl,rfl⟩)
  | 0, k + 3 => cases found
  | 1, 0 => cases found
  | 1, 1 => cases found; exact .inr (.inr ⟨rfl,rfl,rfl⟩)
  | 1, k + 2 => cases found
  | f + 2, _ => cases found

theorem taken : ∀ file sym (n : Nat) g v, binding.of files file sym = some g → binding.globals[n]? = some g → Globals.news[n]? = some v →
    addresses.values file sym = v.val := by
  obtain ⟨a,b,c⟩ := different
  intro f k n g v found at_ new
  rcases bound_to found with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rcases numbered_ at_ with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ <;>
    first | (cases new; rfl) | exact absurd e a | exact absurd e b | exact absurd e c | exact absurd e.symm a | exact absurd e.symm b | exact absurd e.symm c

/-- **What each symbol gets from the loop over the globals.** -/
theorem link_assigned : GlobalStage.Assigned files binding sections addresses Globals.context fun _ => false := by
  refine GlobalStage.assigned rfl Globals.driven (.cons (.placed rfl rfl) (.cons .common (.cons (.placed rfl rfl) .nil))) (Nat.le_refl _) (by simp [Globals.names]; scalar_tac) taken ?_
  intro n old was id k off is mem
  obtain ⟨rfl,rfl,rfl⟩ : id = 1#u32 ∧ k = 2 ∧ off = 8 := by simpa [sections] using mem
  obtain rfl : n = 1 := is.symm
  cases was
  exact ⟨_,rfl,rfl⟩

theorem interned : GlobalStage.Interned demand [first,second] files match_ binding where
  once j k g h x y a c e e' same := by
    have get {n} {g : bald_output_apply_types.bald_resolve_types.Global (σ := Unit)} {x} (at_ : binding.globals[n]? = some g)
        (e : bald_output_apply_types.bald_resolve_types.Global.impl.name g = ok x) :
        (n = 0 ∧ x = letters "_start") ∨ (n = 1 ∧ x = letters "c") ∨ (n = 2 ∧ x = letters "f") := by
      have e : (ok g.name : Result (Slice Std.U8)) = ok x := e
      simp only [Result.ok.injEq] at e
      rcases numbered_ at_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [← e,ArrangeWitness.global]
    rcases get a e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases get c e' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | rfl | exact absurd same (by decide +kernel)
  spelt f k s g use global_ found := by
    rcases uses use global_ with ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩ | ⟨rfl,rfl,named⟩ <;> cases found <;> exact ⟨_,rfl,by rw [named]; decide +kernel⟩

theorem not_local {f k : Nat} {s : Relr.Elf.Objects.Symbol} {g} (use : SameUse demand [first,second] match_ f k s) (found : binding.of files f k = some g) : s.binding ≠ 0 := by
  intro l
  obtain ⟨_,rfl,_⟩ := local_ use l
  rcases bound_to found with ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h

theorem ordinary_ {f k : Nat} {g} (found : binding.of files f k = some g) : g.def ≠ .LinkerDefined := by
  rcases bound_to found with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact fun h => nomatch h

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows scanned every

theorem located : GlobalStage.Located files binding addresses Globals.context demand [first,second] match_ t (PlacedWitness.plan t) decoded.1 where
  sections f k s u def_ use found win id same x is := by
    have at_ {id : bald_layout_assign_values.bald_input_types.InputSymbolId} {a b : Std.U32} (h : a.val = id.file.val) (h' : b.val = id.sym.val) : id = ⟨a,b⟩ := by
      cases id; exact congr (congrArg _ (UScalar.eq_of_val_eq h.symm)) (UScalar.eq_of_val_eq h'.symm)
    obtain ⟨w0,_,w2⟩ := LinkShared.names
    rw [address_ is]
    rcases bound_to found with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · cases same with | placed a b =>
      obtain rfl := at_ (a := 0#u32) (b := 1#u32) a b
      rcases uses use (not_local use found) with ⟨_,_,named⟩ | ⟨_,h,_⟩ | ⟨h,_,_⟩
      · rw [named] at win
        obtain ⟨d,here,id,v,_⟩ := winner w0
        cases here.symm.trans win
        rw [value_ knows scanned every 0 (by decide) (id.trans p0.1.symm) v]
        exact Globals.seen1
      · cases h
      · cases h
    · cases same
    · cases same with | placed a b =>
      obtain rfl := at_ (a := 1#u32) (b := 1#u32) a b
      rcases uses use (not_local use found) with ⟨h,_,_⟩ | ⟨h,_,_⟩ | ⟨_,_,named⟩
      · cases h
      · cases h
      · rw [named] at win
        obtain ⟨d,here,id,v,_⟩ := winner w2
        cases here.symm.trans win
        rw [value_ knows scanned every 3 (by decide) (id.trans p3.1.symm) v]
        exact Globals.seen2
  chosen f k s u def_ use _ found made _ := absurd made (ordinary_ found)

theorem distinct : ((((PlacedWitness.plan t).layout addresses t)).map Base.id).Nodup := by
  rw [BaldStage.layout_ids]; exact (merged knows scanned every).distinct
end

/-! ## Local symbols -/

namespace Locals
open bald_layout_local_value bald_layout_local_value.bald_input_types bald_layout_local_value.bald_layout_placement

set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- No table has an entry and every other call fails. -/
instance : Calls Unit := by
  constructor
  all_goals intros
  all_goals first | exact ok () | exact ok none | exact fail .panic

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ none
  | exact id | constructor!)

def null : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
/-- A local symbol two bytes into section 3. -/
def here : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,3#u16,2#u64,0#u64⟩
def file : ObjectFile (σ := Unit) := { (by blank : ObjectFile (σ := Unit)) with symbols := .from [null,here] (by scalar_tac) }

def output (address : Std.U64) : bald_layout_merge_types.OutputSection (σ := Unit) := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with addr := address }
def row (a : Std.U64) : Slice Placement := .from [⟨0#u32,0#u64⟩,⟨4294967295#u32,a⟩,⟨4294967294#u32,a⟩,⟨4294967293#u32,a⟩] (by scalar_tac)
/-- The tables of the link: the output sections at their addresses, and the places of `.text`, `.data` and `.bss` of both files. -/
def tables : LocalValues.Tables Unit := { (by blank : LocalValues.Tables Unit) with
  outsecs := .from [output 0x401000#u64,output 0x402000#u64,output 0x402008#u64] (by scalar_tac)
  placements := .from [row 0#u64,row 1#u64] (by scalar_tac) }

theorem same : LocalStage.Same tables sections addresses where
  count := by rw [show tables.outsecs.val = _ from Slice.from_val _ _]; rfl
  addresses k x at_ := by
    rw [show tables.outsecs.val = _ from Slice.from_val _ _] at at_
    match k with
    | 0 => cases at_; exact ⟨_,rfl,rfl⟩
    | 1 => cases at_; exact ⟨_,rfl,rfl⟩
    | 2 => cases at_; exact ⟨_,rfl,rfl⟩
    | k + 3 => cases at_

run_def null0 : placed tables 0#usize file 0#usize
run_def null1 : placed tables 1#usize file 0#usize
run_def lies : placed tables 0#usize file 1#usize
run_def visit0 : eager.visit false tables 0#usize file 0#usize 0#u64 0#u8
run_def visit1 : eager.visit false tables 1#usize file 0#usize 0#u64 0#u8
run_def visit : eager.visit false tables 0#usize file 1#usize 0#u64 0#u8

/-- The first symbol of both files. -/
theorem first_ {f : Std.Usize} (h : f.val < 2) : LocalValues.Reads tables f file 0#usize null none ∧ LocalValues.Gives tables f file 0#usize 0#u64 := by
  obtain h | h : f.val = 0 ∨ f.val = 1 := by omega
  · obtain rfl : f = 0#usize := UScalar.eq_of_val_eq h
    exact ⟨⟨by with_unfolding_all rfl,by decide,null0_run⟩,false,0#u64,0#u8,_,_,_,visit0_run⟩
  · obtain rfl : f = 1#usize := UScalar.eq_of_val_eq h
    exact ⟨⟨by with_unfolding_all rfl,by decide,null1_run⟩,false,0#u64,0#u8,_,_,_,visit1_run⟩
theorem reads_here : LocalValues.Reads tables 0#usize file 1#usize here (some (3#u32,⟨4294967293#u32,0#u64⟩)) := ⟨by with_unfolding_all rfl,by decide,lies_run⟩
theorem gives_here : LocalValues.Gives tables 0#usize file 1#usize 0x40200a#u64 := ⟨false,0#u64,0#u8,_,_,_,visit_run⟩
end Locals

/-! ## The theorems -/

section
variable {t : Target} (knows : Knows settings demand [first,second] files match_ binding (fun _ _ => true) t) (scanned : Scanned t)
  (every : ∀ p ∈ decoded.2.1, p ∈ t.job.parts)
include knows scanned every

omit scanned every in
theorem numbered : Numbered sections match_ binding t.job.source.input := by rw [(program knows.selects).2.2]; exact StageExamples.rows_numbered

/-- A definition two bytes into the `.bss` of the first file. -/
def inside_bss : Defn := ⟨0,3,2,0,0,0,none⟩

theorem local_value : (PlacedWitness.plan t).address ((PlacedWitness.plan t).layout addresses t) inside_bss = some 0x40200a := by
  have m := merged knows scanned every
  obtain ⟨_,parts,_⟩ := cut_ knows scanned every
  have mem : part 2 ∈ (PlacedWitness.plan t).parts t := by rw [parts]; exact every _ (List.getElem_mem _)
  obtain ⟨n,gives⟩ : ∃ n, (PlacedWitness.plan t).address ((PlacedWitness.plan t).layout addresses t) inside_bss = some n := by
    unfold Plan.address
    rw [show Entities.divided (PlacedWitness.plan t).entries inside_bss.sectionId = false from rfl]
    have : ((PlacedWitness.plan t).layout addresses t).any (·.id == inside_bss.sectionId) = true := by
      refine List.any_eq_true.mpr ⟨(PlacedWitness.plan t).base addresses (part 2),List.mem_append_left _ (List.mem_map_of_mem mem),?_⟩
      rw [BaldStage.base_id,p2.1]; rfl
    simp only [Bool.false_eq_true,ite_false,this,ite_true]
    exact ⟨_,rfl⟩
  have := LocalStage.value (sited knows.selects) scanned (arranged knows scanned every) m (numbered knows) (by decide) (distinct knows scanned every)
    Locals.same (file := 0#usize) (i := 1#usize) (obj := Locals.file) rfl (by decide) (sym := Locals.here) (c := inside_bss) rfl
    (.whole Locals.reads_here (by decide) (by decide) rfl rfl (fun _ no => nomatch no) mem p2.1 (fun x mx => by
      rw [show Locals.tables.outsecs.val = _ from Slice.from_val _ _] at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      rcases mx with rfl | rfl | rfl <;> decide +kernel)) gives Locals.gives_here
  rw [gives,← this]; rfl

theorem locals_ : ValuedStage.Locals demand [first,second] sections match_ addresses (PlacedWitness.plan t) t Locals.tables where
  same := Locals.same
  visited f k v use l c id value n gives := by
    obtain ⟨low,rfl,s0,v0⟩ := local_ use l
    obtain ⟨i,is⟩ : ∃ i : Std.Usize, i.val = f := ⟨UScalar.ofNatCore f (by scalar_tac),by simp⟩
    obtain ⟨reads,run⟩ := Locals.first_ (f := i) (is ▸ low)
    have none_ : ∀ p ∈ decoded.2.1, p.block.id ≠ c.sectionId := fun p mp e => by
      rw [id,s0] at e
      match f with
      | 0 => exact (numbers_ p mp).1 e
      | 1 => exact (numbers_ p mp).2 e
      | f + 2 => omega
    have outside : c.sectionId ∈ t.job.absoluteIds := by
      obtain ⟨cut,parts,_⟩ := cut_ knows scanned every
      unfold Plan.address at gives
      rw [show Entities.divided (PlacedWitness.plan t).entries c.sectionId = false from rfl] at gives
      simp only [Bool.false_eq_true,ite_false] at gives
      split at gives
      · rename_i there
        obtain ⟨b,mb,e⟩ := List.any_eq_true.mp there
        have mem := List.mem_map_of_mem (f := Base.id) mb
        rw [BaldStage.layout_ids,parts,cut,beq_iff_eq.mp e] at mem
        rcases List.mem_append.mp mem with h | h
        · obtain ⟨p,mp,e⟩ := List.mem_map.mp h
          exact absurd e (none_ p (inside knows mp))
        · exact h
      · cases gives
    exact ⟨i,0#usize,Locals.file,Locals.null,0#u64,is,by rw [is]; exact low,rfl,value.trans v0,.undefined reads rfl rfl outside,run,by
      match f with
      | 0 => rfl
      | 1 => rfl
      | f + 2 => omega⟩

/-- **All that stage 85 needs about values.** -/
theorem all_values : AddressedStage.Valued demand [first,second] match_ addresses t (PlacedWitness.plan t) := by
  obtain ⟨w0,_,_⟩ := LinkShared.names
  have input := (program knows.selects).2.2
  obtain ⟨d,found,id,_⟩ := winner w0
  have named : demand.request.options.start.bytes = LinkReserved.ascii "_start" := by decide
  have start : (LinkResolve.winners decoded.1).find (key demand.request.options.start.bytes) = some t.job.start := by
    obtain ⟨opt,i,ps,offers,_,rfl,_,_,_,start,win,begins,_⟩ := knows.world
    obtain ⟨hidden,rfl⟩ := offers_ offers
    rw [input] at win
    exact win.trans (by rw [begins])
  have same : t.job.start = d := by
    have win : oracle decoded.1 (key (LinkReserved.ascii "_start")) = some t.job.start := by rw [← lookup_oracle,← named]; simpa [winners] using start
    exact Option.some.inj (win.symm.trans found)
  obtain ⟨s,at_,spelt,global_⟩ : ∃ s, info₁.symbols[1]? = some s ∧ s.name = LinkReserved.ascii "_start" ∧ s.binding ≠ 0 := by
    have h : (spelt info₁)[1]? = some (LinkReserved.ascii "_start",1) := by rw [symbols₁]; rfl
    rw [spelt,List.getElem?_map,Array.getElem?_toList] at h
    obtain ⟨s,at_,e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨s,at_,congrArg Prod.fst e,by rw [show s.binding = 1 from congrArg Prod.snd e]; decide⟩
  have use : SameUse demand [first,second] match_ 0 1 s :=
    ⟨⟨[first,second],first,first,info₁,info₁,0,⟨[],rfl,rfl⟩,rfl,rfl,rfl,read₁.1,read₁.1,(Array.getElem?_eq_some_iff.mp at_).choose,at_⟩⟩
  have still (f k) : GlobalStage.Live files binding (fun _ => false) f k := fun _ _ _ _ => rfl
  exact ValuedStage.symbols bound input knows.selects ⟨⟨[],decoded.2.2,rfl,decodes⟩⟩ scanned (arranged knows scanned every) (merged knows scanned every)
    StageExamples.rows_numbered (fun p mp => (program knows.selects).1 p mp) (by decide) (distinct knows scanned every) (placed_ knows) interned link_assigned
    (located knows scanned every) (fun f k _ _ _ _ => still f k) (fun _ _ _ _ _ found made => absurd made (ordinary_ found)) (locals_ knows scanned every) start
    (news := Globals.news) ⟨0,_,_,rfl,rfl,⟨_,rfl,by decide +kernel⟩,fun _ _ _ => rfl⟩ taken use global_ (spelt.trans named.symm) (still 0 1)
    (every (part 0) (List.getElem_mem _)) (by rw [same,id]; exact p0.1) (fun _ no => nomatch no)
end

/-- **The address of a symbol in `.bss`, and what stage 85 needs about all symbols of the link.** -/
theorem valued_link : ∃ t, Selects demand t ∧ (PlacedWitness.plan t).address ((PlacedWitness.plan t).layout addresses t) inside_bss = some 0x40200a ∧
    AddressedStage.Valued demand [first,second] match_ addresses t (PlacedWitness.plan t) := by
  obtain ⟨t,knows,scanned,every⟩ := known
  exact ⟨t,knows.selects,local_value knows scanned every,all_values knows scanned every⟩

run_def text_output : bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section 4294967295#u32

/-- A symbol in the `.text` of the second file, from the row of its section alone. -/
theorem spot_address : ∃ t c, Selects demand t ∧ c.value = 0 ∧ (PlacedWitness.plan t).address ((PlacedWitness.plan t).layout addresses t) c = some 0x401001 := by
  obtain ⟨t,knows,scanned,every⟩ := known
  obtain ⟨_,parts,_⟩ := cut_ knows scanned every
  obtain ⟨o,x,out,there,at_⟩ := SymbolStage.address_of_spots (arranged knows scanned every) (numbered knows) (by decide) (distinct knows scanned every)
    (file := 1) (sec := 1) (by decide) (by decide) rfl (c := ⟨0,8589934593,0,0,0,0,none⟩) rfl (fun _ no => nomatch no) (q := part 3)
    (by rw [parts]; exact every _ (List.getElem_mem _)) p3.1
  have found : o = 0#u32 := by
    have h := out.symm.trans text_output_run
    simp only [Result.ok.injEq,Option.some.injEq] at h
    exact h
  subst found
  exact ⟨t,_,knows.selects,rfl,at_ 0x401000 ⟨_,rfl,rfl⟩⟩

/-! ## A symbol of any binding -/

namespace Symbols
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_layout_merge_types

set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- An input section without merging calls none of these. -/
instance : ForeignCalls Unit := by
  constructor
  all_goals intros
  all_goals exact fail .panic

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | constructor!)

/-- A symbol two bytes into section 3. -/
def symbol : SymbolValues.Sym := { (by blank : SymbolValues.Sym) with st_shndx := 3#u16, st_value := 2#u64 }
def object : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit) :=
  { (by blank : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit)) with symbols := .from [by blank,symbol] (by scalar_tac) }
def output (address : Std.U64) : OutputSection (σ := Unit) := { (by blank : OutputSection (σ := Unit)) with addr := address }
def outs : Slice (OutputSection (σ := Unit)) := .from [output 0x401000#u64,output 0x402000#u64,output 0x402008#u64] (by scalar_tac)
def still : bald_layout_assign_symbols.bald_layout_placement.Deletions := by blank
run_def moves : still.moves_symbols

end Symbols

section
open Symbols bald_layout_assign_symbols
/-- **`section_sym_value` gives it the address that the reference gives the definition.** -/
theorem bss_value : ∃ t v, Selects demand t ∧ section_sym_value object ⟨0#u32,1#u32⟩ (some (3#u32,⟨4294967293#u32,0#u64⟩)) outs (.from [] (by simp)) still = ok (.Ok v) ∧
    (PlacedWitness.plan t).address ((PlacedWitness.plan t).layout addresses t) inside_bss = some v.val := by
  obtain ⟨t,knows,scanned,every⟩ := known
  obtain ⟨_,parts,_⟩ := cut_ knows scanned every
  have outs_ : outs.val = _ := Slice.from_val _ _
  have at_ (k : Nat) (x) (at_ : outs.val[k]? = some x) : SymbolStage.At addresses k x.addr.val := by
    rw [outs_] at at_
    match k with
    | 0 => cases at_; exact ⟨_,rfl,rfl⟩
    | 1 => cases at_; exact ⟨_,rfl,rfl⟩
    | 2 => cases at_; exact ⟨_,rfl,rfl⟩
    | k + 3 => cases at_
  have low : ∀ x ∈ outs.val, x.addr.val + 0 + symbol.st_value.val < 2^64 := by
    intro x mx
    rw [outs_] at mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    rcases mx with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨v,run,is⟩ := SymbolStage.whole_of_spots (arranged knows scanned every) (numbered knows) (by decide) (distinct knows scanned every) object ⟨0#u32,1#u32⟩ 3#u32
    ⟨4294967293#u32,0#u64⟩ outs (.from [] (by simp)) still (sym := symbol) (by rw [show object.symbols.val = _ from Slice.from_val _ _]; rfl) (by decide) rfl moves_run
    (by rw [outs_]; rfl) at_ (by decide) rfl (c := inside_bss) rfl rfl (fun _ no => nomatch no) (q := part 2)
    (by rw [parts]; exact every _ (List.getElem_mem _)) p2.1 low
  exact ⟨t,v,knows.selects,run,is⟩
end

#print axioms bss_value
#print axioms own_name
#print axioms link_assigned
#print axioms spot_address
#print axioms valued_link
end
end ValuedExample
