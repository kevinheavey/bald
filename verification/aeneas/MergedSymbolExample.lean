import BaldStageTables
import SymbolStage

/-! A merged section with two constants of two bytes that change places in the output. A symbol at the second one gets the address where that lies now. -/
open Aeneas Aeneas.Std Result
namespace MergedSymbolExample
open LinkObjects LinkPlan LinkReference
open BaldStage (Plan Addresses Target)
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_layout_merge_types

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none | exact Slice.from [] (by simp)
  | exact alloc.vec.Vec.new _ | exact Slice.new _ | constructor!)

set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

def frags : List MergeFrag := [⟨0#u32,2#u32,2#u32,true,0#u8⟩,⟨2#u32,0#u32,2#u32,true,0#u8⟩]
noncomputable def table : Slice MergeFrag := .from frags (by simp [frags]; scalar_tac)
theorem table_ : table.val = frags := Slice.from_val _ _

/-- The table of the only merged section. -/
noncomputable instance : ForeignCalls Unit := by
  constructor
  all_goals first
    | exact fun (_ : FragMap (σ := Unit)) => ok 2#usize
    | exact fun (_ : FragMap (σ := Unit)) => ok frags[0]?
    | exact fun (_ : FragMap (σ := Unit)) => ok table
    | exact fun (_ : FragMap (σ := Unit)) (v : Std.U64) => ok (.Ok (if v = 0#u64 then 2#u64 else if v = 1#u64 then 3#u64 else if v = 2#u64 then 0#u64 else if v = 3#u64 then 1#u64 else 2#u64))
    | (intros; exact fail .panic)

/-! ## The program and its plan -/

def owner : LinkResolve.Object := ⟨[],[],[],some 0,[],[],[],[],{}⟩
def constants : Part := ⟨⟨owner,1,[],false,false,[],none⟩,4,18,false,LinkReserved.ascii ".rodata",1,[],2,[],false,none⟩
def second : LinkResolve.Defn := ⟨5,1,2,0,2,1,none⟩
def job : LinkObjects.Job := ⟨⟨⟨[owner],[],.gnu⟩,[constants.block],[],false,[]⟩,[constants],second,{},[],none⟩
def program : Target := ⟨job,none,fun _ _ => True⟩

def plan : Plan := ⟨[],[],[⟨1,⟨0,2⟩,0⟩,⟨1,⟨2,4⟩,7⟩],[],fun id => if id = 1 then (0,2) else (0,0)⟩

theorem entries_ : (plan.parts program).map (·.block.id) = [1,7] := by decide +kernel

/-! ## Bald's tables -/

local instance : bald_output_apply_types.Foreign Unit := ⟨Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,ok⟩

def rows : BaldStage.Fragments := ⟨0#u32,[⟨0#u32,2#u32,2#u32,true,0#u8⟩,⟨2#u32,0#u32,2#u32,true,0#u8⟩]⟩
def output : bald_output_apply_types.bald_layout_merge_types.OutputSection :=
  ⟨.from [] (by simp),2#u64,1#u32,none,1#u64,4#u64,2#u64,0x3000#u64,0x3000#u64,0x3000#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩
def sections : BaldStage.Sections where
  outputs := [output]
  placements := fun file sec => if file = 0 ∧ sec = 1 then some ⟨2#u32,0#u64⟩ else none
  merges := [rows]
  pools := fun _ => [(0,4)]
  commons := []
  frames := []
  note := none
  metadata := []
def match_ : BaldStage.Match := ⟨[0],none,fun _ s => s,fun _ s => s⟩
def binding : BaldStage.Binding Unit := ⟨[],[],fun _ _ => false⟩
def places : Addresses :=
  { outputs := [output], segments := [], page := 4096, tls := none, index := none, headers := 0, finish := 0, values := fun _ _ => 0, entry := 0 }

theorem placed {file sec p} (at_ : sections.placements file sec = some p) : file = 0 ∧ sec = 1 ∧ p = ⟨2#u32,0#u64⟩ := by
  simp only [sections] at at_
  split at at_
  · rename_i h; cases at_; exact ⟨h.1,h.2,rfl⟩
  · cases at_

theorem merges : bald_output_apply_types.bald_layout_placement.Placement.checked_merge_map ⟨2#u32,0#u64⟩ = ok (some 0#u32) := by
  obtain ⟨r,run,is⟩ := bald_output_apply_types.merge_exact ⟨2#u32,0#u64⟩
  rw [run,(is 0#u32).mpr ⟨rfl,rfl⟩]

theorem numbered : BaldStage.Numbered sections match_ binding job.source.input where
  few _ _ _ at_ := by obtain ⟨_,rfl,_⟩ := placed at_; decide
  small _ _ h := h
  own _ _ _ _ _ _ _ e := e
  merged _ _ _ _ _ _ _ e := e
  commons _ _ _ _ _ _ mem := by cases mem

theorem tabled : BaldStage.MergeTable sections match_ constants rows where
  here := ⟨0,1,_,0#u32,by decide,rfl,rfl,merges,rfl⟩
  some_ := by decide
  tiles := by simp [rows,BaldStage.rowSpan,Entities.Tiles,constants]
  units f mf := by
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl | rfl <;> decide +kernel

theorem seated : BaldStage.Seated sections match_ program plan where
  seats e me := by
    simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at me
    rcases me with rfl | rfl
    · exact ⟨constants,List.mem_singleton.mpr rfl,rows,_,tabled,List.mem_cons_self,rfl,rfl,rfl⟩
    · exact ⟨constants,List.mem_singleton.mpr rfl,rows,_,tabled,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,rfl⟩
  parts e me := by
    have : e.id ∈ (plan.parts program).map (·.block.id) := by
      rw [entries_]
      simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at me
      rcases me with rfl | rfl <;> decide
    exact List.mem_map.mp this
  cover p mp _ v low := by
    obtain rfl := List.mem_singleton.mp mp
    have low : v < 4 := low
    by_cases h : v < 2
    · exact ⟨_,List.mem_cons_self,rfl,by simp [Entities.Span.has,h]⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,by simp [Entities.Span.has]; omega⟩

theorem distinct : ((plan.layout places program).map Base.id).Nodup := by decide +kernel

/-! ## The symbol -/

noncomputable def symbols : List SymbolValues.Sym := [(by blank : SymbolValues.Sym),{ (by blank : SymbolValues.Sym) with st_shndx := 1#u16, st_value := 2#u64 }]
noncomputable def object : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit) :=
  { (by blank : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit)) with
    symbols := .from symbols (by simp [symbols]; scalar_tac), sections := .from [by blank,by blank] (by simp; scalar_tac) }
noncomputable def outs : Slice (OutputSection (σ := Unit)) := .from [{ (by blank : OutputSection (σ := Unit)) with addr := 0x3000#u64 }] (by simp; scalar_tac)

theorem finds (m : FragMap (σ := Unit)) : SymbolValues.Table m table where
  all := rfl
  count := by
    have : Slice.len table = 2#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.length,table_]; rfl)
    rw [this]; rfl
  first := by rw [table_]; rfl
  find v k f last within := by
    obtain ⟨at_,low,next⟩ := last
    rw [table_] at at_ next within
    have value {n : Nat} {x : Std.U64} (h : v.val = n) (is : x.val = n) : v = x := UScalar.eq_of_val_eq (h.trans is.symm)
    match k with
    | 0 =>
      cases at_
      have high : v.val < 2 := next 1 _ (by decide) rfl
      obtain h | h : v.val = 0 ∨ v.val = 1 := by omega
      · obtain rfl := value (x := 0#u64) h rfl; exact ⟨2#u64,rfl,rfl⟩
      · obtain rfl := value (x := 1#u64) h rfl; exact ⟨3#u64,rfl,rfl⟩
    | 1 =>
      cases at_
      have low : 2 ≤ v.val := low
      have high : v.val ≤ 4 := by
        rcases within with h | h
        · exact Nat.le_of_lt h
        · exact Nat.le_of_eq h.1
      obtain h | h | h : v.val = 2 ∨ v.val = 3 ∨ v.val = 4 := by omega
      · obtain rfl := value (x := 2#u64) h rfl; exact ⟨0#u64,rfl,rfl⟩
      · obtain rfl := value (x := 3#u64) h rfl; exact ⟨1#u64,rfl,rfl⟩
      · obtain rfl := value (x := 4#u64) h rfl; exact ⟨2#u64,rfl,rfl⟩
    | k + 2 => cases at_

/-- **The symbol moves with its constant**, to the start of the output section. -/
theorem moved (m : FragMap (σ := Unit)) (del) (into : m.outsec = 0#u32) : ∃ w, section_sym_value (σ := Unit) object ⟨0#u32,1#u32⟩ (some (1#u32,⟨2#u32,0#u64⟩)) outs
    (.from [m] (by simp; scalar_tac)) del = ok (.Ok w) ∧ w.val = 0x3000 := by
  have outs_ : outs.val = _ := Slice.from_val _ _
  refine SymbolStage.entry_of_tables seated numbered (by decide) distinct object ⟨0#u32,1#u32⟩ 1#u32 ⟨2#u32,0#u64⟩ outs _ del (n := 0#u32) (x := m) (frags := table)
    (by rw [show object.symbols.val = _ from Slice.from_val _ _]; rfl) (by decide +kernel) rfl rfl (by rw [Slice.from_val]; rfl) (finds m)
    (by rw [show object.sections.val = _ from Slice.from_val _ _]; decide) (by rw [outs_]; rfl) (fun k y at_ => ?_) (q := constants) (List.mem_singleton.mpr rfl) tabled
    (by rw [table_]; rfl) (by rw [into]; rfl) (by decide) (c := second) rfl rfl (fun y my f mf => ?_) (by decide +kernel)
  · rw [outs_] at at_
    match k with
    | 0 => cases at_; exact ⟨output,rfl,rfl⟩
    | k + 1 => cases at_
  · rw [outs_] at my
    rw [table_] at mf
    obtain rfl := List.mem_singleton.mp my
    simp only [frags,List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl | rfl <;> decide +kernel

#print axioms moved
end MergedSymbolExample
