import BindDefinition
import WalkVisibleExample
import Evaluate
import SystemExampleHidden

/-! One object that defines the function `f`, from its bytes to the definition that both linkers give to the name. Bald's walk runs on what its reader
makes of the bytes, and the Lean linker decodes them. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases RunForward
open LinkResolve hiding Demand
open LinkObjects LinkPlan LinkReference Relr.Elf Objects
open BaldStage (ReadsTables)
namespace BindExample
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

instance : bald_output_apply_types.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => ok (.new _)⟩

def bytes : ByteArray := LinkShared.second
def rows : List Objects.Section := [⟨0,0,0,0,0,0,0,0⟩,⟨1,1,6,496,1,0,0,0⟩,⟨2,1,3,497,1,0,0,0⟩,⟨3,8,3,498,0,0,0,0⟩,⟨4,2,0,448,48,5,1,24⟩,⟨5,3,0,498,36,0,0,0⟩]
def info : FileInfo := ⟨rows.toArray,4,#[⟨[],0,0,0,0,0⟩,⟨[102],1,16,0,0,0⟩]⟩
deriving instance DecidableEq for Objects.Section, Objects.Symbol, FileInfo

theorem read : readInfoAs 8 1 bytes = .ok info := by
  have same : (match readInfoAs 8 1 bytes with | .ok f => decide (f = info) | .error _ => false) = true := by decide +kernel
  split at same
  · rename_i f is; rw [is,of_decide_eq_true same]
  · cases same

/-! What Bald reads. -/
def text_ : List Nat := [0,102,0,46,116,101,120,116,0,46,100,97,116,97,0,46,98,115,115,0,46,115,121,109,116,97,98,0,46,115,116,114,116,97,98,0]
def names : Slice Std.U8 := .from (text_.map fun c => (⟨BitVec.ofNat 8 c⟩ : Std.U8)) (by simp [text_]; scalar_tac)
def data : Slice Std.U8 := .from (bytes.data.toList.map fun c => (⟨c.toBitVec⟩ : Std.U8)) (by
  simp only [List.length_map]
  exact Nat.le_trans (show _ ≤ 4096 by decide +kernel) (by scalar_tac))
def headers : List bald_output_apply_types.bald_elf_abi.Shdr := [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
  ⟨3#u32,1#u32,6#u64,0#u64,496#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,⟨9#u32,1#u32,3#u64,0#u64,497#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩,
  ⟨15#u32,8#u32,3#u64,0#u64,498#u64,0#u64,0#u32,0#u32,1#u64,0#u64⟩,⟨20#u32,2#u32,0#u64,0#u64,448#u64,48#u64,5#u32,1#u32,8#u64,24#u64⟩,
  ⟨28#u32,3#u32,0#u64,0#u64,498#u64,36#u64,0#u32,0#u32,1#u64,0#u64⟩]
def symbols_ : List bald_output_apply_types.bald_elf_abi.Sym := [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩]

def parsed : BaldStage.Parsed Unit where
  file := ⟨toStr "",none,data,62#u16,false,false,0#u32,⟨0#u32,0#u32,0#u32⟩,(),(),none,false,none,
    .from headers (by simp [headers]; scalar_tac),names,.from symbols_ (by simp [symbols_]; scalar_tac),names,
    .new _,1#usize,none,⟨.new _,.new _,false,.new _⟩,.new _,(),0#usize,.new _,.new _,Array.repeat 17#usize 0#u32,.new _,
    .new _,.new _,.new _,0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩
  rows _ := []

theorem headers_are : parsed.file.sections.val = headers := by unfold parsed; rw [Slice.from_val]
theorem symbols_are : parsed.file.symbols.val = symbols_ := by unfold parsed; rw [Slice.from_val]

theorem shndx (i : Std.Usize) (x : bald_output_apply_types.bald_elf_abi.Sym) (k : Std.U32) (at_ : parsed.file.symbols.val[i.val]? = some x)
    (low : x.st_shndx.val ≠ 0xffff) (is : k.val = x.st_shndx.val) : parsed.file.sym_shndx i = ok k := by
  have load : Slice.index_usize parsed.file.symbols i = ok x := by
    unfold Slice.index_usize; rw [show parsed.file.symbols[i]? = some x from at_]
  unfold bald_output_apply_types.bald_input_types.ObjectFile.sym_shndx
  rw [load]
  have far : ¬x.st_shndx = 65535#u16 := fun no => low (by rw [no]; rfl)
  simp [bald_output_apply_types.bald_elf_types.SHN_XINDEX,far]
  exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,is]; exact Nat.mod_eq_of_lt (by scalar_tac))

theorem spelled (n : Nat) : BaldStage.text names n = (text_.drop n).takeWhile (· != 0) := by
  unfold BaldStage.text names; rw [Slice.from_val,List.map_drop]; rfl

theorem reads_ : ReadsTables parsed bytes info where
  read := read
  bytes := by
    show ByteArray.mk ((data.val.map fun x => x.val.toUInt8).toArray) = bytes
    unfold data
    rw [Slice.from_val,List.map_map]
    refine ByteArray.ext (Array.ext' ?_)
    show (bytes.data.toList.map _).toArray.toList = _
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    exact UInt8.ofNat_toNat
  sections := by
    rw [headers_are]
    show List.Forall₂ _ headers rows
    simp only [headers,rows,List.forall₂_cons,List.forall₂_nil_left_iff,and_true]
    and_intros <;> constructor <;> rfl
  headers i h at_ := by
    have table_ : info.sections[Objects.sectionNames bytes]? = some ⟨5,3,0,498,36,0,0,0⟩ := by decide +kernel
    rw [headers_are] at at_
    have low : i < 6 := by have := (List.getElem?_eq_some_iff.mp at_).choose; simpa [headers] using this
    have facts : ∀ i < 6, some (number bytes (number bytes 40 8 + 64*i + 48) 8) = (headers[i]?).map (·.sh_addralign.val) ∧
        (match Objects.nameAt bytes ⟨5,3,0,498,36,0,0,0⟩ (number bytes (number bytes 40 8 + 64*i) 4) with
          | .ok n => some n | .error _ => none) = (headers[i]?).map fun h => (text_.drop h.sh_name.val).takeWhile (· != 0) := by decide +kernel
    obtain ⟨one,named⟩ := facts i low
    rw [at_] at one named
    refine ⟨fun a is _ => ?_,fun t tab kind n name_ => ?_⟩
    · rw [is]; exact (Option.some.inj one).symm
    · obtain rfl := Option.some.inj (table_.symm.trans tab)
      rw [name_] at named
      exact (spelled _).trans (Option.some.inj named).symm
  symbols := by
    refine ⟨by rw [symbols_are]; rfl,fun i x s one two => ?_⟩
    have at_ := one
    rw [symbols_are] at one
    match i with
    | 0 =>
      cases one; cases two
      exact ⟨(spelled _).trans (by decide),⟨0#usize,0#u32,rfl,shndx 0#usize _ _ at_ (by decide) rfl,by decide⟩,rfl,rfl,rfl,rfl⟩
    | 1 =>
      cases one; cases two
      exact ⟨(spelled _).trans (by decide),⟨1#usize,1#u32,rfl,shndx 1#usize _ _ at_ (by decide) rfl,by decide⟩,rfl,rfl,rfl,rfl⟩
    | i + 2 => cases one
  globals _ i s at_ := by
    show _ ↔ i < 1
    match i with
    | 0 => cases at_; decide
    | 1 => cases at_; decide
    | i + 2 => cases at_

/-! What the Lean linker decodes. -/
def options : LinkOptions := {LinkOptions.legacy none with flavor := some .lld}
def decoded : Input × List Part × List Absolute := match decodeWith [bytes] [] options .reference with | .ok x => x | .error _ => ⟨⟨[],[],.gnu⟩,[],[]⟩
theorem decodes : decodeWith [bytes] [] options .reference = .ok (decoded.1,decoded.2.1,decoded.2.2) := by
  have good : (decodeWith [bytes] [] options .reference).isOk = true := by decide +kernel
  unfold decoded
  split
  · assumption
  · rename_i h; rw [h] at good; cases good
theorem keeps : discarded decoded.1 = [] := by decide +kernel
theorem selected_ : (select decoded.1).map LinkResolve.Object.fileSlot = [none,some 0] := by decide +kernel

/-! The walk over the object. -/
def f_ : bald_elf_abi.Sym := ⟨1#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩
def mine : bald_input_types.ObjectFile (σ := Unit) :=
  {file 0#u32 f_ with symbols := list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,f_], first_global := 1#usize}
def inputs : Inputs (σ := Unit) := ⟨list [mine],list [none],⟨true,false⟩⟩
/-- The shard has the second symbol. -/
def on : Contents := ⟨fun _ => (0,1),fun _ _ => ⟨1#usize,(0#u32 : Std.U32),false⟩,fun _ => false⟩
def table : Table (σ := Unit) (Option (bald_resolve_types.Global (σ := Unit))) := {SymbolStepCases.table with number := fun t _ _ => ok (⟨1#usize,0#u32,false⟩,t)}

run_def walked : walk_shard table reports inputs none (list []) WalkVisibleExample.nothing []
theorem runs : ∃ g, walked.1 = some g := ⟨_,rfl⟩

theorem lawful : Lawful table on WalkVisibleExample.shows (fun _ _ _ => True) where
  enter := WalkVisibleExample.lawful.enter
  excludes := WalkVisibleExample.lawful.excludes
  number _ _ _ _ _ _ _ _ ran := by simp only [table,ok.injEq] at ran; cases ran; exact ⟨rfl,by decide,rfl,trivial⟩
  global := WalkVisibleExample.lawful.global

theorem symbol_at {j : Nat} {s} (at_ : info.symbols[j]? = some s) : j = 0 ∧ s = ⟨[],0,0,0,0,0⟩ ∨ j = 1 ∧ s = ⟨[102],1,16,0,0,0⟩ := by
  match j with
  | 0 => cases at_; exact .inl ⟨rfl,rfl⟩
  | 1 => cases at_; exact .inr ⟨rfl,rfl⟩
  | _+2 => cases at_

theorem occurs : Occurs inputs on (fun _ => info) (fun _ => 0) 0 where
  sizes f v file := by
    have : f < 1 := (List.getElem?_eq_some_iff.mp file).1
    obtain rfl : f = 0 := by omega
    cases file; rfl
  bytes _ j x _ at_ := by rcases symbol_at at_ with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  listed f lt := by
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    rfl
  numbers p hp q hq := by
    change p ∈ [(0,0)] at hp
    change q ∈ [(0,0)] at hq
    simp only [List.mem_singleton.mp hp,List.mem_singleton.mp hq,eq_self]

/-- The object is the same for both linkers. -/
theorem one : OneObject mine parsed bytes bytes info info id id 0 [] none false where
  carried := ⟨by rw [symbols_are]; rfl,rfl⟩
  reads := reads_
  moved := Edited.Moved.refl read
  unversioned := by
    have all : ∀ i s, Edited.Global info i s → 64 ∉ s.name := fun i s g => by rcases symbol_at g.1 with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    exact ⟨all,all⟩
  housed i s g _ := by
    rcases symbol_at g.1 with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact absurd rfl g.2
    · exact .inr ⟨_,rfl,rfl,by decide⟩
  long i x k at_ no := by
    match i with
    | 0 => cases at_; cases no
    | 1 => cases at_; cases no
    | _+2 => cases at_
  masked := by simp
  real := by simp

/-- Bald's only file is the first input. -/
def matched : BaldStage.Match := ⟨[0],none,fun _ => id,fun _ => id⟩
theorem together : Together inputs on [parsed] matched [bytes] [] (fun _ => info) (fun _ => info) where
  length := rfl
  few := by decide
  once := by decide
  note _ _ no := nomatch no
  file a n v slot file := by
    match a with
    | 0 => cases slot; cases file; exact ⟨parsed,bytes,bytes,rfl,rfl,read,by decide,one⟩
    | _+1 => cases slot

theorem static : LinkReference.Targets.Static .reference := .inl rfl
theorem chosen_ (n : Nat) : some n ∈ (select decoded.1).map LinkResolve.Object.fileSlot ↔ n ∈ [0] ∨ (none : Option Nat) = some n := by rw [selected_]; simp
theorem gone : ([] : List Nat) = discarded decoded.1 ++ [] := by rw [keeps]; rfl
theorem spelled_ {p} (here : p ∈ places on inputs.files.val.length) : spelling (fun _ => info) on p = [102] := by
  change p ∈ [(0,0)] at here
  rw [List.mem_singleton.mp here]; rfl

/-- **The walk has the names that it needs**, since the Lean linker accepts the object in LLD mode. -/
theorem plain : Plain inputs on :=
  together.files.plain occurs (reg := [bytes]) (arc := []) (opt := options) static decodes rfl gone chosen_ (by decide +kernel) (fun _ => rfl) rfl
    (fun p here => by rw [spelled_ here]; simp)

theorem first_ : bald_input_origin.Origin.loaded_before mine.origin mine.origin = ok false := by run_ok
theorem follows (files : List Nat) (_ : (select decoded.1).map LinkResolve.Object.fileSlot = none :: files.map some) (nm : Nat) : Follows inputs on nm files [0] := by
  refine ⟨fun f m => ?_,fun a b x y lt _ hy => ?_⟩
  · have : f = mine := by simpa [inputs,list] using m
    subst this
    exact ⟨false,first_⟩
  · have : b < 1 := (List.getElem?_eq_some_iff.mp hy).1
    omega

theorem definitions : unmasked decoded.1 = [⟨key [102],1,0,1,0,0,none⟩] := by decide +kernel
theorem row_ {nm : Nat} {o : Visit Unit} (m : o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm) :
    o.tentative = false ∧ rowOf [0] (fun _ => info) (fun _ => id) o = ⟨key [102],1,0,1,0,0,none⟩ := by
  obtain ⟨p,here,made⟩ := List.mem_filterMap.mp m
  have here := (List.mem_filter.mp here).1
  change p ∈ [(0,0)] at here
  obtain rfl := List.mem_singleton.mp here
  cases made
  exact ⟨by decide,by decide +kernel⟩
/-- The program can contain the definition. -/
theorem placed : ∀ d ∈ unmasked decoded.1, ¬BaldStage.Unplaced decoded.1 decoded.2.1 d := by
  rw [definitions]
  intro d m
  obtain rfl := List.mem_singleton.mp m
  have here : (decoded.2.1.any fun p => p.block.id == 1) = true := by decide +kernel
  have alone : (decoded.2.1.all fun p => p.block.linkOrder.isNone) = true := by decide +kernel
  rintro (lost | ⟨_,_,none_⟩)
  · suffices ∀ id, ¬Spared.Lost decoded.1 decoded.2.1 id from this _ lost
    rintro _ (gone | ⟨m,next,_⟩ | ⟨m,next,_⟩)
    · rw [keeps] at gone; cases gone
    all_goals
      have := List.all_eq_true.mp alone _ m
      rw [next] at this; cases this
  · obtain ⟨p,m,same⟩ := List.any_eq_true.mp here
    exact none_ p m (by simpa using same)

/-- **Bald takes the definition of `f` that the Lean linker takes**: the symbol of this object. -/
theorem same_definition : ∃ out g, walk_shard table reports inputs none (list []) WalkVisibleExample.nothing [] = ok out ∧ out.1 = some g ∧
    BaldStage.SameDefinition [parsed] matched decoded.1 decoded.2.1 [102] (shown g.def) := by
  obtain ⟨g,some_⟩ := runs
  have here : ((0,0) : Place) ∈ places on inputs.files.val.length := by decide
  obtain ⟨ids,_,all⟩ := together.files.winners occurs lawful (fun _ _ _ _ _ _ _ _ _ _ => trivial) plain trivial (fun n => by simp [WalkVisibleExample.shows]) walked_run
    (reg := [bytes]) (arc := []) (opt := options) static decodes rfl gone chosen_ (by rw [selected_]; decide) follows
    (fun _ o m yes => by rw [(row_ m).1] at yes; cases yes)
  obtain ⟨_,winner⟩ := all _ here [102] (spelled_ here) (by simp) (by simp [options,LinkOptions.legacy])
  obtain ⟨g',c,some',holds,agree⟩ := winner (.inr (by decide +kernel))
  obtain rfl : g = g' := Option.some.inj (some_.symm.trans some')
  have left : Leaves decoded.1 decoded.2.1 [] := .nothing placed
  rcases together.definition occurs (reg := [bytes]) (arc := []) (opt := options) decodes here holds (by rw [spelled_ here]; exact agree) left
    (fun o m _ => by rw [show rowOf matched.slots _ matched.symbol o = _ from (row_ m).2,spelled_ here]; decide +kernel) with h | h
  · rw [spelled_ here] at h; exact ⟨walked,g,walked_run,some_,h⟩
  · obtain ⟨t,win,un,_⟩ := h
    have : oracle decoded.1 (key [102]) = some ⟨key [102],1,0,1,0,0,none⟩ := by decide +kernel
    rw [spelled_ here,this] at win
    cases win
    exact (placed _ (by rw [definitions]; simp) un).elim

#print axioms plain
#print axioms same_definition
end BindExample
