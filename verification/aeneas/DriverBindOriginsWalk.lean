import Batteries.Tactic.OpenPrivate
import DriverProductionDuplicate
import ShardTable

/-! The numbering loop sees a slice starting at zero. Names.number sees
the full occurrence list, starting at the shard offset. Read the assigned
local number from the actual unkeyed occurrence, before rebasing the slot. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_occ (Occ)
open private pick_exact from ShardTable
namespace LinkReference.Equivalence.DriverBindOrigins
open DriverProductionDuplicate
open Relr.Elf.Objects (FileInfo)

variable {ω τ : Type} [bald_resolve_walk.Foreign ω] [bald_output_apply_types.Foreign τ]

structure Region (ω : Type) [bald_resolve_walk.Foreign ω] where
  names : region.Names (σ := ω)
  shard : Std.Usize
  base : Std.U32
  exclude : Bool

namespace Region
variable (d : Region ω)

noncomputable def walk := contents d.names d.shard d.base false d.exclude

def bounds (f : Nat) : Nat × Nat :=
  match d.names.per_file.val[f]? with
  | some (_,offsets) =>
    ((offsets.val.getD d.shard.val 0#u32).val,(offsets.val.getD (d.shard.val+1) 0#u32).val)
  | none => (0,0)

def span (f : Nat) : Nat × Nat := (0,(d.bounds f).2 - (d.bounds f).1)

def place (p : Place) : Place := (p.1,(d.bounds p.1).1 + p.2)

def entries (f : Nat) : List Occ :=
  match d.names.per_file.val[f]? with
  | some (os,_) => os.val
  | none => []

/-- The numbering state's occurrence storage is indexed by file and
absolute position. Only unkeyed entries carry their own local ID. -/
def stored (rows : Nat → List Occ) (p : Place) : Option Nat := do
  let o ← (rows p.1)[(d.place p).2]?
  match (Occ.keyed o).match, (Occ.local o).match with
  | .ok false, .ok k => some k.val
  | _, _ => none

def index (us : List (BaldStage.Parsed τ)) (p : Place) : Nat :=
  match us[p.1]?, (d.entries p.1)[(d.place p).2]? with
  | some u, some o => o.sym.val - u.file.first_global.val
  | _, _ => 0

/-- Successful accesses to the slot table. No specified result. -/
def Ready (p : Place) : Prop :=
  ∃ here, ∃ i : Std.Usize, ∃ o, hereOf d.names p.1 = some here ∧
    i.val = (d.place p).2 ∧ d.names.number here d.base i = ok o

theorem numbered {p : Place} (ready : d.Ready p) {id : Nat}
    (assigned : d.stored d.entries p = some id) :
    ∃ occ, (d.entries p.1)[(d.place p).2]? = some occ ∧
      (d.walk.at_ p.1 (d.place p).2).symbol.val = occ.sym.val ∧
      nameAt d.walk (d.place p) = id ∧
      ∃ slot : Std.U32 × (Std.U32 → Std.U32),
        (∃ here, hereOf d.names p.1 = some here ∧
          here.slots.val[((d.walk.at_ p.1 (d.place p).2).symbol.bv - here.first.bv).toNat]? = some slot) ∧
        (slot.2 slot.1).bv = d.base.bv + BitVec.ofNat 32 id := by
  obtain ⟨here,i,o,atFile,atIndex,run⟩ := ready
  have picked : d.walk.at_ p.1 (d.place p).2 = o := by
    refine pick_exact ⟨here,i,atFile,atIndex,run⟩ ?_
    rintro y ⟨h,j,he,je,other⟩
    obtain rfl : j = i := UScalar.eq_of_val_eq (je.trans atIndex.symm)
    obtain rfl := Option.some.inj (he.symm.trans atFile)
    simpa using other.symm.trans run
  obtain ⟨occ,slot,said,h⟩ := number_exact run
  have rows : d.entries p.1 = here.occurrences.val := by
    unfold hereOf at atFile
    cases hr : d.names.per_file.val[p.1]? <;> cases hs : d.names.slots.val[p.1]? <;>
      simp [hr,hs] at atFile
    subst here
    simp [entries,hr]
  have found : (d.entries p.1)[(d.place p).2]? = some occ := by rw [rows,← atIndex]; exact h.row
  have eq : (show Std.U32 from o.id).val = id := by
    rcases h.number with ⟨_,_,_,_,yes,_⟩ | ⟨no,local_⟩
    · simp [stored,found,yes] at assigned
    · simpa [stored,found,no,local_] using assigned
  refine ⟨occ,found,?_,?_,slot,⟨here,atFile,?_⟩,?_⟩
  · rw [picked,h.symbol]
    simp
  · unfold nameAt
    change (show Std.U32 from (d.walk.at_ p.1 (d.place p).2).id).val = _
    rw [picked]; exact eq
  · rw [picked]; exact h.place
  · rw [h.stored,← eq]; simp

/-- Successful Names.number stores the rebased word at the corresponding
slot in the current file, including when the shard starts above zero. -/
def Writes (f j id : Nat) : Prop :=
  ∃ here slot, hereOf d.names f = some here ∧ here.first.val ≤ j ∧
    here.slots.val[j - here.first.val]? = some slot ∧
    (slot.2 slot.1).bv = d.base.bv + BitVec.ofNat 32 id

theorem writes {p : Place} (ready : d.Ready p) {id : Nat}
    (assigned : d.stored d.entries p = some id)
    {j : Nat} {occ} (entry : (d.entries p.1)[(d.place p).2]? = some occ) (symbol : occ.sym.val = j)
    (first : ∀ here, hereOf d.names p.1 = some here → here.first.val ≤ j) :
    d.Writes p.1 j id := by
  obtain ⟨o,get,num,_,slot,⟨here,where_,at_⟩,word⟩ := d.numbered ready assigned
  cases Option.some.inj (get.symm.trans entry)
  have le := first here where_
  have eq := num.trans symbol
  refine ⟨here,slot,where_,le,?_,word⟩
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact le.trans_eq eq.symm)] at at_
  rw [← eq]; exact at_

end Region

/-- Regular global definition in the reference table. The raw input
section field must be direct, not SHN_XINDEX. -/
structure Definition (u : BaldStage.Parsed τ) (info : FileInfo) (j : Nat) (s : Relr.Elf.Objects.Symbol) : Prop where
  machine : u.file.e_machine.val = 62
  elf64 : u.file.elf32 = false
  little : u.file.big_endian = false
  row : info.symbols[j]? = some s
  global : s.binding = 1
  positive : 0 < s.sect
  regular : s.sect < 0xff00
  direct : ∀ x, u.file.symbols.val[j]? = some x → x.st_shndx.val ≠ 0xffff

/-- Test the exact section in the walk's COMDAT vector and section headers.
A clear SHF_EXCLUDE bit works for either setting of the file shortcut. -/
structure Survives (inputs : Inputs (σ := ω)) (f : Nat) (s : Relr.Elf.Objects.Symbol) : Prop where
  comdat : (maskOf inputs f).any (·.val.getD s.sect false) = false
  header : ∀ v, inputs.files.val[f]? = some v →
    ∃ h, v.sections.val[s.sect]? = some h ∧ h.sh_flags.val.testBit 31 = false

theorem locate {us : List (BaldStage.Parsed τ)} {inputs : Inputs (σ := ω)} {d : Region ω}
    {u b info f j s p id} (file : us[f]? = some u) (read : BaldStage.Reads u b info)
    (defn : Definition u info j s) (alive : Survives inputs f s)
    (same : ∃ v, inputs.files.val[f]? = some v ∧ Carried v u.file)
    (small : f < 2^32) (here : d.place p ∈ places d.walk inputs.files.val.length)
    (which : p.1 = f) (ready : d.Ready p)
    (row : ∃ occ, (d.entries p.1)[(d.place p).2]? = some occ ∧ occ.sym.val = j)
    (assignment : d.stored d.entries p = some id) :
    Located us inputs d.walk id f j := by
  obtain ⟨occ,there,rfl⟩ := row
  obtain ⟨o,at_,symAt,named,_⟩ := d.numbered ready assignment
  obtain rfl := Option.some.inj (at_.symm.trans there)
  obtain ⟨v,atFile,carry⟩ := same
  obtain ⟨x,get,agrees⟩ := reading read.toReadsTables carry defn.row
  have raw : u.file.symbols.val[o.sym.val]? = some (sym x) := by
    rw [carry.symbols,List.getElem?_map,get]; rfl
  have direct : x.st_shndx.val ≠ 0xffff := defn.direct _ raw
  have ordinary : s.sect = x.st_shndx.val := by
    rcases placed carry get agrees with ⟨e,_⟩ | ⟨_,_,_,bad⟩ | ⟨_,good⟩
    · exact (direct e).elim
    · have := defn.regular
      unfold LinkIndex.inputLargeCommon at bad
      omega
    · exact good
  have pos := defn.positive
  have low := defn.regular
  refine ⟨d.place p,here,which,named,symAt,small,by simpa using o.sym.hBounds,
    u,v,sym x,file,atFile,carry,raw,?_,?_,?_,?_⟩
  · rw [agrees.info]; exact defn.global
  · exact ordinary ▸ pos
  · exact ordinary ▸ low
  · obtain ⟨h,sec,clear⟩ := alive.header v atFile
    have real : sectionOf v o.sym.val = some s.sect := by
      simp [sectionOf,get,show s.sect ≠ 0xffff by omega,← ordinary,Nat.ne_of_gt pos,Nat.not_le_of_gt low]
    simpa [lost,real,sec,clear] using alive.comdat

/-- Even with the same name and ID, an undefined reference row in
the original ELF table cannot be a regular definition at this index.
The strict bounds in Located already rule out the extended index. -/
theorem undefined {us : List (BaldStage.Parsed τ)} {inputs : Inputs (σ := ω)}
    {u b info f j} {s : Relr.Elf.Objects.Symbol}
    (file : us[f]? = some u) (read : BaldStage.Reads u b info)
    (at_ : info.symbols[j]? = some s) (undef : s.sect = 0)
    (on : bald_resolve_walk.Contents) (id : Nat) : ¬Located us inputs on id f j := by
  rintro ⟨_,_,_,_,_,_,_,u',v,y,other,_,same,raw,_,pos,low,_⟩
  cases Option.some.inj (other.symm.trans file)
  obtain ⟨x,get,agree⟩ := reading read.toReadsTables same at_
  rw [same.symbols,List.getElem?_map,get,Option.map_some] at raw
  cases Option.some.inj raw
  change 0 < x.st_shndx.val at pos
  change x.st_shndx.val < 0xff00 at low
  rcases placed same get agree with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,e⟩ <;> omega

#print axioms undefined
#print axioms Region.numbered
#print axioms Region.writes
#print axioms locate
end LinkReference.Equivalence.DriverBindOrigins
