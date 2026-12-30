import ParallelNames

/-! An example, so that the assumptions can hold together: two symbols `ab@c` of a world in which every symbol has this name. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_info
open bald_layout_types (DynStringOffset)
open bald_input_types (GlobalId)
open PartialLoop (Gives)
open SymbolNames (at_ closed)
open ParallelNames (many_named)
namespace NamesWitness
set_option maxRecDepth 8192

inductive World : Type

instance kinds : Foreign World := by constructor <;> exact Unit

def bytes (l : List Std.U8) (h : l.length ≤ 4) : Slice Std.U8 := .from l (by scalar_tac)
def spelled : Slice Std.U8 := bytes [97#u8,98#u8,64#u8,99#u8] (by simp)
def label : Slice Std.U8 := bytes [97#u8,98#u8] (by simp)

instance : Calls World := by
  constructor
  all_goals first
    | exact fun _ => ok spelled
    | exact fun _ _ => ok (7#u32,8#u32)
    | exact fun _ it _ => ok (none,it,fun it => it)
    | (intros; exact ok ⟨[]⟩)

def global : bald_resolve_types.Global (σ := World) := by
  repeat' first
    | exact false | exact (0#u8) | exact (0#u32) | exact () | exact .WeakUndef | constructor!
def globals : Slice (bald_resolve_types.Global (σ := World)) := .from [global,global] (by simp; scalar_tac)
def old : dynsym.BuiltSymbols where
  dynsyms := .from [] (by simp)
  hashes := none
  map := .Sparse ⟨[]⟩
  dynstr := .from [0#u8] (by simp; scalar_tac)
  name_offsets := .from [] (by simp)
  canonical_dynsyms := 0#u32
  unhashed_exports := 0#usize
def order : Slice GlobalId := .from [1#u32,0#u32] (by simp; scalar_tac)
def names : Slice (Slice Std.U8) := .from [label,label] (by simp; scalar_tac)

-- Bald's code gives the two names, their places and their hashes.
#guard (match (dynsym.name_in_parallel (σ := World) () old names order .Both).match with
  | .ok r => some (r.dynstr.val.map UScalar.val,r.name_offsets.val.map at_,r.hashes.map fun h => h.val.map fun h => (h.elf.val,h.gnu.val))
  | _ => none) = some ([0,97,98,0,97,98,0],[1,4],some [(7,8),(7,8)])

/-- `names` has the names of the symbols in `order`. -/
theorem given (i : Nat) (g : GlobalId) (n : Slice Std.U8) (at_g : order.val[i]? = some g) (at_n : names.val[i]? = some n) :
    SymbolNames.Base (σ := World) globals g n.val := by
  have g_ : globals.val[UScalar.val (ty := .U32) g]? = some global := by
    match i, at_g with
    | 0, h => obtain rfl : 1#u32 = g := by simpa [order] using h
              simp [globals]
    | 1, h => obtain rfl : 0#u32 = g := by simpa [order] using h
              simp [globals]
  have n_ : n = label := by
    match i, at_n with
    | 0, h => simpa [names] using h.symm
    | 1, h => simpa [names] using h.symm
  subst n_
  exact ⟨global,spelled,g_,rfl,by simp [label,spelled,bytes]⟩

theorem two_named (par : bald_par.Par) : Gives (dynsym.name_in_parallel (σ := World) par old names order .Both) fun now => now.dynstr.val = [0#u8,97#u8,98#u8,0#u8,97#u8,98#u8,0#u8] := by
  refine Gives.imp (many_named par old globals names order .Both (by simp [order]) (by simp [order,names]) given) fun now ⟨h,_,is,_⟩ => ?_
  rw [is.table_]; simp [old,names,label,bytes,closed]

#print axioms two_named
end NamesWitness
