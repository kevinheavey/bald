import DriverGlobalFlagsExtract
import DriverProductionFlags

/-! Interpret the projected operands with the translated reloc types and
functions. DriverProductionFlags is from 7330a74ccc. This identifies the collection
in its Reached.built obligation before borrowing the vector for the scan.

The projection observes normal returns. Vec deref and slice iteration use
the underlying list, enumerate starts at zero, and Vec collection consumes
the mapped stream in order, assuming sufficient allocation. The answer to
swept is unrestricted. prefetch_definition receives only shared references
and an index, returns unit and only issues cache hints (lib.rs:192-208).
We project out these hints on return. No claim of termination or safety of
foreign code, or about the parallel branch. -/
open Aeneas Aeneas.Std Result bald_reloc
namespace LinkReference.Equivalence.DriverGlobalFlagsExtract
open bald_resolve_types (Global Resolution)
open bald_input_types (GlobalId)
open DriverProductionFlags (policy collect emptyExports)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {ρ : Type} [Foreign ρ]

structure Closure (ρ : Type) [Foreign ρ] where
  ahead : Bool
  r : Resolution (σ := ρ)
  files : Slice bald_input_types.ObjectFile
  exports : bald_layout_types.GlobalSet
  p : FlagPolicy (σ := ρ)

inductive Value (ρ : Type) [Foreign ρ] where
  | bit (b : Bool)
  | byte (b : Std.U8)
  | files (fs : Slice (bald_input_types.ObjectFile (σ := ρ)))
  | res (r : Resolution (σ := ρ))
  | exports (s : bald_layout_types.GlobalSet)
  | weak (w : WeakPolicy)
  | flags (p : FlagPolicy (σ := ρ))
  | closure (c : Closure ρ)
  | rows (gs : List Global)
  | iter (gs : List Global)
  | enumerated (xs : List (Global × Nat))
  | mapped (xs : List (Global × Nat)) (c : Closure ρ)
  | collected (xs : List (Global × Nat)) (c : Closure ρ)
  | item (x : Global × Nat)
  | nat (n : Nat)
  | sym (g : Global)
  | id (i : GlobalId)
  | pair (i : GlobalId) (g : Global)
  | unit
  | bad

def field : Value ρ → Nat → Value ρ
  | .closure c, 0 => .bit c.ahead
  | .closure c, 1 => .res c.r
  | .closure c, 2 => .files c.files
  | .closure c, 3 => .exports c.exports
  | .closure c, 4 => .flags c.p
  | .item x, 0 => .nat x.2
  | .item x, 1 => .sym x.1
  | _, _ => .bad

def make : String → List (Value ρ) → Value ρ
  | "bald_reloc::WeakPolicy", [.byte a,.bit b,.bit c] => .weak ⟨a,b,c⟩
  | "bald_reloc::FlagPolicy", [.files fs,.res r,.weak w,.bit b] => .flags ⟨fs,r,w,b⟩
  | "bald_reloc::build_global_flags::{closure}", [.bit b,.res r,.files fs,.exports s,.flags p] =>
    .closure ⟨b,r,fs,s,p⟩
  | "()", [.id i,.sym g] => .pair i g
  | _, _ => .bad

/-- Evaluate the operands in the non-overflowing range established below. -/
def evalTerm (src : String → Value ρ) (out : List (Value ρ)) : Nat → Term → Value ρ
  | 0, _ => .bad
  | _+1, .source s => src s
  | _+1, .out n => out[n]?.getD .bad
  | fuel+1, .field t n => field (evalTerm src out fuel t) n
  | fuel+1, .globals t => match evalTerm src out fuel t with
    | .res r => .rows r.globals.val
    | _ => .bad
  | _+1, .num n => .nat n.toNat
  | fuel+1, .add _ x y => match evalTerm src out fuel x, evalTerm src out fuel y with
    | .nat a,.nat b => .nat (a+b)
    | _,_ => .bad
  | fuel+1, .eq x y => match evalTerm src out fuel x, evalTerm src out fuel y with
    | .nat a,.nat b => .bit (a == b)
    | _,_ => .bad
  | fuel+1, .make s args => make s (args.map (evalTerm src out fuel))

def value (src : String → Value ρ) (out : List (Value ρ)) := evalTerm src out 8

abbrev Bytes := Result (List Std.U8)

def invoke {α : Type} (ahead dead : Bool) (next : Value ρ → Result α) :
    String → List (Value ρ) → Result α
  | "bald_parallel_write::prefetch_ahead", [] => next (.bit ahead)
  | "rayon_core::current_num_threads", [] => next (.nat 1)
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref", [.rows gs] =>
    next (.rows gs)
  | "core::slice::{[T]}::iter", [.rows gs] => next (.iter gs)
  | "core::iter::traits::iterator::Iterator::enumerate", [.iter gs] => next (.enumerated gs.zipIdx)
  | "core::iter::traits::iterator::Iterator::map", [.enumerated xs,.closure c] => next (.mapped xs c)
  | "core::iter::traits::iterator::Iterator::collect", [.mapped xs c] => next (.collected xs c)
  | "bald_reloc::swept", [.res _,.nat _] => next (.bit dead)
  | "bald_reloc::prefetch_definition", [.files _,.rows _,.nat _] => next .unit
  | "bald_input_types::{bald_input_types::GlobalId}::from_usize_unchecked", [.nat n] => do
    if h : n < 2^UScalarTy.Usize.numBits then
      let i ← GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n h)
      next (.id i)
    else fail .panic
  | "bald_layout_types::{bald_layout_types::GlobalSet}::contains", [.exports s,.id i] => do
    let b ← bald_layout_types.GlobalSet.contains s i
    next (.bit b)
  | "bald_reloc::global_flags_of", [.flags p,.pair i g,.bit b] => do
    let b ← global_flags_of p (i,g) b
    next (.byte b)
  | _,_ => fail .panic

def run {α : Type} (src : String → Value ρ) (ahead dead : Bool) (finish : Value ρ → Result α) :
    List Event → List (Value ρ) → Result α
  | [.ret t], out => finish (value src out t)
  | .test t b :: rest, out =>
    match value src out t with
    | .bit a => if a == b then run src ahead dead finish rest out else fail .panic
    | _ => fail .panic
  | .call s args :: rest, out =>
    invoke ahead dead (fun v => run src ahead dead finish rest (out ++ [v])) s
      (args.map (value src out))
  | _,_ => fail .panic

def runRow (code : List Bool → Option (List Event)) (dead : Bool) (c : Closure ρ) (x : Global × Nat) : Result Std.U8 :=
  let src : String → Value ρ
    | "_1" => .closure c
    | "_2.0" => .item x
    | _ => .bad
  run src c.ahead dead (fun | .byte b => ok b | _ => fail .panic)
    ((code (if c.ahead then [true,dead] else [false])).getD []) []

def row (dead : Bool) (c : Closure ρ) (x : Global × Nat) := runRow classify dead c x

def execute (files : Slice bald_input_types.ObjectFile) (r : Resolution (σ := ρ))
    (exports : bald_layout_types.GlobalSet) (weak : Std.U8) (strong : Bool) (opts : Bool × Bool)
    (ahead : Bool) (dead : Nat → Bool) : Bytes :=
  let src : String → Value ρ
    | "_2" => .files files
    | "_3" => .res r
    | "_4" => .exports exports
    | "_5" => .byte weak
    | "_6" => .bit strong
    | "_7.0" => .bit opts.1
    | "_7.1" => .bit opts.2
    | _ => .bad
  run src ahead false (fun
    | .collected xs c => xs.mapM fun x => row (dead (x.2+12)) c x
    | _ => fail .panic) ((build [true]).getD []) []

theorem row_calls (c : Closure ρ) (n : Nat) (g : Global) (dead : Bool) :
    row dead c (g,n) = (do
      if h : n < 2^UScalarTy.Usize.numBits then
        let i ← GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n h)
        let b ← bald_layout_types.GlobalSet.contains c.exports i
        let v ← global_flags_of c.p (i,g) b
        ok v
      else fail .panic) := by
  obtain ⟨mode,_,sweep,hint⟩ := enabled
  obtain ⟨ahead,r,fs,s,p⟩ := c
  cases ahead <;> cases dead <;>
    simp only [row,runRow,Bool.false_eq_true,ite_false,ite_true,disabled,sweep,hint] <;>
    with_unfolding_all rfl

theorem ordered (files : Slice bald_input_types.ObjectFile) (r : Resolution (σ := ρ))
    (s : bald_layout_types.GlobalSet) (weak : Std.U8) (strong : Bool) (opts : Bool × Bool)
    (ahead : Bool) (dead : Nat → Bool) :
    execute files r s weak strong opts ahead dead =
      r.globals.val.zipIdx.mapM fun x => row (dead (x.2+12))
        ⟨ahead,r,files,s,⟨files,r,⟨weak,strong,opts.1⟩,opts.2⟩⟩ x := by
  unfold execute
  rw [serial]
  with_unfolding_all rfl

theorem mapped (c : Closure ρ) (empty : c.exports = emptyExports) (dead : Nat → Bool)
    (n : Nat) (gs : List Global) :
    ((gs.zipIdx n).mapM fun x => row (dead (x.2+12)) c x) = collect c.p n gs := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih =>
    rw [List.zipIdx_cons,List.mapM_cons,row_calls,collect]
    split
    · simp only [empty,ih,bind_tc_eq,Std.bind_assoc,bind_ok,pure_tc_eq]
    · simp

/-- Exact projected interface for DriverProductionFlags.Reached.built.
Equality in Result also preserves failures of translated row calls. -/
theorem built (files : Slice bald_input_types.ObjectFile) (r : Resolution (σ := ρ))
    (publishWeak ahead : Bool) (dead : Nat → Bool) :
    execute files r emptyExports 0#u8 false (!publishWeak,true) ahead dead =
      collect (policy files r publishWeak) 0 r.globals.val := by
  rw [ordered]
  exact mapped _ rfl _ _ _

/-- Size obligations of the projection, including the second addition
inside prefetch_definition. No truncation of an enumerated ID is allowed. -/
def Fits (len : Nat) : Prop :=
  len ≤ 2^32 ∧ len + 24 ≤ 2^UScalarTy.Usize.numBits

theorem x86 (wide : System.Platform.numBits = 64) {len : Nat} (ids : len ≤ 2^32) :
    Fits len := by
  refine ⟨ids,?_⟩
  change len + 24 ≤ 2^System.Platform.numBits
  rw [wide]
  omega

def SafeSlot (n : Nat) : Prop :=
  (∀ d ≤ 24, n+d < 2^UScalarTy.Usize.numBits ∧
    (n+d) % 2^UScalarTy.Usize.numBits = n+d) ∧
  ∃ (h : n < 2^UScalarTy.Usize.numBits) (i : GlobalId),
    GlobalId.from_usize_unchecked (Std.Usize.ofNatCore n h) = ok i ∧ i.val = n

theorem slot {len n : Nat} (size : Fits len) (atSlot : n < len) : SafeSlot n := by
  obtain ⟨ids,room⟩ := size
  constructor
  · intro d hd
    have fits : n+d < 2^UScalarTy.Usize.numBits := by omega
    exact ⟨fits,Nat.mod_eq_of_lt fits⟩
  have h : n < 2^UScalarTy.Usize.numBits := by omega
  have small : Std.Usize.ofNatCore n h ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
    rw [UScalar.le_equiv,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
    simp [U32.rMax]
    omega
  refine ⟨h,UScalar.cast .U32 (Std.Usize.ofNatCore n h),?_,?_⟩
  · have check := Straight.holds _ small
    clear small
    simp only [GlobalId.from_usize_unchecked,lift,bind_ok, *]
  · rw [UScalar.cast_val_eq,Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (show n < 2^32 by omega)

/-- No hypothesis about the bytes or a successful collection. The column
of scan bytes can be substituted for fs when joining Reached.built. -/
theorem serial_built (files : Slice bald_input_types.ObjectFile) (r : Resolution (σ := ρ))
    (publishWeak ahead : Bool) (dead : Nat → Bool) (size : Fits r.globals.val.length)
    (fs : List Std.U8) :
    (∀ n < r.globals.val.length, SafeSlot n) ∧
    (execute files r emptyExports 0#u8 false (!publishWeak,true) ahead dead = ok fs ↔
      collect (policy files r publishWeak) 0 r.globals.val = ok fs) :=
  ⟨fun _ h => slot size h,by rw [built]⟩

#print axioms row_calls
#print axioms ordered
#print axioms mapped
#print axioms built
#print axioms x86
#print axioms slot
#print axioms serial_built
end LinkReference.Equivalence.DriverGlobalFlagsExtract
