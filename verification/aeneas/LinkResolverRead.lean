import LinkResolverPlacement

/-! Select the value source named by the last compiled assignment.
For ordinary static definitions the direct route uses resolve_fast
with the caller's index, previous value and global name. The other
route uses section_sym_value after real-section lookup. -/
open Aeneas Aeneas.Std Result GlobalEffects
open LinkObjects LinkPlan
namespace LinkReference.Resolver
open GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev Pair := Std.U64 × Std.U64

def store (word size : Std.U64) : Result Pair := do
  let assigned ← CommonPack.bald_input_types.SymbolValue.impl.resolved word
  ok (assigned,size)

theorem store_ok (word size : Std.U64) : store word size = ok (word,size) := by
  rw [store,CommonPack.bald_input_types.SymbolValue.impl.resolved,bind_ok]

def read (c : Call) (old size : Std.U64) (supply : Word → Result Pair) : Result Pair :=
  match c.resolve.status with
  | .ok =>
    match c.resolve.slot with
    | .previous => do
      let assigned ← _root_.Slots.bald_input_types.SymbolValue.impl.resolved_value old
      ok (assigned,size)
    | .zero => ok (_root_.Slots.bald_input_types.SymbolValue.impl.ZERO,size)
    | w => supply w
  | _ => fail .panic

def slow (map : Native.SectionMap) (l : Layout) (x : Winning.Row) (s : Binding.Sym) : Result Pair := do
  let word ← sectionValue map l x
  store word s.size

def fromSection (mode : Mode) (map : Native.SectionMap) (l : Layout) (x : Winning.Row) (s : Binding.Sym)
    (key : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (v : View) : Result Pair :=
  read (v.call mode) old s.size fun
    | .section =>
      let general := slow map l x s
      match mode with
      | .general => general
      | .fast b => if v.direct mode then viaFastAt map b l x key index old else general
    | _ => fail .panic

def lookup (mode : Mode) (map : Native.SectionMap) (l : Layout) (x : Winning.Row) (s : Binding.Sym)
    (key : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool) : Result Pair := do
  let v ← observe map l x s emit
  fromSection mode map l x s key index old v

variable {map : Native.SectionMap} {l : Layout} {x : Winning.Row}
    {s : Binding.Sym} {input : Binding.Bytes} {sec : Nat}

/-- Any usable global spelling works. Only that slice is borrowed
when constructing the direct fast output record. -/
theorem ordinaryRead (mode : Mode) (key : Binding.Bytes) (index : Std.Usize) (old : Std.U64) (emit : Bool)
    (valid : map.Valid l) (h : Input x s input) (len : key.val.length < 2^32) (ord : Ordinary l x s sec) :
    ∃ y, lookup mode map l x s key index old emit = ok (y,s.size) ∧
      y.val = base l x sec + s.value.val := by
  obtain ⟨v,obs,usable,number⟩ := ordinary emit valid h ord
  have eq := View.resolves mode (.inl usable)
  obtain ⟨y,value,addr⟩ := sectionValue_ok valid h ord
  rw [lookup,obs,bind_ok,fromSection,read,eq]
  cases mode with
  | general =>
    refine ⟨y,?_,addr⟩
    change (slow map l x s) = _
    rw [slow,value,bind_ok,store_ok]
  | fast b =>
    change ∃ u, (if v.direct (.fast b) then viaFastAt map b l x key index old
      else slow map l x s) = ok (u,s.size) ∧ _
    rw [View.fast_iff b usable,number]
    split
    · rename_i short
      have inside := of_decide_eq_true short
      obtain ⟨_,_,tag⟩ := ord.field.physical ord.positive (Nat.lt_trans ord.slot ord.inside)
      have direct : s.shndx.val = sec := by omega
      subst sec
      exact fastPathAt b index old valid h ord inside len
    · refine ⟨y,?_,addr⟩
      rw [slow,value,bind_ok,store_ok]

theorem absoluteRead (mode : Mode) (key : Binding.Bytes) (index : Std.Usize) (old : Std.U64)
    (emit : Bool) (map : Native.SectionMap) (l : Layout) (h : Input x s input) (abs : s.shndx.val = shnAbs) :
    lookup mode map l x s key index old emit = ok (s.value,s.size) := by
  obtain ⟨⟨v,obs,usable⟩,value⟩ := absolute emit map l h abs
  have eq := View.resolves mode (.inr usable)
  rw [lookup,obs,bind_ok,fromSection,read,eq]
  have regular : (slow map l x s) = ok (s.value,s.size) := by
    rw [slow,value,bind_ok,store_ok]
  cases mode with
  | general => exact regular
  | fast b =>
    change (if v.direct (.fast b) then viaFastAt map b l x key index old
      else slow map l x s) = _
    rw [View.absolute_slow _ usable]
    exact regular

end LinkReference.Resolver
