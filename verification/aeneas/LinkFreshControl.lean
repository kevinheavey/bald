import Control_bald_output_apply_x86_64
import LinkLayoutCore

/-! Follow the full linker's typed ULLBC writes and normal branches up to
the returned static store. The functional translation supplies the numeric
semantics of the bounds, range and write primitives. -/
namespace LinkReference.Fresh.Control
open Aeneas.Control Aeneas.Control.Data
open Control_bald_output_apply_x86_64 LinkLayout
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Body where
  program : Program
  data : Table

def caller : Body := ⟨fn_applyX86,data_fn_applyX86⟩
def basic : Body := ⟨fn_applyBasic,data_fn_applyBasic⟩

def sizeLookup : Body := ⟨fn_getSize,data_fn_getSize⟩
def narrowSize : Body := ⟨fn_size32,data_fn_size32⟩
def wideSize : Body := ⟨fn_size64,data_fn_size64⟩

def block (f : Body) (i : Nat) : Option Block := f.program[i]?.join

private def destination := "&two-phase-mut (*_1) with_metadata(read _1.metadata)"

/-- Check that the Ok flag produced by basic::apply is threaded through
the caller's Try::branch and returned. No subsequent store is allowed. -/
private def forwards (f : Body) (pc : Nat) (result : String) : Option Unit := do
  let .jump q := (← block f pc).exit | none
  let [⟨branch,.call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
     [.move actual .other]⟩] ← f.data.row? q | none
  guard (result == actual)
  let .jump test := (← block f q).exit | none
  let .switch (.variant v) arms _ := (← block f test).exit | none
  guard (v == branch && (← f.data.row? test).isEmpty)
  let get ← arms.lookup "core::ops::control_flow::ControlFlow::Continue"
  let [⟨tmp,.use (.copy val .bool)⟩,⟨dst,.use (.copy src .bool)⟩] ← f.data.row? get | none
  guard (tmp == src && val ==
    "(" ++ branch ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0")
  let .jump pass := (← block f get).exit | none
  guard (← f.data.row? pass).isEmpty
  let .jump finish := (← block f pass).exit | none
  let [⟨last,.use (.copy flag .bool)⟩,⟨"_0",.construct "core::result::Result<bool, anyhow::Error>"
    (some 0) [.move arg .bool]⟩] ← f.data.row? finish | none
  guard (dst == flag && last == arg)
  let .jump ret := (← block f finish).exit | none
  guard ((← f.data.row? ret).isEmpty && (← block f ret).exit == .ret)

/-- Follow field_fits returning true. Obtain the enum constructor from
the caller's actual rtype arm, then look it up in the callee's switch. -/
def dispatch (f g : Body) (rtype : String) : Option Nat := do
  let [⟨dst, .other "&(*_1) with_metadata(read _1.metadata)"⟩,
       ⟨i,.use (.copy "_2.off" .usize)⟩,⟨ty,.use (.copy "_2.rtype" .u32)⟩,
       ⟨test,.call "bald_output_apply_util::field_fits" args⟩] ← f.data.row? 0 | none
  guard (args == [.move dst .other,.move i .usize,.move ty .u32])
  let .jump q := (← block f 0).exit | none
  let .switch (.value v) cs _ := (← block f q).exit | none
  guard (v == "move " ++ test && (← f.data.row? q).isEmpty)
  let next ← cs.lookup "true"
  let .switch (.value "copy _2.rtype") arms _ := (← block f next).exit | none
  guard (← f.data.row? next).isEmpty
  let pc ← arms.lookup rtype
  let [⟨d,.other receiver⟩,⟨x,.use (.copy "_2" .other)⟩,
       ⟨k,.construct "bald_output_apply_x86_64::basic::Kind" (some _) []⟩,
       ⟨ret,.call "bald_output_apply_x86_64::basic::apply" vs⟩] ← f.data.row? pc | none
  guard (receiver == destination && vs == [.move d .other,.move x .other,.move k .other])
  let [_,_,.assign p tag,_] := (← block f pc).ops | none
  guard (p == k)
  forwards f pc ret
  let .switch (.variant "_3") branches _ := (← block g 0).exit | none
  let (_,start) ← branches.find? fun (label,_) => tag == label ++ " {  }"
  return start

/-- Flatten only straight-line code that returns normally. -/
private def straight (f : Body) : Nat → Nat → Option (List Write)
  | 0,_ => none
  | fuel+1,pc => do
    let row ← f.data.row? pc
    match (← block f pc).exit with
    | .ret => return row
    | .jump q => return row ++ (← straight f fuel q)
    | _ => none

/-- Trace the section, file and symbol index into size_in_place. The
lookup itself is the boundary with the caller's size table. -/
def lookupArgs (f : Body) : Option Unit := do
  let [⟨sec,.use (.copy "(*_1.job).section" .other)⟩,
       ⟨idx,.call "bald_input_types::{bald_input_types::InputSectionId}::section" a⟩,
       ⟨src,.use (.copy "(*_1.job).section" .other)⟩,
       ⟨file,.call "bald_input_types::{bald_input_types::InputSectionId}::file" b⟩,
       ⟨sym,.use (.copy "_1.sym_idx" .usize)⟩,
       ⟨id,.call "bald_input_types::{bald_input_types::SymbolId}::from_usize_unchecked" c⟩,
       ⟨key,.call "bald_input_types::{bald_input_types::InputSymbolId}::new" d⟩,
       ⟨layout,.other "&(*_1.layout)"⟩,⟨obj,.other "&(*_1.obj)"⟩,⟨res,.other "&(*_1.resolution)"⟩,
       ⟨i,.use (.copy ix .other)⟩,⟨k,.use (.copy ref .other)⟩,
       ⟨"_0",.call "bald_output_apply_types::{bald_output_apply_types::RelocationLayout<'a, 'link>}::size_in_place" args⟩]
    ← straight f 8 0 | none
  guard (a == [.move sec .other] && b == [.move src .other] && c == [.move sym .usize])
  guard (d == [.move file .other,.move id .other] && ix == idx && ref == key)
  guard (args == [.move layout .other,.move obj .other,.move res .other,.move i .other,.move k .other])

/-- The two closures passed to map_or cast and add in different orders. -/
def addSize (f : Body) (wide : Bool) : Option Unit := do
  let ⟨x,.use (.move "_2.0" .u64)⟩ :: ⟨y,.use (.copy fromX .u64)⟩ :: rest ← straight f 3 0 | none
  guard (x == fromX)
  if wide then
    let [⟨a,.use (.copy "(*_1._0)" .i64)⟩,
      ⟨"_0",.call "core::num::{u64}::wrapping_add_signed" args⟩] := rest | none
    guard (args == [.move y .u64,.move a .i64])
  else
    let [⟨z,.cast .i64 (.move fromY .u64)⟩,⟨a,.use (.copy "(*_1._0)" .i64)⟩,
      ⟨"_0",.call "core::num::{i64}::wrapping_add" args⟩] := rest | none
    guard (fromY == y && args == [.move z .i64,.move a .i64])

inductive Store where
  | abs64 | pc64 | unsigned | signed | pc32 | size32 | size64
  deriving Repr, DecidableEq

/- The two absolute paths choose the normal word. The successful
PC path has no shared output, dynamic layout, PLT address or veneer
routes. Indexing the globals table is assumed to succeed. The zero
and nonzero cases follow different branches before they converge. -/
private inductive V where
  | symbol | addend | place | offset | input | layout | noDynamic | aux
  | job | obj | resolution | symIdx | globals | file | section | fileIdx | first | outsecs | row
  | whole | size | lld | zero64 | closure32 | closure64 | sum32 | sum64 | sizeBits
  | zero | maximum | plus | relative | unsignedSum | unsignedPc | low
  | destination | checked | pc | pcBits | flag (b : Bool)
  | sizeCheck | sizeRange | range (signed : Bool) | put (v : Store) | done
  deriving Repr, DecidableEq

private abbrev Env := List (String × V)
private def initial : Env :=
  [("_2",.whole),("_2.symbol",.symbol),("_2.addend",.addend),("_2.place",.place),
   ("_2.off",.offset),("_2.rtype",.input),("_2.layout",.layout),
   ("_2.shared_dyn",.noDynamic),("_2.branch_routes",.noDynamic),
   ("_2.job",.job),("_2.obj",.obj),("_2.resolution",.resolution),("_2.sym_idx",.symIdx),
   ("(*_4).section",.section),("(*_5).first_global",.first)]

private def arg (e : Env) (a : Arg) : Option V := do
  match a with
  | .copy p _ | .move p _ =>
    if p == "(*_7).shared" || p == "(*_7).lld" then
      guard (e.lookup "_7" == some .layout)
      return if p == "(*_7).lld" then .lld else .flag false
    e.lookup p
  | .int .i64 0 => return .zero
  | .int .u64 0 => return .zero64
  | _ => none

private def invoke (f : String) (xs : List V) : Option V :=
  match f,xs with
  | "bald_output_apply_x86_64::basic::size", [.whole] => do
    lookupArgs sizeLookup
    return .size
  | "core::option::{core::option::Option<T>}::map_or", [.size,.zero,.closure32] => some .sum32
  | "core::option::{core::option::Option<T>}::map_or", [.size,.zero64,.closure64] => some .sum64
  | "bald_output_apply_util::check_word32", [.sum32,.lld] => some .sizeCheck
  | "core::result::{core::result::Result<T, E>}::is_err", [.sizeCheck] => some .sizeRange
  | "bald_output_apply_util::write64_at_off", [.destination,.offset,.sum64] => some (.put .size64)
  | "core::num::{i64}::wrapping_add", [.symbol,.addend] => some .plus
  | "core::num::{i64}::wrapping_sub", [.plus,.place] => some .relative
  | "bald_output_apply_util::check_i32", [.plus] => some .checked
  | "core::result::{core::result::Result<T, E>}::is_err", [.checked] => some (.range true)
  | "bald_output_apply_util::pc32_value", [.symbol,.addend,.place] => some .pc
  | "bald_output_apply_util::write32_at_off", [.destination,.offset,.pcBits] => some (.put .pc32)
  | "bald_output_apply_util::write64_at_off", [.destination,.offset,.unsignedSum] => some (.put .abs64)
  | "bald_output_apply_util::write64_at_off", [.destination,.offset,.unsignedPc] => some (.put .pc64)
  | "bald_output_apply_x86_64::preemptible_plt_target",
      [.symbol,.symIdx,.first,.row,.noDynamic,.outsecs] => some .symbol
  | "bald_output_apply_routing::plt_address", [.obj,.resolution,.layout,.job,.symIdx] => some .noDynamic
  | "core::option::{core::option::Option<T>}::unwrap_or", [.noDynamic,.symbol] => some .symbol
  | "bald_input_types::{bald_input_types::InputSectionId}::file", [.section] => some .file
  | "bald_input_types::{bald_input_types::FileId}::index", [.file] => some .fileIdx
  | "alloc::vec::{impl core::ops::index::Index<I, Clause0_Output> for alloc::vec::Vec<T>}::index",
      [.globals,.fileIdx] => some .row
  | "bald_output_apply_types::{bald_output_apply_types::RelocationLayout<'a, 'link>}::applied_symbolic_word",
      [.layout,.obj,.resolution,.job,.symIdx]
  | "bald_output_apply_types::{bald_output_apply_types::RelocationLayout<'a, 'link>}::symbolic_rela_word",
      [.layout,.obj,.resolution,.job,.symIdx] => some (.flag false)
  | _,_ => none

private structure State where
  env : Env := initial
  isZero : Bool
  guard32 : Option Bool := none
  sizeChecked : Bool := false
  store : Option Store := none

private def rhs (s : State) (plt : Bool) (r : Rhs) : Option V := do
  let e := s.env
  match r with
  | .use a => arg e a
  | .other t =>
    if t == destination then return .destination
    if t.startsWith "&_" then e.lookup (t.drop 1).toString
    else
      match t with
      | "&(*_4)" => e.lookup "_4"
      | "&(*_5)" => e.lookup "_5"
      | "&(*_6)" => e.lookup "_6"
      | "&(*_7)" => e.lookup "_7"
      | "&(*_6).file_globals" =>
        guard (e.lookup "_6" == some .resolution)
        return .globals
      | "&(*(*_170)) with_metadata(read (*_170).metadata)" => e.lookup "_170"
      | "&(*(*_7).outsecs) with_metadata(read (*_7).outsecs.metadata)" =>
        guard (e.lookup "_7" == some .layout)
        return .outsecs
      | _ => none
  | .cast .u64 (.read "core::num::{u32}::MAX" .u32) => return .maximum
  | .cast .u64 a =>
    match ← arg e a with
    | .plus => return .unsignedSum
    | .relative => return .unsignedPc
    | _ => none
  | .cast .u32 a =>
    match ← arg e a with
    | .plus => return .low
    | .sum32 => return .sizeBits
    | _ => none
  | .binary .gt a b =>
    guard ((← arg e a) == .unsignedSum && (← arg e b) == .maximum)
    return .range false
  | .binary .eq a (.read "bald_elf_types::R_X86_64_PLT32" .u32) =>
    guard ((← arg e a) == .input)
    return .flag plt
  | .binary .eq a b =>
    guard ((← arg e a) == .symbol && (← arg e b) == .zero)
    return .flag s.isZero
  | .call f args =>
    let vs ← args.mapM (arg e)
    if f == "bald_output_apply_util::write32_at_off" && vs == [.destination,.offset,.low] then
      return .put (if ← s.guard32 then .signed else .unsigned)
    if f == "bald_output_apply_util::write32_at_off" && vs == [.destination,.offset,.sizeBits] then
      guard s.sizeChecked
      return .put .size32
    invoke f vs
  | .construct name none [capture] =>
    guard ((← arg e capture) == .addend)
    if name.startsWith "bald_output_apply_x86_64::basic::apply::{closure#3}<" then
      addSize narrowSize false
      return .closure32
    guard (name.startsWith "bald_output_apply_x86_64::basic::apply::{closure#4}<")
    addSize wideSize true
    return .closure64
  | .construct "()" none [] => return .aux
  | .construct "core::result::Result<bool, anyhow::Error>" (some 0) [.bool false] => return .done
  | _ => none

private def applyWrite (plt : Bool) (s : State) (w : Write) : Option State := do
  let x ← rhs s plt w.value
  let t := { s with env := (w.place,x) :: s.env }
  if let .put what := x then
    guard s.store.isNone
    return {t with store := some what}
  return t

private def next (s : State) : Exit → Option (State × Nat)
  | .jump pc => some (s,pc)
  | .switch (.value v) arms _ => do
    guard (v.startsWith "move ")
    match ← s.env.lookup (v.drop 5).toString with
    | .lld => return (s,← arms.lookup "false")
    | .flag x => return (s,← arms.lookup (if x then "true" else "false"))
    | .sizeRange => return ({s with sizeChecked := true},← arms.lookup "false")
    | .range signed =>
      guard s.guard32.isNone
      return ({s with guard32 := some signed},← arms.lookup "false")
    | _ => none
  | .switch (.variant v) arms fallback => do
    match ← s.env.lookup v with
    | .noDynamic =>
      guard ((arms.lookup "core::option::Option::None").isNone)
      return (s,← fallback)
    | .pc =>
      let p := "(" ++ v ++ " as variant core::result::Result::Ok)._0"
      return ({s with env := (p,.pcBits) :: s.env},← arms.lookup "core::result::Result::Ok")
    | _ => none
  | _ => none

private def walk (g : Body) (plt : Bool) : Nat → Nat → State → Option Store
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let b ← block g pc
    let t ← (← g.data.row? pc).foldlM (applyWrite plt) s
    if b.exit == .ret then
      guard (t.env.lookup "_0" == some .done)
      t.store
    else
      let (u,pc') ← next t b.exit
      walk g plt fuel pc' u

def recover (f g : Body) (n : Nat) (isZero : Bool) : Option Store := do
  let pc ← dispatch f g (toString n ++ "u32")
  let plt := n == 4
  let s ← (← g.data.row? 0).foldlM (applyWrite plt) {isZero}
  walk g plt 32 pc s

def route : Kind → Nat
  | .abs64 => 1
  | .pc32 => 2
  | .plt32 => 4
  | .abs32 => 10
  | .signed32 => 11
  | .pc64 => 24
  | .size32 => 32
  | .size64 => 33
  | .literal => 0

def expected : Kind → Option Store
  | .abs64 => some .abs64
  | .pc32 | .plt32 => some .pc32
  | .abs32 => some .unsigned
  | .signed32 => some .signed
  | .pc64 => some .pc64
  | .size32 => some .size32
  | .size64 => some .size64
  | .literal => none

theorem paths (k : Kind) (isZero : Bool) (ordinary : k ≠ .literal) :
    recover caller basic (route k) isZero = expected k := by
  cases k <;> try contradiction
  all_goals cases isZero <;> decide +kernel

end LinkReference.Fresh.Control
#print axioms LinkReference.Fresh.Control.paths
