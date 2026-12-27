import Control_bald_output_content
import Control_bald_output_synthetic

/-! The normal ULLBC path of ContentLayout::from_layout, and the two
call sites when reached. Unrelated relocation and IPLT computations
are framed. We check the named aggregate fields as well as their order. -/
namespace DriverNoteCopy.Control
open Aeneas.Control Aeneas.Control.Data Control_bald_output_content Control_bald_output_synthetic
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private def asRef (dst arg : String) : Write :=
  ⟨dst,.call "core::option::{core::option::Option<T>}::as_ref" [.move arg .other]⟩

private def readField (field ptr dst : String) : List Write :=
  [⟨ptr,.other ("&(*_17)." ++ field)⟩,asRef dst ptr]

private def note (dst arg : String) (f : Arg) : Write :=
  ⟨dst,.call "bald_output_content::note" [.move arg .other,f]⟩

private def vec (dst arg : String) : Write :=
  ⟨dst,.call "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
    [.move arg .other]⟩

def operands : List Write :=
  [⟨"_17",.other "&(*_1).metadata"⟩,
   ⟨"_28",.other "&(*_1).sections.linker_contents"⟩,⟨"_27",.other "&(*_28)"⟩,vec "_26" "_27",
   ⟨"_25",.other "&(*_26) with_metadata(read _26.metadata)"⟩,
   ⟨"_42",.use (.copy "(*_1).target.lld" .bool)⟩,⟨"_43",.use (.copy "(*_1).target.arch" .other)⟩,
   ⟨"_47",.other "&(*_1).sections.outsecs"⟩,⟨"_46",.other "&(*_47)"⟩,vec "_45" "_46",
   ⟨"_44",.other "&(*_45) with_metadata(read _45.metadata)"⟩] ++
  readField "gnu_property" "_50" "_49" ++
  [note "_48" "_49" (.constant "const alloc::vec::{alloc::vec::Vec<T>}::as_slice<'646, bald_layout_records::GnuProperty, alloc::alloc::Global>")] ++
  readField "riscv_attributes" "_53" "_52" ++
  [note "_51" "_52" (.constant "const alloc::vec::{alloc::vec::Vec<T>}::as_slice<'671, u8, alloc::alloc::Global>")] ++
  readField "package" "_56" "_55" ++
  [note "_54" "_55" (.constant "const alloc::vec::{alloc::vec::Vec<T>}::as_slice<'687, u8, alloc::alloc::Global>")] ++
  readField "memtag" "_59" "_58" ++
  [⟨"_60",.construct "bald_output_content::{bald_output_content::ContentLayout<'a, 'link>}::from_layout::{closure#3}<'692, '693, '694>" none []⟩,
   note "_57" "_58" (.move "_60" .other)] ++
  readField "build_id" "_63" "_62" ++
  [⟨"_64",.construct "bald_output_content::{bald_output_content::ContentLayout<'a, 'link>}::from_layout::{closure#4}<'742, '743, '744>" none []⟩,
   note "_61" "_62" (.move "_64" .other),
   ⟨"_41",.construct "bald_output_notes::NoteLayout<'788>" none
     (.move "_42" .bool :: ["_44","_48","_51","_54","_57","_61","_43"].map (.move · .other))⟩,
   ⟨"_0",.construct "bald_output_content::ContentLayout<'a, 'link>" none
     (["_18","_19","_21","_23","_33","_35","_36","_41","_65","_67","_25","_29","_71"].map (.move · .other))⟩]

def path (p : Program) (t : Table) : Option (List Write) := do
  let rows ← (List.range 22).mapM fun i => do
    let b ← p[i]?.join
    guard (b.exit = if i = 21 then .ret else .jump (i+1))
    t.row? i
  return rows.flatten.filter fun w => (operands.map Write.place).contains w.place

/-- Follow an aggregate operand back through note and as_ref to its
borrowed metadata field. The caller supplies the two consecutive blocks
containing that pair of calls. Unknown or ambiguous definitions fail. -/
def origin (t : Table) (i pc : Nat) : Option String := do
  let .construct _ none args ← Data.at? t 19 "_41" | none
  let .move dst .other ← args[i]? | none
  let .call "bald_output_content::note" [.move x .other,_] ← Data.at? t (pc+1) dst | none
  let .call "core::option::{core::option::Option<T>}::as_ref" [.move y .other] ←
    Data.at? t pc x | none
  let .other src ← Data.at? t pc y | none
  return src

theorem sources :
    origin data_fn_project 2 9 = some "&(*_17).gnu_property" ∧
    origin data_fn_project 3 11 = some "&(*_17).riscv_attributes" ∧
    origin data_fn_project 4 13 = some "&(*_17).package" ∧
    origin data_fn_project 5 15 = some "&(*_17).memtag" ∧
    origin data_fn_project 6 17 = some "&(*_17).build_id" := by decide +kernel

theorem projection : path fn_project data_fn_project = some operands := by decide +kernel

theorem wrongField :
    path fn_project (data_fn_project.withRow 17 (readField "package" "_63" "_62")) ≠
      some operands := by decide +kernel

theorem labels :
    ((fn_project[19]?.join).bind fun b => b.ops.head?) =
      some (.assign "_41" "bald_output_notes::NoteLayout { lld: move _42, outsecs: move _44, gnu_property: move _48, riscv_attributes: move _51, package: move _54, memtag: move _57, build_id: move _61, arch: move _43 }") ∧
    ((fn_project[21]?.join).bind fun b => b.ops.getLast?) =
      some (.assign "_0" "bald_output_content::ContentLayout { relocation: move _18, merge: move _19, merge_writes: move _21, image: move _23, stubs: move _33, got_sec: move _35, iplt: move _36, notes: move _41, sframe: move _65, script_writes: move _67, linker_contents: move _25, placement_candidates: move _29, diagnostics: move _71 }") := by
  decide +kernel

def call : List Write :=
  [⟨"_151",.other "&(*_1)"⟩,⟨"_152",.other "&two-phase-mut (*_3)"⟩,
   ⟨"_153",.other "&(*_5) with_metadata(read _5.metadata)"⟩,
   ⟨"_154",.other "&(*(*_96).relocation.6) with_metadata(read (*_96).relocation.6.metadata)"⟩,
   ⟨"_155",.use (.copy "(*_96).iplt" .other)⟩,⟨"_156",.use (.copy "(*_96).stubs" .other)⟩,
   ⟨"_157",.use (.copy "(*_96).notes" .other)⟩,
   ⟨"_158",.other "&(*(*_96).linker_contents) with_metadata(read (*_96).linker_contents.metadata)"⟩,
   ⟨"_150",.call "bald_output_synthetic::write"
     (["_151","_152","_153","_154","_155","_156","_157","_158"].map (.move · .other))⟩]

def forward (dst out l own : String) : List Write :=
  [⟨out,.other "&two-phase-mut (*_2)"⟩,⟨l,.use (.copy "_7" .other)⟩,
   ⟨own,.other "&(*_8) with_metadata(read _8.metadata)"⟩,
   ⟨dst,.call "bald_output_notes::write_notes" [.move out .other,.move l .other,.move own .other]⟩]

def Handoff : Prop :=
  ((data_fn_caller.row? 75).bind List.head?) = some ⟨"_96",.other "&_4.inputs.layout"⟩ ∧
  data_fn_caller.row? 115 = some call ∧
  (data_fn_synthetic.row? 60 = some (forward "_105" "_106" "_107" "_108") ∨
   data_fn_synthetic.row? 60 = some (forward "_104" "_105" "_106" "_107"))

theorem handoff : Handoff := by unfold Handoff; decide +kernel

#print axioms sources
#print axioms projection
#print axioms labels
#print axioms handoff
#print axioms wrongField
end DriverNoteCopy.Control
