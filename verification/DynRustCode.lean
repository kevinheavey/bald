import DynRust

/-! Reviewed straight-line operations. The checker reads compiler output
itself, including every switch operand, label and normal call successor.
Source locations distinguish closures with identical capture lists. -/
namespace Relr.Dynamic.Rust

structure Body (α : Type) where
  file : String
  signature : String
  dict : Dictionary α
  code : Code α

def Body.accept {α : Type} [DecidableEq α] (b : Body α) (text : String) : Bool :=
  decide (decode text b.signature b.dict = some b.code)

inductive MetaOp where
  | tag | unpack | providerA | contains | nop | keep | strong | weak | providerB | removed | unresolved | drop | iterate | find | testHit | selected | convert | emit | iterRefs | filter | findRef | fallback | emitRef
  deriving DecidableEq, Repr

def MetaOp.body : Body MetaOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata(_1: &[SharedObject<'_>], _2: &bald_resolve_types::Global<'_>, _3: &[DsoId], _4: bool) -> (DynamicSource, u8, u64)"
  dict := [
    (["_5 = discriminant(((*_2).3: bald_resolve_types::Definition))"],.tag),
    (["_6 = copy ((((*_2).3: bald_resolve_types::Definition) as Dynamic).0: bald_resolve_types::DynamicSource)",
      "_7 = copy ((((*_2).3: bald_resolve_types::Definition) as Dynamic).1: u8)",
      "_8 = copy ((((*_2).3: bald_resolve_types::Definition) as Dynamic).2: u64)"],.unpack),
    (["_10 = DynamicSource::dso(copy _6) -> return"],.providerA),
    (["_11 = {closure@crates/bald-dso-selection-policy/src/lib.rs:40:45: 40:49} { retained: copy _3 }",
      "_9 = Option::<DsoId>::is_some_and::<{closure@crates/bald-dso-selection-policy/src/lib.rs:40:45: 40:49}>(move _10, move _11) -> return"],.contains),
    ([],.nop),
    (["_0 = (copy _6, copy _7, copy _8)"],.keep),
    (["_14 = bald_resolve_types::Global::<'_>::strong_reference(copy _2) -> return"],.strong),
    (["_13 = &_14",
      "_12 = Option::<StrongReference>::is_none(move _13) -> return"],.weak),
    (["_16 = DynamicSource::dso(copy _6) -> return"],.providerB),
    (["_17 = {closure@crates/bald-dso-selection-policy/src/lib.rs:45:83: 45:87} { retained: copy _3 }",
      "_15 = Option::<DsoId>::is_some_and::<{closure@crates/bald-dso-selection-policy/src/lib.rs:45:83: 45:87}>(move _16, move _17) -> return"],.removed),
    (["_18 = bald_resolve_types::Global::<'_>::unresolved_type(copy _2) -> return"],.unresolved),
    (["_0 = (const bald_resolve_types::DynamicSource::UNRESOLVED, move _18, const 0_u64)"],.drop),
    (["_21 = core::slice::<impl [DsoId]>::iter(copy _3) -> return"],.iterate),
    (["_20 = &mut _21",
      "_22 = {closure@crates/bald-dso-selection-policy/src/lib.rs:50:34: 50:42} { dsos: copy _1, global: copy _2 }",
      "_19 = <std::slice::Iter<'_, DsoId> as Iterator>::find_map::<(DsoId, &bald_dso_definitions::DsoSym<'_>), {closure@crates/bald-dso-selection-policy/src/lib.rs:50:34: 50:42}>(move _20, move _22) -> return"],.find),
    (["_23 = discriminant(_19)"],.testHit),
    (["_24 = copy (((_19 as Some).0: (bald_input_types::DsoId, &bald_dso_definitions::DsoSym<'_>)).0: bald_input_types::DsoId)",
      "_25 = copy (((_19 as Some).0: (bald_input_types::DsoId, &bald_dso_definitions::DsoSym<'_>)).1: &bald_dso_definitions::DsoSym<'_>)",
      "_26 = DynamicSource::provider(copy _24) -> return"],.selected),
    (["_28 = copy (*_25)",
      "_27 = bald_dso_definitions::DsoSym::<'_>::import_type(move _28) -> return"],.convert),
    (["_29 = copy ((*_25).7: u64)",
      "_0 = (move _26, move _27, move _29)"],.emit),
    (["_34 = core::slice::<impl [DsoId]>::iter(copy _3) -> return"],.iterRefs),
    (["_36 = &_4",
      "_35 = {closure@crates/bald-dso-selection-policy/src/lib.rs:56:17: 56:20} { lld: move _36 }",
      "_33 = <std::slice::Iter<'_, DsoId> as Iterator>::filter::<{closure@crates/bald-dso-selection-policy/src/lib.rs:56:17: 56:20}>(move _34, move _35) -> return"],.filter),
    (["_32 = &mut _33",
      "_37 = {closure@crates/bald-dso-selection-policy/src/lib.rs:57:19: 57:27} { dsos: copy _1, global: copy _2 }",
      "_31 = <std::iter::Filter<std::slice::Iter<'_, DsoId>, {closure@crates/bald-dso-selection-policy/src/lib.rs:56:17: 56:20}> as Iterator>::find_map::<u8, {closure@crates/bald-dso-selection-policy/src/lib.rs:57:19: 57:27}>(move _32, move _37) -> return"],.findRef),
    (["_38 = {closure@crates/bald-dso-selection-policy/src/lib.rs:64:25: 64:27} { global: copy _2 }",
      "_30 = Option::<u8>::unwrap_or_else::<{closure@crates/bald-dso-selection-policy/src/lib.rs:64:25: 64:27}>(move _31, move _38) -> return"],.fallback),
    (["_0 = (const bald_resolve_types::DynamicSource::UNRESOLVED, copy _30, const 0_u64)"],.emitRef)]
  code := [
    ⟨.tag,.branch 5 [(6,1)] 15⟩, ⟨.unpack,.branch 4 [(0,2)] 6⟩, ⟨.providerA,.next 3⟩,
    ⟨.contains,.next 4⟩, ⟨.nop,.branch 9 [(0,6)] 5⟩, ⟨.keep,.next 26⟩,
    ⟨.nop,.branch 4 [(0,15)] 7⟩, ⟨.strong,.next 8⟩, ⟨.weak,.next 9⟩,
    ⟨.nop,.branch 12 [(0,15)] 10⟩, ⟨.providerB,.next 11⟩, ⟨.removed,.next 12⟩,
    ⟨.nop,.branch 15 [(0,15)] 13⟩, ⟨.unresolved,.next 14⟩, ⟨.drop,.next 26⟩,
    ⟨.iterate,.next 16⟩, ⟨.find,.next 17⟩, ⟨.testHit,.branch 23 [(1,18),(0,21)] 27⟩,
    ⟨.selected,.next 19⟩, ⟨.convert,.next 20⟩, ⟨.emit,.next 26⟩,
    ⟨.iterRefs,.next 22⟩, ⟨.filter,.next 23⟩, ⟨.findRef,.next 24⟩,
    ⟨.fallback,.next 25⟩, ⟨.emitRef,.next 26⟩, ⟨.nop,.done⟩,
    ⟨.nop,.trap⟩]

inductive RefOp where
  | notNeeded | nop | name | no | same | thenSome | typed
  deriving DecidableEq, Repr

def RefOp.body : Body RefOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#4}::{closure#0}(_1: &mut {closure@crates/bald-dso-selection-policy/src/lib.rs:58:54: 58:65}, _2: &DsoRef<'_>) -> Option<u8>"
  dict := [
    (["_6 = &((*_2).2: bald_dynamic::DsoRefKind)",
      "_7 = const selected_metadata::{closure#4}::{closure#0}::promoted[0]",
      "_5 = <DsoRefKind as PartialEq>::ne(move _6, move _7) -> return"],.notNeeded),
    ([],.nop),
    (["_8 = &((*_2).1: &[u8])",
      "_12 = no_retag copy ((*_1).0: &bald_resolve_types::Global<'_>)",
      "_10 = bald_resolve_types::Global::<'_>::name(copy _12) -> return"],.name),
    (["_4 = const false"],.no),
    (["_9 = &_10",
      "_4 = <&[u8] as PartialEq>::eq(move _8, move _9) -> return"],.same),
    (["_11 = copy ((*_2).3: u8)",
      "_3 = core::bool::<impl bool>::then_some::<u8>(move _4, move _11) -> return"],.thenSome),
    (["_0 = Option::<u8>::filter::<{closure@crates/bald-dso-selection-policy/src/lib.rs:61:29: 61:33}>(move _3, const ZeroSized: {closure@crates/bald-dso-selection-policy/src/lib.rs:61:29: 61:33}) -> return"],.typed)]
  code := [
    ⟨.notNeeded,.next 1⟩, ⟨.nop,.branch 5 [(0,3)] 2⟩, ⟨.name,.next 4⟩,
    ⟨.no,.next 5⟩, ⟨.same,.next 5⟩, ⟨.thenSome,.next 6⟩,
    ⟨.typed,.next 7⟩, ⟨.nop,.done⟩]

inductive KindOp where
  | isIfunc | func | actual | nop
  deriving DecidableEq, Repr

def KindOp.body : Body KindOp where
  file := "dso-definitions"
  signature := "fn <impl at crates/bald-dso-definitions/src/lib.rs:46:1: 46:26>::import_type(_1: DsoSym<'_>) -> u8"
  dict := [
    (["_3 = copy (_1.4: u8)",
      "_2 = Eq(move _3, const bald_elf_types::STT_GNU_IFUNC)"],.isIfunc),
    (["_0 = const bald_elf_types::STT_FUNC"],.func),
    (["_0 = copy (_1.4: u8)"],.actual),
    ([],.nop)]
  code := [
    ⟨.isIfunc,.branch 2 [(0,2)] 1⟩, ⟨.func,.next 3⟩, ⟨.actual,.next 3⟩,
    ⟨.nop,.done⟩]

inductive RetainOp where
  | init | range | iter | next | test | nop | checkIndex | output | identity | used | borrow | values | any | push
  deriving DecidableEq, Repr

def RetainOp.body : Body RetainOp where
  file := "layout-dyn-loader"
  signature := "fn retained_direct(_1: &[SharedObject<'_>], _2: &HashSet<DsoId, FxBuildHasher>, _3: &[DsoId]) -> Vec<DsoId>"
  dict := [
    (["_4 = Vec::<DsoId>::new() -> return"],.init),
    (["_7 = PtrMetadata(copy _1)",
      "_6 = std::ops::Range::<usize> { start: const 0_usize, end: move _7 }",
      "_5 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _6) -> return"],.range),
    (["_8 = move _5"],.iter),
    (["_10 = &mut _8",
      "_9 = <std::ops::Range<usize> as Iterator>::next(copy _10) -> return"],.next),
    (["_11 = discriminant(_9)"],.test),
    ([],.nop),
    (["_12 = copy ((_9 as Some).0: usize)",
      "_14 = PtrMetadata(copy _3)",
      "_15 = Lt(copy _12, copy _14)",
      "assert(move _15, \"index out of bounds: the length is {} but the index is {}\", move _14, copy _12) -> success"],.checkIndex),
    (["_0 = move _4"],.output),
    (["_13 = copy (*_3)[_12]",
      "_16 = DsoId::from_usize_unchecked(copy _12) -> return"],.identity),
    (["_18 = &_16",
      "_17 = HashSet::<DsoId, FxBuildHasher>::contains::<DsoId>(copy _2, copy _18) -> return"],.used),
    (["_23 = &_4",
      "_22 = <Vec<DsoId> as Deref>::deref(move _23) -> return"],.borrow),
    (["_21 = core::slice::<impl [DsoId]>::iter(copy _22) -> return"],.values),
    (["_20 = &mut _21",
      "_25 = &_13",
      "_24 = {closure@crates/bald-layout-dyn-loader/src/lib.rs:67:61: 67:68} { identities: copy _3, identity: move _25 }",
      "_19 = <std::slice::Iter<'_, DsoId> as Iterator>::any::<{closure@crates/bald-layout-dyn-loader/src/lib.rs:67:61: 67:68}>(move _20, move _24) -> return"],.any),
    (["_27 = &mut _4",
      "_26 = Vec::<DsoId>::push(move _27, copy _16) -> return"],.push)]
  code := [
    ⟨.init,.next 1⟩, ⟨.range,.next 2⟩, ⟨.iter,.next 3⟩,
    ⟨.next,.next 4⟩, ⟨.test,.branch 11 [(0,7),(1,6)] 5⟩, ⟨.nop,.trap⟩,
    ⟨.checkIndex,.next 8⟩, ⟨.output,.done⟩, ⟨.identity,.next 9⟩,
    ⟨.used,.next 10⟩, ⟨.nop,.branch 17 [(0,3)] 11⟩, ⟨.borrow,.next 12⟩,
    ⟨.values,.next 13⟩, ⟨.any,.next 14⟩, ⟨.nop,.branch 19 [(0,15)] 3⟩,
    ⟨.push,.next 18⟩, ⟨.nop,.trap⟩, ⟨.nop,.trap⟩,
    ⟨.nop,.next 3⟩]

inductive IdentityOp where
  | soname | entry | index | insert | output
  deriving DecidableEq, Repr

def IdentityOp.body : Body IdentityOp where
  file := "layout-dyn-common"
  signature := "fn identities::{closure#0}(_1: &mut {closure@crates/bald-layout-dyn-common/src/groups.rs:81:14: 81:28}, _2: (usize, &SharedObject<'_>)) -> DsoId"
  dict := [
    (["_3 = copy (_2.0: usize)",
      "_4 = copy (_2.1: &bald_dynamic::SharedObject<'_>)",
      "_10 = no_retag copy ((*_1).0: &mut std::collections::HashMap<&[u8], bald_input_types::DsoId, rustc_hash::FxBuildHasher>)",
      "_8 = &((*_4).8: std::vec::Vec<u8>)",
      "_7 = Vec::<u8>::as_slice(move _8) -> return"],.soname),
    (["_6 = HashMap::<&[u8], DsoId, FxBuildHasher>::entry(copy _10, move _7) -> return"],.entry),
    (["_9 = DsoId::from_usize_unchecked(copy _3) -> return"],.index),
    (["_5 = std::collections::hash_map::Entry::<'_, &[u8], DsoId>::or_insert(move _6, move _9) -> return"],.insert),
    (["_0 = copy (*_5)"],.output)]
  code := [
    ⟨.soname,.next 1⟩, ⟨.entry,.next 2⟩, ⟨.index,.next 3⟩,
    ⟨.insert,.next 4⟩, ⟨.output,.done⟩]

inductive KeyOp where
  | lookup | fallback | nop
  deriving DecidableEq, Repr

def KeyOp.body : Body KeyOp where
  file := "dynamic"
  signature := "fn <impl at crates/bald-dynamic/src/lib.rs:284:1: 284:32>::definition(_1: &SharedObject<'_>, _2: &[u8]) -> Option<&&DsoSym<'_>>"
  dict := [
    (["_4 = &((*_1).9: bald_dso_definitions::Definitions<'_>)",
      "_3 = Definitions::<'_>::get(move _4, copy _2) -> return"],.lookup),
    (["_5 = {closure@crates/bald-dynamic/src/lib.rs:288:37: 288:39} { self: copy _1, name: copy _2 }",
      "_0 = Option::<&&DsoSym<'_>>::or_else::<{closure@crates/bald-dynamic/src/lib.rs:288:37: 288:39}>(move _3, move _5) -> return"],.fallback),
    ([],.nop)]
  code := [
    ⟨.lookup,.next 1⟩, ⟨.fallback,.next 2⟩, ⟨.nop,.done⟩]

inductive VersionOp where
  | windows | position | branchPos | tagPos | nop | base | miss | lookup | branchSym | tagSym | version | suffix | check | thenSome
  deriving DecidableEq, Repr

def VersionOp.body : Body VersionOp where
  file := "dynamic"
  signature := "fn <impl at crates/bald-dynamic/src/lib.rs:284:1: 284:32>::default_version(_1: &SharedObject<'_>, _2: &[u8]) -> Option<&&DsoSym<'_>>"
  dict := [
    (["_6 = bytemuck::core::slice::<impl [u8]>::windows(copy _2, const 2_usize) -> return"],.windows),
    (["_5 = &mut _6",
      "_4 = <std::slice::Windows<'_, u8> as Iterator>::position::<{closure@crates/bald-dynamic/src/lib.rs:292:43: 292:50}>(move _5, const ZeroSized: {closure@crates/bald-dynamic/src/lib.rs:292:43: 292:50}) -> return"],.position),
    (["_3 = <Option<usize> as Try>::branch(move _4) -> return"],.branchPos),
    (["_7 = discriminant(_3)"],.tagPos),
    ([],.nop),
    (["_8 = copy ((_3 as Continue).0: usize)",
      "_11 = &((*_1).9: bald_dso_definitions::Definitions<'_>)",
      "_13 = RangeTo::<usize> { end: copy _8 }",
      "_12 = <[u8] as Index<RangeTo<usize>>>::index(copy _2, move _13) -> return"],.base),
    (["_0 = <Option<&&DsoSym<'_>> as FromResidual<Option<!>>>::from_residual(const Option::<!>::None) -> return"],.miss),
    (["_10 = Definitions::<'_>::get(move _11, copy _12) -> return"],.lookup),
    (["_9 = <Option<&&DsoSym<'_>> as Try>::branch(move _10) -> return"],.branchSym),
    (["_14 = discriminant(_9)"],.tagSym),
    (["_15 = copy ((_9 as Continue).0: &&bald_dso_definitions::DsoSym<'_>)",
      "_24 = no_retag copy (*_15)",
      "_17 = &((*_24).9: std::option::Option<&[u8]>)",
      "_23 = AddWithOverflow(copy _8, const 2_usize)",
      "assert(!move (_23.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _8, const 2_usize) -> success"],.version),
    (["_22 = move (_23.0: usize)",
      "_21 = std::ops::RangeFrom::<usize> { start: move _22 }",
      "_20 = <[u8] as Index<std::ops::RangeFrom<usize>>>::index(copy _2, move _21) -> return"],.suffix),
    (["_19 = Option::<&[u8]>::Some(copy _20)",
      "_18 = &_19",
      "_16 = <Option<&[u8]> as PartialEq>::eq(move _17, move _18) -> return"],.check),
    (["_0 = __core::bool::<impl bool>::then_some::<&&DsoSym<'_>>(move _16, copy _15) -> return"],.thenSome)]
  code := [
    ⟨.windows,.next 1⟩, ⟨.position,.next 2⟩, ⟨.branchPos,.next 3⟩,
    ⟨.tagPos,.branch 7 [(0,5),(1,6)] 4⟩, ⟨.nop,.trap⟩, ⟨.base,.next 7⟩,
    ⟨.miss,.next 15⟩, ⟨.lookup,.next 8⟩, ⟨.branchSym,.next 9⟩,
    ⟨.tagSym,.branch 14 [(0,10),(1,11)] 4⟩, ⟨.version,.next 12⟩, ⟨.miss,.next 15⟩,
    ⟨.suffix,.next 13⟩, ⟨.check,.next 14⟩, ⟨.thenSome,.next 15⟩,
    ⟨.nop,.done⟩]

inductive MemberOp where
  | member | nop
  deriving DecidableEq, Repr

def MemberOp.body : Body MemberOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#0}(_1: {closure@crates/bald-dso-selection-policy/src/lib.rs:40:45: 40:49}, _2: DsoId) -> bool"
  dict := [
    (["_4 = no_retag copy (_1.0: &[bald_input_types::DsoId])",
      "_3 = &_2",
      "_0 = core::slice::<impl [DsoId]>::contains(copy _4, copy _3) -> return"],.member),
    ([],.nop)]
  code := [
    ⟨.member,.next 1⟩, ⟨.nop,.done⟩]

inductive GoneOp where
  | member | invert
  deriving DecidableEq, Repr

def GoneOp.body : Body GoneOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#1}(_1: {closure@crates/bald-dso-selection-policy/src/lib.rs:45:83: 45:87}, _2: DsoId) -> bool"
  dict := [
    (["_5 = no_retag copy (_1.0: &[bald_input_types::DsoId])",
      "_4 = &_2",
      "_3 = core::slice::<impl [DsoId]>::contains(copy _5, copy _4) -> return"],.member),
    (["_0 = Not(move _3)"],.invert)]
  code := [
    ⟨.member,.next 1⟩, ⟨.invert,.done⟩]

inductive PolicyOp where
  | invert
  deriving DecidableEq, Repr

def PolicyOp.body : Body PolicyOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#3}(_1: &mut {closure@crates/bald-dso-selection-policy/src/lib.rs:56:17: 56:20}, _2: &&DsoId) -> bool"
  dict := [
    (["_4 = no_retag copy ((*_1).0: &bool)",
      "_3 = copy (*_4)",
      "_0 = Not(move _3)"],.invert)]
  code := [
    ⟨.invert,.done⟩]

inductive TypedOp where
  | typed
  deriving DecidableEq, Repr

def TypedOp.body : Body TypedOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#4}::{closure#0}::{closure#0}(_1: {closure@crates/bald-dso-selection-policy/src/lib.rs:61:29: 61:33}, _2: &u8) -> bool"
  dict := [
    (["_3 = copy (*_2)",
      "_0 = Ne(move _3, const bald_elf_types::STT_NOTYPE)"],.typed)]
  code := [
    ⟨.typed,.done⟩]

inductive ResolveOp where
  | index | bound | name | definition | pair | nop
  deriving DecidableEq, Repr

def ResolveOp.body : Body ResolveOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#2}(_1: &mut {closure@crates/bald-dso-selection-policy/src/lib.rs:50:34: 50:42}, _2: &DsoId) -> Option<(DsoId, &bald_dso_definitions::DsoSym<'_>)>"
  dict := [
    (["_3 = copy (*_2)",
      "_6 = DsoId::index(copy _3) -> return"],.index),
    (["_13 = no_retag copy ((*_1).0: &[bald_dynamic::SharedObject<'_>])",
      "_7 = &raw const (fake) (*_13)",
      "_8 = PtrMetadata(move _7)",
      "_9 = Lt(copy _6, copy _8)",
      "assert(move _9, \"index out of bounds: the length is {} but the index is {}\", move _8, copy _6) -> success"],.bound),
    (["_14 = no_retag copy ((*_1).0: &[bald_dynamic::SharedObject<'_>])",
      "_5 = &(*_14)[_6]",
      "_15 = no_retag copy ((*_1).1: &bald_resolve_types::Global<'_>)",
      "_10 = bald_resolve_types::Global::<'_>::name(copy _15) -> return"],.name),
    (["_4 = SharedObject::<'_>::definition(move _5, copy _10) -> return"],.definition),
    (["_12 = &_3",
      "_11 = {closure@crates/bald-dso-selection-policy/src/lib.rs:50:93: 50:101} { index: move _12 }",
      "_0 = Option::<&&bald_dso_definitions::DsoSym<'_>>::map::<(DsoId, &bald_dso_definitions::DsoSym<'_>), {closure@crates/bald-dso-selection-policy/src/lib.rs:50:93: 50:101}>(move _4, move _11) -> return"],.pair),
    ([],.nop)]
  code := [
    ⟨.index,.next 1⟩, ⟨.bound,.next 2⟩, ⟨.name,.next 3⟩,
    ⟨.definition,.next 4⟩, ⟨.pair,.next 5⟩, ⟨.nop,.done⟩]

inductive RefsOp where
  | index | bound | refs | iter | find | nop
  deriving DecidableEq, Repr

def RefsOp.body : Body RefsOp where
  file := "dso-selection-policy"
  signature := "fn selected_metadata::{closure#4}(_1: &mut {closure@crates/bald-dso-selection-policy/src/lib.rs:57:19: 57:27}, _2: &DsoId) -> Option<u8>"
  dict := [
    (["_3 = copy (*_2)",
      "_8 = DsoId::index(copy _3) -> return"],.index),
    (["_13 = no_retag copy ((*_1).0: &[bald_dynamic::SharedObject<'_>])",
      "_9 = &raw const (fake) (*_13)",
      "_10 = PtrMetadata(move _9)",
      "_11 = Lt(copy _8, copy _10)",
      "assert(move _11, \"index out of bounds: the length is {} but the index is {}\", move _10, copy _8) -> success"],.bound),
    (["_14 = no_retag copy ((*_1).0: &[bald_dynamic::SharedObject<'_>])",
      "_7 = &((*_14)[_8].15: std::vec::Vec<bald_dynamic::DsoRef<'_>>)",
      "_6 = <Vec<DsoRef<'_>> as Deref>::deref(move _7) -> return"],.refs),
    (["_5 = core::slice::<impl [DsoRef<'_>]>::iter(copy _6) -> return"],.iter),
    (["_4 = &mut _5",
      "_15 = no_retag copy ((*_1).1: &bald_resolve_types::Global<'_>)",
      "_12 = {closure@crates/bald-dso-selection-policy/src/lib.rs:58:54: 58:65} { global: copy _15 }",
      "_0 = <std::slice::Iter<'_, DsoRef<'_>> as Iterator>::find_map::<u8, {closure@crates/bald-dso-selection-policy/src/lib.rs:58:54: 58:65}>(move _4, move _12) -> return"],.find),
    ([],.nop)]
  code := [
    ⟨.index,.next 1⟩, ⟨.bound,.next 2⟩, ⟨.refs,.next 3⟩,
    ⟨.iter,.next 4⟩, ⟨.find,.next 5⟩, ⟨.nop,.done⟩]

inductive PriorOp where
  | index | bound | same | nop
  deriving DecidableEq, Repr

def PriorOp.body : Body PriorOp where
  file := "layout-dyn-loader"
  signature := "fn retained_direct::{closure#0}(_1: &mut {closure@crates/bald-layout-dyn-loader/src/lib.rs:67:61: 67:68}, _2: &DsoId) -> bool"
  dict := [
    (["_5 = copy (*_2)",
      "_4 = DsoId::index(move _5) -> return"],.index),
    (["_9 = no_retag copy ((*_1).0: &[bald_input_types::DsoId])",
      "_6 = &raw const (fake) (*_9)",
      "_7 = PtrMetadata(move _6)",
      "_8 = Lt(copy _4, copy _7)",
      "assert(move _8, \"index out of bounds: the length is {} but the index is {}\", move _7, copy _4) -> success"],.bound),
    (["_10 = no_retag copy ((*_1).0: &[bald_input_types::DsoId])",
      "_3 = &(*_10)[_4]",
      "_11 = no_retag copy ((*_1).1: &bald_input_types::DsoId)",
      "_0 = <DsoId as PartialEq>::eq(move _3, copy _11) -> return"],.same),
    ([],.nop)]
  code := [
    ⟨.index,.next 1⟩, ⟨.bound,.next 2⟩, ⟨.same,.next 3⟩,
    ⟨.nop,.done⟩]

end Relr.Dynamic.Rust
