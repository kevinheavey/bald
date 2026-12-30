import PeWalkTotal
import PeWalkStage
import PeWalkCases
import PeBindExamples
import PeWalkLink
import RunForward

/-! The walk of Bald's Rust through the link of `PeWalkLink`, for which the assumptions of `PeWalkStage` hold. All of the translated code runs here
apart from the scope of rayon, where one worker does everything (`PeWalkTotal`). -/
open Aeneas Aeneas.Std Result bald_pe_section_gc PeWalkStep PeWalkExpand PeWalkRun PeWalkTotal PeWalkStage RunForward
open PeWalkCases (vec slice number symbol Object calls noteless title)
open PeLink.Meaning (Selected Walked)
open PeWalkLink (first second link selected kept marked)
namespace PeWalkExample
set_option linter.unusedSimpArgs false

abbrev Ref := bald_pe_write_types.InputSectionRef

/-! ## What Bald has -/

def one : bald_coff.CoffObject (σ := Unit) := Object.mk [symbol 115 1 2, symbol 102 0 2, symbol 103 3 2, symbol 119 0 105]
  [[46#u8, 116#u8, 101#u8, 120#u8, 116#u8], [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 67#u8, 85#u8],
    [46#u8, 100#u8, 97#u8, 116#u8, 97#u8]] [0, 1]
def two : bald_coff.CoffObject (σ := Unit) := Object.mk [symbol 102 1 2]
  [[46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 102#u8], [46#u8, 112#u8, 100#u8, 97#u8, 116#u8, 97#u8],
    [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 102#u8], [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 67#u8, 85#u8]] []

def bindings : bald_pe_gc_bindings.Bindings (σ := Unit) where
  definitions := ⟨fun n => match n with
    | [115] => some (.Section ⟨0#u32, 0#u32⟩ 0#u32)
    | [102] => some (.Section ⟨1#u32, 0#u32⟩ 0#u32)
    | [103] => some (.Section ⟨0#u32, 2#u32⟩ 0#u32)
    | _ => none, vec [], none⟩
  weak := ⟨[(slice [119#u8], slice [102#u8])]⟩
  alternate := ⟨[]⟩
  imports := ⟨[]⟩
  symbol_ids := vec []
  ends := ()

/-- The key of a group is the number of its section, with the top bit. -/
def led (key : Std.U32) : bald_pe_comdat.Comdat := .Leader key ⟨.Any, .repeat _ 0#u8⟩
def keep1 : alloc.vec.Vec Bool := vec [true, true, true]
def keep2 : alloc.vec.Vec Bool := vec [true, true, true, true]
def role1 : alloc.vec.Vec (Option bald_pe_comdat.Comdat) := vec [none, none, some (led 0x80000002#u32)]
def role2 : alloc.vec.Vec (Option bald_pe_comdat.Comdat) :=
  vec [some (led 0x80000000#u32), some (.Associative 0#u32), some (.Associative 0#u32), some (.Associative 0#u32)]

def graph : walk.Graph (σ := Unit) := ⟨slice [one, two], slice [keep1, keep2], slice [role1, role2], bindings⟩

/-- A definition of a COMDAT section, with the number of its parent from one. -/
def definition (n : Std.U32) (selection parent : Std.U8) : bald_coff_index.comdats.ComdatDefinition :=
  ⟨n, .make 4#usize [parent, 0#u8, 0#u8, 0#u8], 0#u32, selection, .Elsewhere⟩
def noted1 : Slice bald_coff_index.comdats.ComdatDefinition := slice [definition 2#u32 2#u8 0#u8]
def noted2 : Slice bald_coff_index.comdats.ComdatDefinition := slice [definition 0#u32 2#u8 0#u8, definition 1#u32 5#u8 1#u8, definition 2#u32 2#u8 0#u8, definition 3#u32 5#u8 1#u8]

/-! ## The roles of the sections -/

theorem fills {T : Type} {inst : core.clone.Clone T} {x : T} {n : Std.Usize} (h : inst.clone x = ok x) :
    alloc.vec.from_elem_global inst x n = ok ⟨.from (List.replicate n.val x) (by simp; scalar_tac)⟩ := by
  obtain ⟨v, run, val, _⟩ := Straight.result (alloc.vec.from_elem_global_spec inst x n h)
  rw [run]
  exact congrArg ok (alloc.vec.Vec.ext _ _ (val.trans (alloc.vec.Vec.from_val _ _).symm))
theorem size {n : Nat} (small : n < 2^32) : (⟨BitVec.ofNat System.Platform.numBits n⟩ : Std.Usize).val = n := by
  show (BitVec.ofNat System.Platform.numBits n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide))
theorem three : (⟨BitVec.ofNat System.Platform.numBits 3⟩ : Std.Usize) = 3#usize := UScalar.eq_of_val_eq (size (by decide))
theorem four : (⟨BitVec.ofNat System.Platform.numBits 4⟩ : Std.Usize) = 4#usize := UScalar.eq_of_val_eq (size (by decide))
theorem blank : alloc.vec.from_elem_global (core.clone.CloneOption bald_pe_comdat.Comdat.Insts.CoreCloneClone) none 3#usize = ok (vec [none, none, none]) := fills rfl
theorem blank' : alloc.vec.from_elem_global (core.clone.CloneOption bald_pe_comdat.Comdat.Insts.CoreCloneClone) none 4#usize = ok (vec [none, none, none, none]) := fills rfl
theorem zero_ : core.num.U32.from_le_bytes (.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) = 0#u32 := by decide
theorem one_ : core.num.U32.from_le_bytes (.make 4#usize [1#u8, 0#u8, 0#u8, 0#u8]) = 1#u32 := by decide
theorem top : bald_pe_comdat.Key.SECTION = ok 0x80000000#u32 := by
  obtain ⟨t, h, e⟩ : ∃ t : Std.U32, bald_pe_comdat.Key.SECTION = ok t ∧ t.bv = 0x80000000#32 := ⟨_, by unfold bald_pe_comdat.Key.SECTION; rfl, by decide⟩
  rw [h]
  exact congrArg ok (UScalar.eq_of_val_eq (congrArg BitVec.toNat e))
theorem or0 {h} : num .U32 0 h ||| 0x80000000#u32 = 0x80000000#u32 := UScalar.eq_of_val_eq (by simp)
theorem or2 {h} : num .U32 2 h ||| 0x80000000#u32 = 0x80000002#u32 := UScalar.eq_of_val_eq (by simp)
theorem vec_set {T : Type} {l : List T} {h} {i : Std.Usize} {x : T} : alloc.vec.Vec.set ⟨.from l h⟩ i x = ⟨.from (l.set i.val x) (by simpa using h)⟩ :=
  alloc.vec.Vec.ext _ _ (by simp [alloc.vec.Vec.set, vec_val])
theorem no_dollar {l : List Std.U8} {h} (no : 36#u8 ∉ l) : memchr_1.memchr.memchr 36#u8 (.from l h) = ok none := by
  have : ¬ l.findIdx (· == 36#u8) < l.length := fun lt => no (by
    obtain ⟨x, mem, is⟩ := List.findIdx_lt_length.mp lt
    rwa [← beq_iff_eq.mp is])
  simp only [memchr_1.memchr.memchr, Slice.from_val, this, _root_.dite_false]
theorem dollar {l : List Std.U8} {h} {i : Std.Usize} (at_ : l.findIdx (· == 36#u8) = i.val) (lt : i.val < l.length) :
    memchr_1.memchr.memchr 36#u8 (.from l h) = ok (some i) := by
  simp only [memchr_1.memchr.memchr, Slice.from_val, at_, lt, _root_.dite_true]
  exact congrArg (ok ∘ some) (UScalar.eq_of_val_eq (by simp))
theorem in_data {h} : memchr_1.memchr.memchr 36#u8 (.from [46#u8, 100#u8, 97#u8, 116#u8, 97#u8] h) = ok none := no_dollar (by decide)
theorem in_pdata {h} : memchr_1.memchr.memchr 36#u8 (.from [46#u8, 112#u8, 100#u8, 97#u8, 116#u8, 97#u8] h) = ok none := no_dollar (by decide)
theorem in_text {h} : memchr_1.memchr.memchr 36#u8 (.from [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 102#u8] h) = ok (some 5#usize) := dollar (by simp; decide) (by simp)
theorem in_xdata {h} : memchr_1.memchr.memchr 36#u8 (.from [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 102#u8] h) = ok (some 6#usize) := dollar (by simp; decide) (by simp)
theorem in_list {h} : memchr_1.memchr.memchr 36#u8 (.from [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 67#u8, 85#u8] h) = ok (some 4#usize) := dollar (by simp; decide) (by simp)
theorem stripped {n : Std.Usize} {l p : List Std.U8} {h hp} :
    core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 (.from l h) (Array.make n p hp) =
      ok (if l.take p.length = p then some (.from (l.drop p.length) (by simp; omega)) else none) := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Array.make n p hp).to_slice rfl]
  have same : (Array.make n p hp).to_slice.val = p := by simp [Array.make]
  simp only [Slice.length, same, Slice.from_val, Slice.cutAt]
theorem equal {a b : List Std.U8} {h h'} : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (.from a h) (.from b h') = ok (decide (a = b)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8, Slice.from_val, Slice.from_val]
  refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
  rw [beq_iff_eq, decide_eq_true_eq]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

macro "roles_run" : tactic => `(tactic|
  forward [noted1, noted2, definition, one, two, role1, role2, ↓blank, ↓blank', ↓top, ↓stripped, ↓equal, ↓in_data, ↓in_pdata, ↓in_text, ↓in_xdata, ↓in_list,
    vec_set, or0, or2, massert, zero_, one_, bald_coff_types.IMAGE_COMDAT_SELECT_ASSOCIATIVE, three, four, title, calls, noteless, slice, vec, led])
set_option maxRecDepth 100000 in
theorem roles1 : bald_pe_comdat.roles noteless one noted1 () = ok (.Ok role1) := by roles_run
set_option maxRecDepth 100000 in
theorem roles2 : bald_pe_comdat.roles noteless two noted2 () = ok (.Ok role2) := by roles_run

/-! ## The start -/

def r00 : Ref := ⟨0#u32, 0#u32⟩
def r01 : Ref := ⟨0#u32, 1#u32⟩
def name_s : Slice Std.U8 := slice [115#u8]
def threads : Slice Std.U8 := slice [95#u8, 116#u8, 108#u8, 115#u8, 95#u8, 117#u8, 115#u8, 101#u8, 100#u8]
def config : Slice Std.U8 := slice [95#u8, 108#u8, 111#u8, 97#u8, 100#u8, 95#u8, 99#u8, 111#u8, 110#u8, 102#u8, 105#u8, 103#u8, 95#u8, 117#u8, 115#u8, 101#u8, 100#u8]
def asked : List (Slice Std.U8) := [name_s, threads, config]

set_option maxRecDepth 100000 in
theorem sections1 : start.sections PeWalkCases.never 0#usize one keep1.deref role1.deref none () = ok (vec [r00, r01]) := by
  forward [keep1, role1, r00, r01, vec, slice, PeWalkCases.never, led, U32.rMax]
set_option maxRecDepth 100000 in
theorem sections2 : start.sections PeWalkCases.never 1#usize two keep2.deref role2.deref none () = ok (vec []) := by
  forward [keep2, role2, vec, slice, PeWalkCases.never, led, U32.rMax]
set_option maxRecDepth 100000 in
theorem fixed_ : start.fixed name_s false = ok (.make 3#usize asked rfl) := by
  forward [asked, name_s, threads, config, slice]

/-- The search for a name that ends at once. -/
theorem at_once {b : bald_pe_gc_bindings.Bindings (σ := Unit)} {n : Slice Std.U8} {r : Option Ref} (now : bald_pe_gc_bindings.Bindings.step b n = ok (.Err r)) :
    bald_pe_gc_bindings.Bindings.resolve b n = ok r := by
  obtain ⟨⟨a, z⟩, next, rfl, _, _⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨0#usize, bald_pe_names.chains.SHORT⟩ (by
    show (0#usize).val < (bald_pe_names.chains.SHORT).val
    simp [bald_pe_names.chains.SHORT]))
  unfold bald_pe_gc_bindings.Bindings.resolve bald_pe_names.chains.Ends.follow bald_pe_names.chains.Ends.follow_loop0
  rw [PeBindExamples.halt (y := (r, true))]
  · simp
  · dsimp only
    unfold bald_pe_names.chains.Ends.follow_loop0.body
    rw [next]
    simp only [bind_ok, uncurry]
    rw [show bald_pe_gc_bindings.Bindings.resolve.closure_1.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultShared5SliceU8OptionInputSectionRef.call b n = _ from now]
    simp

/-- One that goes on with another name first. -/
theorem at_twice {b : bald_pe_gc_bindings.Bindings (σ := Unit)} {n m : Slice Std.U8} {r : Option Ref} (now : bald_pe_gc_bindings.Bindings.step b n = ok (.Ok m))
    (then_ : bald_pe_gc_bindings.Bindings.step b m = ok (.Err r)) : bald_pe_gc_bindings.Bindings.resolve b n = ok r := by
  have eight : (bald_pe_names.chains.SHORT).val = 16 := by simp [bald_pe_names.chains.SHORT]
  obtain ⟨⟨a, z⟩, next, rfl, one, end_⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨0#usize, bald_pe_names.chains.SHORT⟩ (by
    show (0#usize).val < (bald_pe_names.chains.SHORT).val
    simp [eight]))
  obtain ⟨⟨a', z'⟩, next', rfl, _, _⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec z (by
    simp_all))
  unfold bald_pe_gc_bindings.Bindings.resolve bald_pe_names.chains.Ends.follow bald_pe_names.chains.Ends.follow_loop0
  rw [PeBindExamples.turn (y := (z, m)) ?_ (PeBindExamples.halt (y := (r, true)) ?_)]
  · simp
  · dsimp only
    unfold bald_pe_names.chains.Ends.follow_loop0.body
    rw [next]
    simp only [bind_ok, uncurry]
    rw [show bald_pe_gc_bindings.Bindings.resolve.closure_1.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultShared5SliceU8OptionInputSectionRef.call b n = _ from now]
    simp
  · dsimp only
    unfold bald_pe_names.chains.Ends.follow_loop0.body
    rw [next']
    simp only [bind_ok, uncurry]
    rw [show bald_pe_gc_bindings.Bindings.resolve.closure_1.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultShared5SliceU8OptionInputSectionRef.call b m = _ from then_]
    simp

/-- A name whose definition is in the table leads to its section. -/
theorem resolves {b : bald_pe_gc_bindings.Bindings (σ := Unit)} {n : Slice Std.U8} {m : Ref} {v : Std.U32}
    (at_ : b.definitions.names (n.val.map (·.val)) = some (.Section m v)) (plain : ∀ l ∈ b.definitions.alternatives.val, ∀ e ∈ l.val, ∀ i, e ≠ .Alternatives i) :
    bald_pe_gc_bindings.Bindings.resolve b n = ok (some m) := by
  obtain ⟨r, run⟩ := PeBindExamples.sections (defs := b.definitions) (d := .Section m v) fun i h => by cases h
  have is : r = some m := PeBindRows.section_exact plain run
  subst is
  have now : bald_pe_gc_bindings.Bindings.step b n = ok (.Err (some m)) := by
    unfold bald_pe_gc_bindings.Bindings.step
    rw [show bald_pe_names.names.NameMap.get bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy b.definitions.names n = ok (some (.Section m v)) from congrArg ok at_, bind_ok]
    dsimp only
    rw [run, bind_ok]
  exact at_once now


set_option maxRecDepth 100000 in
theorem no_threads : bald_pe_gc_bindings.Bindings.resolve bindings threads = ok none :=
  at_once (by forward [↓stripped, bindings, threads, slice, vec, calls])
set_option maxRecDepth 100000 in
theorem no_config : bald_pe_gc_bindings.Bindings.resolve bindings config = ok none :=
  at_once (by forward [↓stripped, bindings, config, slice, vec, calls])

theorem no_history : ∀ l ∈ bindings.definitions.alternatives.val, ∀ e ∈ l.val, ∀ i, e ≠ .Alternatives i := by
  intro l mem
  rw [show bindings.definitions.alternatives.val = [] from Slice.from_val _ _] at mem
  cases mem
theorem to_s : bald_pe_gc_bindings.Bindings.resolve bindings name_s = ok (some r00) := resolves (v := 0#u32) (by rw [name_s, slice, Slice.from_val]; rfl) no_history

instance : DecidableEq Ref := fun a b => decidable_of_iff (a.object.val = b.object.val ∧ a.section.val = b.section.val) ⟨fun ⟨h, h'⟩ => by
  cases a; cases b; exact congrArg₂ _ (UScalar.eq_of_val_eq h) (UScalar.eq_of_val_eq h'), fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- The marks of the roots, as `Walk::reach` sets them. -/
def reach : core.ops.function.FnMut (List Ref) Ref Bool where
  FnOnceInst := { call_once := fun _ _ => ok true }
  call_mut seen r := ok (decide (r ∉ seen), if r ∈ seen then seen else r :: seen)

theorem queue_ : start.queue PeWalkCases.texts reach asked bindings [r00, r01] (vec [r00, r01]) = ok (vec [r00, r01]) := by
  unfold start.queue start.queue_loop
  refine PeBindExamples.turn (y := ([threads, config], [r00, r01], vec [r00, r01])) ?_ (PeBindExamples.turn (y := ([config], [r00, r01], vec [r00, r01])) ?_
    (PeBindExamples.turn (y := ([], [r00, r01], vec [r00, r01])) ?_ (PeBindExamples.halt ?_)))
  · refine (Straight.pass (x := (some name_s, [threads, config])) rfl _).trans ((Straight.pass to_s _).trans ?_)
    exact (Straight.pass (x := (false, [r00, r01])) (by simp [reach]) _).trans rfl
  · refine (Straight.pass (x := (some threads, [config])) rfl _).trans ((Straight.pass no_threads _).trans rfl)
  · refine (Straight.pass (x := (some config, [])) rfl _).trans ((Straight.pass no_config _).trans rfl)
  · exact (Straight.pass (x := (none, [])) rfl _).trans rfl

/-! ## The setting of the walk -/

def r02 : Ref := ⟨0#u32, 2#u32⟩
def r10 : Ref := ⟨1#u32, 0#u32⟩
def r11 : Ref := ⟨1#u32, 1#u32⟩
def r12 : Ref := ⟨1#u32, 2#u32⟩
def r13 : Ref := ⟨1#u32, 3#u32⟩
def all : List Ref := [r00, r01, r02, r10, r11, r12, r13]

/-- The symbols of the relocations of each section. -/
def indices (m : Ref) : List Std.Usize :=
  match m.object.val, m.section.val with
  | 0, 0 => [1#usize]
  | 0, 1 => [0#usize]
  | 1, 1 => [0#usize, 0#usize, 0#usize]
  | 1, 3 => [0#usize]
  | _, _ => []

def leads : Key → Option Ref
  | .symbol o i => match o.val, i.val with
    | 0, 0 => some r00
    | 0, 1 => some r10
    | 0, 2 => some r02
    | 0, 3 => some r10
    | 1, 0 => some r10
    | _, _ => none
  | .id _ => none

theorem kept_ {i : Nat} {k} (h : graph.kept.val[i]? = some k) : i = 0 ∧ k = keep1 ∨ i = 1 ∧ k = keep2 := by
  rw [show graph.kept.val = [keep1, keep2] from Slice.from_val _ _] at h
  match i with
  | 0 => cases h; simp
  | 1 => cases h; simp
  | _+2 => cases h
theorem roles_ {i : Nat} {k} (h : graph.roles.val[i]? = some k) : i = 0 ∧ k = role1 ∨ i = 1 ∧ k = role2 := by
  rw [show graph.roles.val = [role1, role2] from Slice.from_val _ _] at h
  match i with
  | 0 => cases h; simp
  | 1 => cases h; simp
  | _+2 => cases h
theorem objects_ {i : Nat} {k} (h : graph.objects.val[i]? = some k) : i = 0 ∧ k = one ∨ i = 1 ∧ k = two := by
  rw [show graph.objects.val = [one, two] from Slice.from_val _ _] at h
  match i with
  | 0 => cases h; exact .inl ⟨rfl, rfl⟩
  | 1 => cases h; exact .inr ⟨rfl, rfl⟩
  | _+2 => cases h
theorem kept_at : graph.kept.val[0]? = some keep1 ∧ graph.kept.val[1]? = some keep2 := by
  rw [show graph.kept.val = [keep1, keep2] from Slice.from_val _ _]; exact ⟨rfl, rfl⟩
theorem roles_at : graph.roles.val[0]? = some role1 ∧ graph.roles.val[1]? = some role2 := by
  rw [show graph.roles.val = [role1, role2] from Slice.from_val _ _]; exact ⟨rfl, rfl⟩
theorem objects_at : graph.objects.val[0]? = some one ∧ graph.objects.val[1]? = some two := by
  rw [show graph.objects.val = [one, two] from Slice.from_val _ _]; exact ⟨rfl, rfl⟩
theorem keep1_ : keep1.val = [true, true, true] := alloc.vec.Vec.from_val _ _
theorem keep2_ : keep2.val = [true, true, true, true] := alloc.vec.Vec.from_val _ _
theorem role1_ : role1.val = [none, none, some (led 0x80000002#u32)] := alloc.vec.Vec.from_val _ _
theorem role2_ : role2.val = [some (led 0x80000000#u32), some (.Associative 0#u32), some (.Associative 0#u32), some (.Associative 0#u32)] := alloc.vec.Vec.from_val _ _

/-- The sections of an object that go with others, as `Walk::new` lists them. -/
structure Listed (o : Std.Usize) (rows : Slice (Std.U32 × Std.U32)) : Prop where
  built : ∀ kept roles, graph.kept.val[o.val]? = some kept → graph.roles.val[o.val]? = some roles → ∃ r, walk.children kept.deref roles.deref = ok r ∧ rows = r.deref
  sorted : Sorted rows.val
  inside : ∀ p ∈ rows.val, o.val = 0 ∧ p.2.val < 3 ∨ o.val = 1 ∧ p.2.val < 4

theorem listed : ∃ rows : Std.Usize → Slice (Std.U32 × Std.U32), ∀ o, Listed o (rows o) := by
  suffices all : ∀ o, ∃ r, Listed o r from ⟨fun o => (all o).choose, fun o => (all o).choose_spec⟩
  intro o
  by_cases h0 : o.val = 0
  · obtain ⟨r, run, inside⟩ := children_returns (kept := keep1.deref) (roles := role1.deref) (by simp [alloc.vec.Vec.deref, keep1_, role1_]) (by simp [alloc.vec.Vec.deref, role1_])
    refine ⟨r.deref, fun kept roles hk hr => ?_, by simpa [alloc.vec.Vec.deref] using (PeWalkRows.rows_exact run).1, fun p mem => .inl ⟨h0, ?_⟩⟩
    · rcases kept_ hk with ⟨_, rfl⟩ | ⟨e, _⟩
      · rcases roles_ hr with ⟨_, rfl⟩ | ⟨e, _⟩
        · exact ⟨r, run, rfl⟩
        · omega
      · omega
    · simpa [alloc.vec.Vec.deref, role1_] using inside p (by simpa [alloc.vec.Vec.deref] using mem)
  by_cases h1 : o.val = 1
  · obtain ⟨r, run, inside⟩ := children_returns (kept := keep2.deref) (roles := role2.deref) (by simp [alloc.vec.Vec.deref, keep2_, role2_]) (by simp [alloc.vec.Vec.deref, role2_])
    refine ⟨r.deref, fun kept roles hk hr => ?_, by simpa [alloc.vec.Vec.deref] using (PeWalkRows.rows_exact run).1, fun p mem => .inr ⟨h1, ?_⟩⟩
    · rcases kept_ hk with ⟨e, _⟩ | ⟨_, rfl⟩
      · omega
      · rcases roles_ hr with ⟨e, _⟩ | ⟨_, rfl⟩
        · omega
        · exact ⟨r, run, rfl⟩
    · simpa [alloc.vec.Vec.deref, role2_] using inside p (by simpa [alloc.vec.Vec.deref] using mem)
  · refine ⟨slice [], fun kept roles hk _ => ?_, by rw [slice, Slice.from_val]; exact .nil, fun p mem => by rw [slice, Slice.from_val] at mem; cases mem⟩
    rcases kept_ hk with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

def setting (rows : Std.Usize → Slice (Std.U32 × Std.U32)) : Setting Unit (List Std.Usize) := ⟨graph, PeWalkCases.numbers, indices, indices, rows, leads⟩

variable {rows : Std.Usize → Slice (Std.U32 × Std.U32)}

theorem no_ids (o : Std.Usize) : idsOf graph o = none := by
  show ((vec [] : alloc.vec.Vec (Option (Slice Std.U32))).val[o.val]?).join = none
  rw [show (vec [] : alloc.vec.Vec (Option (Slice Std.U32))).val = [] from Slice.from_val _ _]; rfl

theorem to_f : bald_pe_gc_bindings.Bindings.resolve bindings (slice [102#u8]) = ok (some r10) := resolves (v := 0#u32) (by rw [slice, Slice.from_val]; rfl) no_history
theorem to_g : bald_pe_gc_bindings.Bindings.resolve bindings (slice [103#u8]) = ok (some r02) := resolves (v := 0#u32) (by rw [slice, Slice.from_val]; rfl) no_history

/-- The search goes on with the fallback of a weak name. -/
theorem to_w : bald_pe_gc_bindings.Bindings.resolve bindings (slice [119#u8]) = ok (some r10) :=
  at_twice (m := slice [102#u8]) (by forward [bindings, slice, vec, calls]) (by forward [bindings, r10, slice, vec, calls])

/-- What Bald reads for a row of the symbols, and the row of the claim. -/
inductive Named : Nat → Nat → bald_coff.CoffObject (σ := Unit) → bald_coff_types.Symbol → PeLink.Symbol → Slice Std.U8 → Ref → Prop
  | s : Named 0 0 one (symbol 115 1 2) PeWalkLink.s name_s r00
  | f : Named 0 1 one (symbol 102 0 2) PeWalkLink.f (slice [102#u8]) r10
  | g : Named 0 2 one (symbol 103 3 2) PeWalkLink.g (slice [103#u8]) r02
  | w : Named 0 3 one (symbol 119 0 105) PeWalkLink.w (slice [119#u8]) r10
  | f' : Named 1 0 two (symbol 102 1 2) PeWalkLink.f' (slice [102#u8]) r10

theorem Named.right {o i : Nat} {object y x n m} (h : Named o i object y x n m) : (i ≠ 3 → y.storage_class.val = 2) ∧ bald_coff.CoffObject.symbol_name object y = ok n ∧
    bald_pe_gc_bindings.Bindings.resolve bindings n = ok (some m) ∧ x.isGlobal = true ∧ PeParts.spelled n.val = x.name ∧ graph.objects.val[o]? = some object ∧ m ∈ all := by
  cases h with
  | s => exact ⟨fun _ => rfl, rfl, to_s, rfl, by rw [name_s, slice, Slice.from_val]; decide, objects_at.1, by decide⟩
  | f => exact ⟨fun _ => rfl, rfl, to_f, rfl, by rw [slice, Slice.from_val]; decide, objects_at.1, by decide⟩
  | g => exact ⟨fun _ => rfl, rfl, to_g, rfl, by rw [slice, Slice.from_val]; decide, objects_at.1, by decide⟩
  | w => exact ⟨fun no => absurd rfl no, rfl, to_w, rfl, by rw [slice, Slice.from_val]; decide, objects_at.1, by decide⟩
  | f' => exact ⟨fun _ => rfl, rfl, to_f, rfl, by rw [slice, Slice.from_val]; decide, objects_at.2, by decide⟩

theorem Named.symbol {o i : Nat} {object y x n m} (h : Named o i object y x n m) : object.symbols[i]? = some y := by cases h <;> rfl

theorem named_ {o i : Nat} {object} {y : bald_coff_types.Symbol} (at_ : graph.objects.val[o]? = some object) (is : object.symbols[i]? = some y) : ∃ x n m, Named o i object y x n m := by
  rcases objects_ at_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · match i with
    | 0 => cases is; exact ⟨_, _, _, .s⟩
    | 1 => cases is; exact ⟨_, _, _, .f⟩
    | 2 => cases is; exact ⟨_, _, _, .g⟩
    | 3 => cases is; exact ⟨_, _, _, .w⟩
    | _+4 => cases is
  · match i with
    | 0 => cases is; exact ⟨_, _, _, .f'⟩
    | _+1 => cases is

theorem Named.leads {o i : Std.Usize} {object y x n m} (h : Named o.val i.val object y x n m) : leads (.symbol o i) = some m := by
  show (match o.val, i.val with
    | 0, 0 => some r00
    | 0, 1 => some r10
    | 0, 2 => some r02
    | 0, 3 => some r10
    | 1, 0 => some r10
    | _, _ => none) = _
  generalize o.val = a at h
  generalize i.val = b at h
  cases h <;> rfl

theorem good (h : ∀ o, Listed o (rows o)) : (setting rows).Good where
  names := {
    by_id := fun oi object ids index k r _ none_ is _ => by
      cases (no_ids oi).symm.trans none_
      cases ok_injective is
    by_symbol := fun oi object index y n r at_ is called run => by
      obtain ⟨x, n', m, h⟩ := named_ at_ (ok_injective is)
      obtain ⟨_, called', run', _⟩ := h.right
      cases ok_injective (called'.symm.trans called)
      cases ok_injective (run'.symm.trans run)
      exact h.leads }
  yields n := by
    show Yields PeWalkCases.numbers (indices n) (indices n)
    induction indices n with
    | nil => exact .nil rfl
    | cons i is ih => exact .cons rfl ih
  sorted o := (h o).sorted

theorem mem_all {m : Ref} (h : m.object.val = 0 ∧ m.section.val < 3 ∨ m.object.val = 1 ∧ m.section.val < 4) : m ∈ all := by
  obtain ⟨o, n⟩ := m
  have same {a b : Std.U32} {o' n' : Std.U32} (h : a.val = o'.val) (h' : b.val = n'.val) : (⟨a, b⟩ : Ref) = ⟨o', n'⟩ := by rw [UScalar.eq_of_val_eq h, UScalar.eq_of_val_eq h']
  dsimp only at h
  have cases_ :
      o.val = 0 ∧ n.val = 0 ∨ o.val = 0 ∧ n.val = 1 ∨ o.val = 0 ∧ n.val = 2 ∨ o.val = 1 ∧ n.val = 0 ∨ o.val = 1 ∧ n.val = 1 ∨
        o.val = 1 ∧ n.val = 2 ∨ o.val = 1 ∧ n.val = 3 := by omega
  rcases cases_ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [show (⟨o, n⟩ : Ref) = r00 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r01 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r02 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r10 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r11 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r12 from same a b]; decide
  · rw [show (⟨o, n⟩ : Ref) = r13 from same a b]; decide

theorem all_mem {m : Ref} (h : m ∈ all) : m.object.val = 0 ∧ m.section.val < 3 ∨ m.object.val = 1 ∧ m.section.val < 4 := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem wide (m : Ref) : (object m).val = m.object.val := (at_numbers (m := m) rfl rfl).1

/-- Each relocation has its symbol. -/
theorem index_ {m : Ref} {object_} (at_ : graph.objects.val[m.object.val]? = some object_) {i} (mem : i ∈ indices m) : i.val ≠ 3 ∧ ∃ y : bald_coff_types.Symbol, object_.symbols[i.val]? = some y := by
  unfold indices at mem
  rcases objects_ at_ with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  all_goals first | (subst mem; first | exact ⟨by decide, _, rfl⟩ | omega)

theorem graph_small (h : ∀ o, Listed o (rows o)) : Small (setting rows) all where
  there n mem := by
    rw [wide]
    rcases all_mem mem with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact ⟨_, _, objects_at.1, rfl⟩
    · exact ⟨_, _, objects_at.2, rfl⟩
  names n mem o at_ i hi := by
    rw [wide] at at_
    obtain ⟨no, y, hy⟩ := index_ at_ hi
    obtain ⟨x, t, m, h⟩ := named_ at_ hy
    obtain ⟨two_, called, run, _, _, _, known⟩ := h.right
    exact ⟨y, t, some m, congrArg ok hy, two_ no, called, run, fun _ e => by cases e; exact known⟩
  ids n _ := no_ids _
  children n mem p c hc := by
    have inside := (h (object n)).inside _ hc
    obtain ⟨m, ref, ho, hn⟩ := ref_ok (o := object n) (t := UScalar.cast .Usize c) (object_lt n) (by have := c.hBounds; simp; scalar_tac)
    refine ⟨m, ref, mem_all ?_⟩
    have a := (at_numbers (m := m) rfl rfl).1.symm.trans ho
    have b := (at_numbers (m := m) rfl rfl).2.symm.trans hn
    have : (UScalar.cast .Usize c : Std.Usize).val = c.val := by simp
    dsimp only at inside
    omega

/-! ## The names -/

/-- What Bald's tables say, by the names of the claim. -/
def tables : PeLink.Meaning.Lookup where
  definition n := (bindings.definitions.names (n.toList.map Char.toNat)).map fun d => match d with
    | .Section m _ => some (PeBindSearch.place m)
    | _ => none
  weak n := if n = "w" then some "f" else none
  imported _ := false
  alternate _ := none

theorem open_ {n : String} (h : tables.definition n = none) (other : n ≠ "w") : tables.Open n := ⟨h, ite_eq_right other, rfl⟩

theorem bytes_ (l : List Std.U8) : (PeParts.spelled l).toList.map Char.toNat = l.map (·.val) := by
  simp only [PeParts.spelled, String.toList_ofList, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  have small : b.val < 256 := by have := b.hBounds; simpa using this
  show (Char.ofNat b.val).toNat = b.val
  rw [Char.toNat_ofNat, ite_eq_left (Or.inl (by omega))]

theorem empty_ {V : Type} {n : Slice Std.U8} {o} (h : PeBindSearch.inNames (V := V) ⟨[]⟩ n = ok o) : o = none := by
  have none_ : PeBindSearch.inNames (V := V) ⟨[]⟩ n = ok none := by forward [PeBindSearch.inNames]
  exact (ok_injective (none_.symm.trans h)).symm

theorem one_entry (k v n : Slice Std.U8) : PeBindSearch.inNames ⟨[(k, v)]⟩ n = ok (if n = k then some v else none) := by
  have spec := std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) ⟨[(k, v)]⟩ n id
    (fun _ _ => rfl) (PeBindRows.compares n)
  refine spec.trans (congrArg ok ?_)
  by_cases is : n = k <;> simp [is]

theorem tables_ : PeBindSearch.Tables bindings tables where
  definition n o h := by
    have h : bindings.definitions.names (n.val.map (·.val)) = o := ok_injective h
    have is : tables.definition (PeParts.spelled n.val) = o.map fun d => match d with
      | .Section m _ => some (PeBindSearch.place m)
      | _ => none := by
      show (bindings.definitions.names ((PeParts.spelled n.val).toList.map Char.toNat)).map _ = _
      rw [bytes_, h]
    cases o with
    | none => exact is
    | some d =>
      intro r run
      rw [is]
      have : ∃ m v, d = .Section m v := by
        simp only [bindings] at h
        split at h <;> cases h <;> exact ⟨_, _, rfl⟩
      obtain ⟨m, v, rfl⟩ := this
      rw [PeBindRows.section_exact no_history run]
      rfl
  weak n o h := by
    rw [ok_injective ((one_entry _ _ _).symm.trans h).symm]
    show (if PeParts.spelled n.val = "w" then some "f" else none) = _
    by_cases is : n = slice [119#u8]
    · subst is
      rw [ite_eq_left rfl, slice, Slice.from_val]
      decide
    · rw [ite_eq_right is, ite_eq_right fun e : PeParts.spelled n.val = "w" => is ((Slice.eq_iff _ _).mpr (SpelledOrder.spelled_inj (e.trans (by rw [slice, Slice.from_val]; decide))))]
      rfl
  alternate n o h := by rw [empty_ h]; rfl
  pointer p n o _ h := by rw [empty_ h]; rfl
  code n o _ h := by rw [empty_ h]; rfl

theorem says_s : tables.definition "s" = some (some (0, 0)) := rfl
theorem says_f : tables.definition "f" = some (some (1, 0)) := rfl
theorem says_g : tables.definition "g" = some (some (0, 2)) := rfl

/-- The search ends for every name. -/
theorem ends_ : ∀ n : String, ∃ i r, tables.Leads i n r := by
  intro n
  induction h : n.length using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    cases is : tables.definition n with
    | some r => exact ⟨0, r, .stop (.definition is)⟩
    | none =>
      by_cases weak : n = "w"
      · subst weak
        exact ⟨1, _, .go (.weak is rfl) (.stop (.definition says_f))⟩
      by_cases pre : ∃ p, n = "__imp_" ++ p
      · obtain ⟨p, rfl⟩ := pre
        obtain ⟨i, r, rest⟩ := ih p.length (by rw [← h, String.length_append]; exact Nat.lt_add_of_pos_left (by decide)) p rfl
        exact ⟨i+1, r, .go (.pointer (open_ is weak) rfl) rest⟩
      · exact ⟨0, none, .stop (.nothing (open_ is weak) rfl fun p e => pre ⟨p, e⟩)⟩

theorem finds_ : ∃ names : String → Option (Nat × Nat), ∀ n, tables.Finds n (names n) :=
  ⟨fun n => (ends_ n).choose_spec.choose, fun n => .inl ⟨_, (ends_ n).choose_spec.choose_spec⟩⟩

/-- Bald's tables define all names of the link but the weak one. -/
theorem defined_ {n : String} {h} (is : selected.names n = some h) (no : tables.definition n = none) : n = "w" := by
  simp only [selected] at is
  split at is
  · assumption
  split at is
  · next e => subst e; cases no
  split at is
  · next e => subst e; cases no
  split at is
  · next e => subst e; cases no
  · cases is
theorem no_name {n : String} (is : tables.definition n = none) (other : n ≠ "w") (plain : "__imp_".toList.isPrefixOf n.toList = false) : tables.Finds n none :=
  .inl ⟨0, .stop (.nothing (open_ is other) rfl fun p e => by
    rw [e, String.toList_append] at plain
    simp at plain)⟩

/-! ## The walk -/

open Classical in
/-- What the model of the walk has. -/
noncomputable def walked (names : String → Option (Nat × Nat)) (jobs : List (Job Seen)) : Walked where
  chosen o n := o == 0 && n < 3 || o == 1 && n < 4
  reached o n := decide (∃ m, At m o n ∧ Reached Seen.log [r00, r01] jobs m)
  root o n := o == 0 && n < 2
  parent o n := if o = 1 ∧ 0 < n ∧ n < 4 then some 0 else none
  spared _ _ := false
  «name» := names
  asked := asked.map fun n => PeParts.spelled n.val

variable {names : String → Option (Nat × Nat)} {jobs : List (Job Seen)}

theorem asked_ : asked.map (fun n => PeParts.spelled n.val) = ["s", "_tls_used", "_load_config_used"] := by
  simp only [asked, List.map_cons, List.map_nil, name_s, threads, config, slice, Slice.from_val]
  decide

theorem walks (finds : ∀ n, tables.Finds n (names n)) : PeWalkLink.Walks (walked names jobs) where
  chosen o n := by simp [walked]
  root o n := by simp [walked]
  parent o n p := by
    show (if o = 1 ∧ 0 < n ∧ n < 4 then some 0 else none) = some p ↔ _
    split
    · next h => simp [h, eq_comm]
    · next h => simp only [reduceCtorEq, false_iff]; exact fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩
  spared _ _ := rfl
  asked := asked_
  s := (finds _).unique (.inl ⟨0, .stop (.definition says_s)⟩)
  f := (finds _).unique (.inl ⟨0, .stop (.definition says_f)⟩)
  others := ⟨(finds _).unique (no_name rfl (by decide) (by decide)), (finds _).unique (no_name rfl (by decide) (by decide))⟩

/-- The relocations of the claim are for the symbols that Bald's are for. -/
theorem same_ {m : Ref} {o n : Nat} {b : PeLink.ObjectFile} {s : PeLink.Section} {y : PeLink.Symbol} (ho : m.object.val = o) (hn : m.section.val = n)
    (hb : selected.file o = some b) (hs : b.sections[n]? = some s) {q : PeLink.Fixup} (mem : q ∈ s.fixups.toList) (hy : b.symbols[q.target]? = some y) :
    ∃ i ∈ indices m, i.val ≠ 3 ∧ ∃ object y' t u, Named o i.val object y' y t u := by
  have at_ := PeWalkLink.at_ hb hs
  subst ho hn
  generalize e : m.object.val = a at *
  generalize e' : m.section.val = c at *
  generalize e2 : a+1 = a' at at_
  cases at_ with
  | spare | function | unwind => cases mem
  | code =>
    cases List.mem_singleton.mp mem
    obtain rfl : a = 0 := by omega
    cases hy
    exact ⟨1#usize, by simp [indices, e, e'], by decide, _, _, _, _, .f⟩
  | list =>
    cases List.mem_singleton.mp mem
    obtain rfl : a = 0 := by omega
    cases hy
    exact ⟨0#usize, by simp [indices, e, e'], by decide, _, _, _, _, .s⟩
  | member =>
    cases List.mem_singleton.mp mem
    obtain rfl : a = 1 := by omega
    cases hy
    exact ⟨0#usize, by simp [indices, e, e'], by decide, _, _, _, _, .f'⟩
  | row =>
    obtain rfl : a = 1 := by omega
    have mem : q ∈ [⟨0, 3, 0, 0⟩, ⟨4, 3, 0, 8⟩, ⟨8, 3, 0, 0⟩] := mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> cases hy <;> exact ⟨0#usize, by simp [indices, e, e'], by decide, _, _, _, _, .f'⟩

theorem reads (h : ∀ o, Listed o (rows o)) : Reads (setting rows) selected (walked names jobs) where
  fields m o n b s y at_ hb hs q mem hy := by
    obtain ⟨i, hi, no, object_, y', t, u, h⟩ := same_ ((wide m).symm.trans at_.1) ((at_numbers (m := m) rfl rfl).2.symm.trans at_.2) hb hs mem hy
    obtain ⟨two_, called, run, global, spells, there, _⟩ := h.right
    have there : graph.objects.val[(object m).val]? = some object_ := by rw [at_.1]; exact there
    have is : object_.symbols[i.val]? = some y' := h.symbol
    refine ⟨i, hi, ⟨⟨object_, y', none, there, congrArg ok is, by rw [show idsOf (setting rows).graph (object m) = none from no_ids _]; rfl, fun _ _ => .inl (two_ no),
      fun no => by rw [global] at no; cases no⟩, fun _ k edge => ?_⟩⟩
    cases edge with
    | id known has =>
      cases (no_ids _).symm.trans known
      cases ok_injective has
    | shared =>
      refine ⟨t, spells, run.trans (congrArg ok ?_)⟩
      rw [← at_.1] at h
      exact h.leads.symm
  chosen o t is := by
    rcases (by simpa [walked] using is : o.val = 0 ∧ t < 3 ∨ o.val = 1 ∧ t < 4) with ⟨e, lt⟩ | ⟨e, lt⟩ <;> rw [e]
    · refine ⟨_, kept_at.1, ?_⟩
      rw [keep1_]
      match t with
      | 0 | 1 | 2 => rfl
      | _+3 => omega
    · refine ⟨_, kept_at.2, ?_⟩
      rw [keep2_]
      match t with
      | 0 | 1 | 2 | 3 => rfl
      | _+4 => omega
  small o n is := by
    have : o = 0 ∧ n < 3 ∨ o = 1 ∧ n < 4 := by simpa [walked] using is
    omega
  parents o n := by
    show (if o.val = 1 ∧ 0 < n ∧ n < 4 then some 0 else none) = ((graph.roles.val[o.val]?.bind fun roles => roles.val[n]?).bind PeWalkRows.parent?).map (·.val)
    rw [show graph.roles.val = [role1, role2] from Slice.from_val _ _]
    match o.val with
    | 0 =>
      show _ = ((role1.val[n]?).bind _).map _
      rw [role1_]
      match n with
      | 0 | 1 | 2 => rfl
      | _+3 => simp
    | 1 =>
      show _ = ((role2.val[n]?).bind _).map _
      rw [role2_]
      match n with
      | 0 | 1 | 2 | 3 => rfl
      | _+4 => simp
    | _+2 => simp
  built o kept roles hk hr := (h o).built kept roles hk hr

theorem indexed {l : List (List Std.U8)} {si : Std.Usize} {t} (at_ : l[si.val]? = some t) (small : t.length ≤ Std.Usize.max) {object : Object} (is : object.titles = l) :
    title object si.val = ok (.from t small) := by
  unfold title
  rw [is, at_]
  simp [small]

theorem not_final (o : bald_coff.CoffObject (σ := Unit)) (k : Std.Usize) (h : bald_pe_comdat.are_final o k = ok true) : False := by cases ok_injective h

theorem read1 : PeWalkRoles.Read one noted1.val first where
  count k h := by cases ok_injective h; exact size (by decide)
  small := by decide
  flags si s h := by
    show ok (!([0, 1].contains si.val)) = _
    generalize si.val = n at h
    match n with
    | 0 | 1 | 2 => cases h; rfl
    | _+3 => simp [PeWalkLink.first] at h
  names si s h := by
    have : ∃ t, one.titles[si.val]? = some t ∧ t.length < 20 ∧ PeParts.spelled t = s.name := by
      generalize si.val = n at h
      match n with
      | 0 | 1 | 2 => cases h; exact ⟨_, rfl, by decide, by decide⟩
      | _+3 => simp [PeWalkLink.first] at h
    obtain ⟨t, at_, small, is⟩ := this
    exact ⟨_, indexed at_ (by scalar_tac) rfl, by rw [Slice.from_val]; exact is⟩
  comdats d mem := by
    rw [noted1, slice, Slice.from_val] at mem
    cases List.mem_singleton.mp mem
    exact ⟨_, _, rfl, by decide, rfl⟩
  groups n s c h is := by
    rw [noted1, slice, Slice.from_val]
    match n with
    | 0 | 1 => cases h; cases is
    | 2 => cases h; cases is; exact ⟨_, .head _, rfl, fun p e => by (cases e), fun _ => by decide⟩
    | _+3 => simp [PeWalkLink.first] at h
  unled d mem s h no := by
    rw [noted1, slice, Slice.from_val] at mem
    cases List.mem_singleton.mp mem
    cases h
    cases (no.2 _ rfl).1
  lto := ⟨fun _ _ h => (ok_injective h).symm, fun _ _ h => (ok_injective h).symm⟩
  final k h := (not_final _ _ h).elim

theorem read2 : PeWalkRoles.Read two noted2.val second where
  count k h := by cases ok_injective h; exact size (by decide)
  small := by decide
  flags si s h := by
    show ok (!([].contains si.val)) = _
    generalize si.val = n at h
    match n with
    | 0 | 1 | 2 | 3 => cases h; rfl
    | _+4 => simp [second] at h
  names si s h := by
    have : ∃ t, two.titles[si.val]? = some t ∧ t.length < 20 ∧ PeParts.spelled t = s.name := by
      generalize si.val = n at h
      match n with
      | 0 | 1 | 2 | 3 => cases h; exact ⟨_, rfl, by decide, by decide⟩
      | _+4 => simp [second] at h
    obtain ⟨t, at_, small, is⟩ := this
    exact ⟨_, indexed at_ (by scalar_tac) rfl, by rw [Slice.from_val]; exact is⟩
  comdats d mem := by
    rw [noted2, slice, Slice.from_val] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide, rfl⟩
  groups n s c h is := by
    rw [noted2, slice, Slice.from_val]
    match n with
    | 0 => cases h; cases is; exact ⟨_, .head _, rfl, fun p e => by (cases e), fun _ => by decide⟩
    | 1 => cases h; cases is; exact ⟨_, .tail _ (.head _), rfl, fun p e => by cases e; exact ⟨rfl, by decide⟩, fun no => absurd rfl (no 0)⟩
    | 2 => cases h; cases is; exact ⟨_, .tail _ (.tail _ (.head _)), rfl, fun p e => by (cases e), fun _ => by decide⟩
    | 3 => cases h; cases is; exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl, fun p e => by cases e; exact ⟨rfl, by decide⟩, fun no => absurd rfl (no 0)⟩
    | _+4 => simp [second] at h
  unled d mem s h no := by
    rw [noted2, slice, Slice.from_val] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> cases h
    · cases (no.2 _ rfl).1
    · exact absurd rfl ((no.2 _ rfl).2 0)
    -- The key of the group is the section, whose name the group has.
    · intro si t e ht _ _ c ⟨T, inst, fallback, fallback', note, note', _, run⟩
      obtain rfl : si = 2#usize := UScalar.eq_of_val_eq e
      have is : c = led 0x80000002#u32 := by
        have made : bald_pe_comdat.led inst two (definition 2#u32 2#u8 0#u8) fallback note = ok (.Ok (led 0x80000002#u32), fallback, note) := by
          forward [definition, ↓top, or2, massert, calls, led]
        have := (made.symm.trans run)
        cases ok_injective this
        rfl
      subst is
      show (do let s ← bald_pe_comdat.Key.name 0x80000002#u32 two; core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t) = _
      have name_ : bald_pe_comdat.Key.name 0x80000002#u32 two = ok t := by
        have set : (0x80000002#u32 &&& 0x80000000#u32 != 0#u32) = true := by decide
        have clear : (UScalar.cast .Usize (0x80000002#u32 &&& ~~~0x80000000#u32) : Std.Usize) = 2#usize := by
          rw [show 0x80000002#u32 &&& ~~~0x80000000#u32 = 2#u32 from by decide]
          exact UScalar.eq_of_val_eq (by simp)
        unfold bald_pe_comdat.Key.name
        rw [top]
        simp only [bind_ok, bind_tc_ok, lift, set, clear, ite_true]
        exact ht
      rw [name_, bind_tc_ok, core.slice.cmp.PartialEqSlice.eq_u8]
      simp
    · exact absurd rfl ((no.2 _ rfl).2 0)
  lto := ⟨fun _ _ h => (ok_injective h).symm, fun _ _ h => (ok_injective h).symm⟩
  final k h := (not_final _ _ h).elim

theorem leaves_same (role : Option bald_pe_comdat.Comdat) : Leaves role role := ⟨id, rfl⟩

theorem graded : Graded (setting rows) (walked names jobs) selected link kept where
  object f i o n s is _ := by
    have leaves {l : List (Option bald_pe_comdat.Comdat)} : ∀ (k : Nat) role role', l[k]? = some role → l[k]? = some role' → Leaves role role' :=
      fun _ _ _ h h' => by cases h.symm.trans h'; exact leaves_same _
    rcases PeWalkLink.bare is with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨0#usize, one, keep1, role1, first, rfl, by decide, objects_at.1, kept_at.1, roles_at.1, by rw [keep1_]; rfl, by rw [keep1_, role1_]; rfl, rfl, rfl,
        PeWalkLink.suffixed1, Unit, noteless, (), noted1, role1, roles1, read1, rfl, leaves⟩
    · exact ⟨1#usize, two, keep2, role2, second, rfl, by decide, objects_at.2, kept_at.2, roles_at.2, by rw [keep2_]; rfl, by rw [keep2_, role2_]; rfl, rfl, rfl,
        PeWalkLink.suffixed2, Unit, noteless, (), noted2, role2, roles2, read2, rfl, leaves⟩

theorem began : Began (setting rows) (if link.options.bfd then some false else none) asked [r00, r01] where
  ran := by
    have two_ : (vec [r00, r01] : alloc.vec.Vec Ref).val = [r00, r01] := alloc.vec.Vec.from_val _ _
    refine ⟨vec [r00, r01], vec [r00, r01], two_, fun o object kept roles ho hk hr => ?_, List (Slice Std.U8), List Ref, PeWalkCases.texts, reach, fun r u => u ∈ r, asked, [r00, r01],
      fun r t b r' run => ?_, .cons rfl (.cons rfl (.cons rfl (.nil rfl))), fun u h => by rw [two_]; exact h, queue_⟩
    · rcases objects_ ho with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases kept_ hk with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;> rcases roles_ hr with ⟨e'', rfl⟩ | ⟨e'', rfl⟩ <;> try omega
      · obtain rfl : o = 0#usize := UScalar.eq_of_val_eq e
        exact ⟨Unit, PeWalkCases.never, (), _, sections1, fun _ h => h⟩
      · obtain rfl : o = 1#usize := UScalar.eq_of_val_eq e
        exact ⟨Unit, PeWalkCases.never, (), _, sections2, fun _ h => by rw [show (vec [] : alloc.vec.Vec Ref).val = [] from Slice.from_val _ _] at h; cases h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_injective run)
      by_cases mem : t ∈ r
      · exact ⟨fun _ => mem, fun u h => .inl (by simpa [mem] using h)⟩
      · exact ⟨fun no => by simp [mem] at no, fun u h => by simpa [mem, or_comm] using h⟩

theorem asks : Asks link asked where
  fixed := ⟨name_s, .make 3#usize asked rfl, fixed_, fun n h => by rwa [show (Array.make 3#usize asked rfl).val = asked from Array.from_val _ _] at h,
    fun n is => by cases is; rw [name_s, slice, Slice.from_val]; decide⟩
  exports a mem := by rw [PeWalkLink.asked_] at mem; cases mem
  helper no := absurd rfl no

theorem rows_ {stays} : tables.Fits selected stays where
  definition n h r d is inside there := by
    simp only [selected] at is
    split at is
    · next e => subst e; cases there
    split at is
    · next e => subst e; cases is; cases inside; exact .inl (Option.some.inj (there.symm.trans says_g))
    split at is
    · next e => subst e; cases is; cases inside; exact .inl (Option.some.inj (there.symm.trans says_f))
    split at is
    · next e => subst e; cases is; cases inside; exact .inl (Option.some.inj (there.symm.trans says_s))
    · cases is
  weak := PeLink.Meaning.Lookup.weak_rows PeWalkLink.fits PeWalkLink.real fun n m _ weak _ => by
    simp only [tables] at weak
    split at weak
    · next e => subst e; cases weak; exact ⟨_, _, _, _, _, _, PeWalkLink.weakly, rfl, PeWalkLink.met _ _⟩
    · cases weak
  alternate _ _ _ _ _ _ _ no := by cases no
  imported _ _ _ _ _ _ _ no := by cases no
  nothing n h r is _ no _ := by
    obtain rfl := defined_ is no.definition
    cases no.weak
  ends n h r is _ := by
    cases there : tables.definition n with
    | none => obtain rfl := defined_ is there; exact .inr ⟨1, _, .go (.weak there rfl) (.stop (.definition says_f))⟩
    | some d => exact .inr ⟨0, d, .stop (.definition there)⟩
  cells n is := by
    simp only [selected] at is
    split at is
    · cases is
    split at is
    · cases is
    split at is
    · cases is
    split at is <;> cases is

/-- **Bald keeps all that this link needs**, by its own walk. -/
theorem keeps_all : PeLink.Meaning.Keeps link kept := by
  obtain ⟨rows, h⟩ := listed
  obtain ⟨names, finds⟩ := finds_
  obtain ⟨j, scope⟩ := scope_exists (good h) (graph_small h) (start := [r00, r01]) (by decide) (by decide) (by decide)
  have walks : PeWalkLink.Walks (walked names [j]) := walks finds
  exact (walk_keeps (good h) (fun o => logged [r00, r01] o) scope (reads h) began asks (counts := PeWalkLink.counts) (fun o n => by simp [walked])
    (fun o n => by
      constructor
      · intro is
        obtain ⟨rfl, lt⟩ := (walks.root o n).mp is
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨r00, .head _, at_numbers rfl rfl⟩
        · exact ⟨r01, .tail _ (.head _), at_numbers rfl rfl⟩
      · rintro ⟨m, mem, at_⟩
        have ho := (wide m).symm.trans at_.1
        have hn := (at_numbers (m := m) rfl rfl).2.symm.trans at_.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> subst ho hn <;> rfl)
    rfl tables_ finds rows_ graded rfl (PeWalkLink.chosen' walks) (fun _ _ _ _ _ _ _ _ => .inr rfl) (PeWalkLink.functions walks) (fun _ _ _ _ _ _ _ => rfl)
    (PeWalkLink.whole _) (PeWalkLink.planned walks) PeWalkLink.fits PeWalkLink.marks PeWalkLink.plain PeWalkLink.ends PeWalkLink.known PeWalkLink.apart PeWalkLink.means
    PeWalkLink.rowed).1

/-- **The call in the first object is noted**, for the plan of imports: its section is reached, and one worker noted the symbol of its relocation. -/
theorem refers : ∃ (rows : Std.Usize → Slice (Std.U32 × Std.U32)) (jobs : List (Job Seen)) (o i : Std.Usize), Scope (setting rows) (marks [r00, r01]) Seen.log [r00, r01] jobs ∧
    o.val = 0 ∧ Row (setting rows) o i PeWalkLink.f ∧ ∃ j ∈ jobs, (o, i) ∈ j.last.noted := by
  obtain ⟨rows, h⟩ := listed
  obtain ⟨names, _⟩ := finds_
  obtain ⟨j, scope⟩ := scope_exists (good h) (graph_small h) (start := [r00, r01]) (by decide) (by decide) (by decide)
  have there : (walked names [j]).reached 0 0 = true := by simpa [walked] using ⟨r00, at_numbers rfl rfl, .inl (.head _)⟩
  obtain ⟨o, i, ho, row, noted⟩ := walk_refers (good h) (fun o => logged [r00, r01] o) scope (reads (names := names) (jobs := [j]) h) (fun o n => by simp [walked])
    (o := 0) (n := 0) (b := PeWalkLink.first) (s := PeWalkLink.code) rfl rfl there (q := ⟨4, 4, 1, 0⟩) (.head _) (y := PeWalkLink.f) rfl
  exact ⟨rows, [j], o, i, scope, ho, row, noted⟩

#print axioms keeps_all
#print axioms refers
end PeWalkExample
