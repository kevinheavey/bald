import MachoRelocSites
import MachoKnown
import MachoRelocNames

/-! What Bald's tables say of a symbol that a relocation names, in the words of `MachoRelocNames.Symbol`. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink.Reloc (Context Resolved Reach)
namespace MachoRelocLookups
open MachoTargets (Info Entry external number extern_is number_is entry entry_is Filed type shared at_vec at_slice)
open MachoKnown MachoRelocSites
set_option linter.unusedSimpArgs false

abbrev Names := bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError

/-- The part of the context that finds addresses. -/
def targets (C : RelocContext) : bald_macho_reloc_target.RelocTargetContext :=
  ⟨C.out_secs,C.placements,C.objects,C.object_names,C.globals,C.demangle⟩

/-- Every table lists its names once. -/
structure Tidy (C : RelocContext) : Prop where
  globals : Filed C.globals
  stub : Filed C.imports.stub
  got : Filed C.imports.got
  weak_stub : Filed C.imports.weak_stub
  objc_stub : Filed C.imports.objc_stub
  tlv : Filed C.imports.tlv
  local_got : Filed C.imports.local_got
  known : ∀ K ∈ C.known, Tells K (targets C)

/-- The symbol is defined in its own object and no other object sees it. -/
def Own (y : Entry) : Prop := (type y = 7 ∨ type y = 1) ∧ ¬shared y

instance (y : Entry) : Decidable (shared y) := inferInstanceAs (Decidable (y.n_type.val % 2 = 1))
instance (y : Entry) : Decidable (Own y) := inferInstanceAs (Decidable ((_ ∨ _) ∧ _))
instance : DecidableEq bald_macho_ids.InputSymbolId := fun a b =>
  decidable_of_iff (a.object = b.object ∧ a.symbol = b.symbol) ⟨fun h => by cases a; cases b; simp_all,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

/-- A cell for a symbol: its own, or that of its name. -/
def cell (names : bald_macho_name_map.NameMap Std.U64) (own : std.collections.hash.map.HashMap bald_macho_ids.InputSymbolId Std.U64)
    (o : bald_macho_ids.ObjectId) (i : Std.U32) (y : Entry) (id : bald_macho_names.NameId) : Option Std.U64 :=
  if Own y then (own.entries.find? fun e => decide ((⟨o,i⟩ : bald_macho_ids.InputSymbolId) = e.1)).map Prod.snd else entry names id

/-- A stub for a name that other objects see. -/
def stub (names : bald_macho_name_map.NameMap Std.U64) (y : Entry) (id : bald_macho_names.NameId) : Option Std.U64 :=
  if shared y then entry names id else none

variable {C : RelocContext} {o : bald_macho_ids.ObjectId} {x : MachoTargets.Object} {i : Std.U32} {y : Entry} {id : bald_macho_names.NameId}

private theorem local_is (m : std.collections.hash.map.HashMap bald_macho_ids.InputSymbolId Std.U64) (q : bald_macho_ids.InputSymbolId) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_macho_ids.InputSymbolId) bald_macho_ids.InputSymbolId.Insts.CoreCmpEq m q =
      ok ((m.entries.find? fun e => decide (q = e.1)).map Prod.snd) := by
  refine std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) fun x => ?_
  change bald_macho_ids.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq q x = _
  unfold bald_macho_ids.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq
  obtain ⟨a,b⟩ := q
  obtain ⟨a',b'⟩ := x
  simp only [bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq,bald_macho_ids.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,bind_ok]
  by_cases h : a = a' <;> by_cases k : b = b' <;> simp [h,k]

private theorem copied (x : Option Std.U64) : core.option.Option.copied core.marker.CopyU64 x = ok x := by
  cases x <;> simp [core.option.Option.copied,core.option.Option.map]

theorem slot_is (tidy : Tidy C) (row : Row (targets C) o x i y) (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id) (tlv : Bool) :
    RelocContext.slot tlv C o i = ok (if tlv then cell C.imports.tlv C.imports.tlv_symbol o i y id
      else cell C.imports.local_got C.imports.local_got_symbol o i y id) := by
  obtain ⟨obj,sym,_,_⟩ := row
  obtain ⟨e,ext,he⟩ := MachoTargets.shared_is y
  obtain ⟨abs,absolute,habs⟩ := MachoTargets.absolute_is y
  obtain ⟨def_,defined,hdef⟩ := MachoTargets.defined_is y
  replace obj : C.objects.val[o.val]? = some x := obj
  rw [← MachoTargets.wide] at obj sym
  have own : Own y ↔ (def_ = true ∨ abs = true) ∧ e = false := by
    unfold Own; rw [← hdef,← habs,← he]; simp
  simp only [RelocContext.slot,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,bald_macho_ids.SymbolId.index,at_vec sym,ext,defined,absolute,
    RelocContext.symbol_name,bald_macho_ids.InputSymbolId.new,named,entry_is tidy.tlv,entry_is tidy.local_got,local_is,copied,cell,own]
  cases def_ <;> cases abs <;> cases e <;> cases tlv <;> simp

theorem global_is (row : Row (targets C) o x i y) (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id) :
    RelocContext.global_name C o i = ok (if shared y then some id else none) := by
  obtain ⟨obj,sym,_,_⟩ := row
  obtain ⟨e,ext,he⟩ := MachoTargets.shared_is y
  replace obj : C.objects.val[o.val]? = some x := obj
  rw [← MachoTargets.wide] at obj sym
  simp only [RelocContext.global_name,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,bald_macho_ids.SymbolId.index,at_vec sym,ext,
    RelocContext.symbol_name,bald_macho_ids.InputSymbolId.new,named]
  cases e <;> simp [← he]

theorem stub_is {m : bald_macho_name_map.NameMap Std.U64} (filed : Filed m) (row : Row (targets C) o x i y)
    (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id) : (do
      let b ← bald_macho_name_map.NameMap.is_empty m
      if b then ok none else do
        let cf ← core.option.Try.branch (some i)
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let g ← RelocContext.global_name C o val
          let cf1 ← core.option.Try.branch g
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 => do
            let o1 ← bald_macho_name_map.NameMap.get m val1
            core.option.Option.copied core.marker.CopyU64 o1
          | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual Std.U64 residual
        | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual Std.U64 residual) = ok (stub m y id) := by
  have global := global_is row named
  have emptied : ∃ b, bald_macho_name_map.NameMap.is_empty m = ok b ∧ (b = true → m.entries.val = []) := by
    refine ⟨_,rfl,?_⟩
    simp [alloc.vec.Vec.is_empty]
  obtain ⟨b,run,none_⟩ := emptied
  cases b with
  | true => simp [run,stub,entry,none_ rfl]
  | false =>
    simp only [run,bind_ok,Bool.false_eq_true,ite_false,core.option.Try.branch,global,stub]
    by_cases out : shared y
    · simp only [out,ite_true,bind_ok,entry_is filed,copied]
    · simp [out,core.option.FromResidual.from_residual]

/-! ### All answers about a symbol -/

/-- What Bald's tables have for symbol `i` of object `o`, which the claim resolves as `d`. -/
structure Answers (C : RelocContext) (o : bald_macho_ids.ObjectId) (i : Std.U32) (y : Entry) (id : bald_macho_names.NameId) (r : Info)
    (c : Context) (j : Nat) (d : Resolved) (reach : Reach) (addend : Int) : Prop where
  known : c.symbol j = some d
  /-- Bald takes the symbol from another image if and only if the claim does. -/
  outside : ∃ b, bald_macho_name_map.NameSet.contains C.imports.names id = ok b ∧
    (d.home = .outside ↔ type y ≠ 7 ∧ type y ≠ 1 ∧ b = true)
  home : match d.home with
    | .image a => ∃ u, bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) ∧ (u.val : Int) = a ∧ MachoRelocNames.Low u
    | .constant v => ∃ u, bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) ∧ (UScalar.bv u).toInt = v
    | .outside => ∃ e, bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Err e)
  /-- Another string that an offset from the symbol reaches. -/
  apart : ∀ a : Std.I64, a ≠ 0#i64 → ∃ u, RelocContext.symbol_plus C o (some i) a = ok u ∧ (∀ v ∈ u, MachoRelocNames.Low v) ∧
    match d.home with | .image s => (u.map (fun v => (v.val : Int))).getD (s+a.val) = c.offset j s a.val | _ => u = none
  start : c.apart j 0 = none
  ordinary : reach ≠ .thread → d.descriptor = false
  call : reach = .call → stub C.imports.objc_stub y id = none ∧
    if d.home = .outside then ∃ u, entry C.imports.stub id = some u ∧ d.stub = some (u.val : Int) ∧ MachoRelocNames.Low u
    else d.stub = (stub C.imports.weak_stub y id).map (fun u => (u.val : Int)) ∧ ∀ u ∈ stub C.imports.weak_stub y id, MachoRelocNames.Low u
  slot : reach = .slot →
    if d.home = .outside then ∃ u, entry C.imports.got id = some u ∧ d.slot = some (u.val : Int) ∧ MachoRelocNames.Low u
    else let u := cell C.imports.local_got C.imports.local_got_symbol o i y id
      d.slot = u.map (fun u => (u.val : Int)) ∧ ∀ v ∈ u, MachoRelocNames.Low v
  thread : reach = .thread → (let u := cell C.imports.tlv C.imports.tlv_symbol o i y id
      d.thread = u.map (fun u => (u.val : Int)) ∧ ∀ v ∈ u, MachoRelocNames.Low v) ∧
    (∃ x, RelocContext.validate_tlv C o i = ok x ∧ (x = .Ok () ↔ d.descriptor = true ∧ d.home ≠ .outside)) ∧
    (d.thread.isSome → d.descriptor = true ∨ d.home = .outside)
  relaxed : (reach = .slot ∧ d.slot = none ∨ reach = .thread ∧ d.thread = none ∧ d.descriptor = true) →
    d.home ≠ .outside → (∃ a, d.home = .image a) ∧ d.coalesced = false ∧ addend = 0

/-- **The symbol of a relocation.** If the tables are right, the site that Bald makes answers as `MachoRelocNames.Symbol` asks. -/
theorem symbol_law (tidy : Tidy C) (row : Row (targets C) o x i y) (named : bald_macho_names.ObjectNames.get C.object_names ⟨o,i⟩ = ok id)
    {r : Info} (ext : external r) (is : number r = i.val) {c : Context} {j : Nat} {d : Resolved} {reach : Reach} {addend : Int}
    (answers : Answers C o i y id r c j d reach addend) :
    ∃ found, symbol r = ok (some i) ∧ seek C o r (some i) = ok found ∧
      MachoRelocNames.Symbol Names { context := C, object := o, reloc := r, own := ⟨some i,found⟩ } c j d reach addend := by
  obtain ⟨s,named',yes,_⟩ := symbol_is r
  obtain ⟨n,rfl,vn⟩ := yes ext
  have : n = i := UScalar.eq_of_val_eq (vn.trans is)
  subst this
  obtain ⟨b,contains,outside⟩ := answers.outside
  have imports : RelocContext.import_name C o n = ok (if d.home = .outside then some id else none) := by
    obtain ⟨obj,sym,_,_⟩ := row
    obtain ⟨abs,absolute,habs⟩ := MachoTargets.absolute_is y
    obtain ⟨def_,defined,hdef⟩ := MachoTargets.defined_is y
    replace obj : C.objects.val[o.val]? = some x := obj
    rw [← MachoTargets.wide] at obj sym
    simp only [RelocContext.import_name,bald_macho_ids.ObjectId.index,bind_ok,at_slice obj,bald_macho_ids.SymbolId.index,at_vec sym,defined,absolute,
      RelocContext.symbol_name,bald_macho_ids.InputSymbolId.new,named,contains,outside,ne_eq,← hdef,← habs]
    cases def_ <;> cases abs <;> cases b <;> simp
  -- What Bald finds: the import, or an address if the tables have one.
  have found : ∃ f : Found, seek C o r (some n) = ok f ∧ (d.home = .outside → f = .Import id) ∧
      (d.home ≠ .outside → f = .Nothing ∨ ∃ u, f = .Address u ∧ bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u)) := by
    have start : core.option.Option.and_then bald_macho_reloc.Site.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleSymbolIdOptionNameId (some n) (C,o) =
        ok (if d.home = .outside then some id else none) := by
      simp only [core.option.Option.and_then]
      exact imports
    unfold seek
    rw [start,bind_ok]
    by_cases home : d.home = .outside
    · simp [home]
    · simp only [home,ite_false]
      have total : ∃ a, RelocContext.known_target C o r = ok a ∧ ∀ u, a = some u → bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) := by
        unfold RelocContext.known_target
        cases k : C.known with
        | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],nofun⟩
        | some K =>
          simp only [core.option.Try.branch,bind_ok]
          have tells := tidy.known K (by rw [k]; rfl)
          obtain ⟨a,run⟩ := known_total tells row ext is
          exact ⟨a,run,fun u h => known_symbol tells tidy.globals row ext is (by rw [← h]; exact run)⟩
      obtain ⟨a,run,right⟩ := total
      rw [run,bind_ok]
      cases a with
      | none => exact ⟨.Nothing,by simp [core.option.Option.map_or],nofun,fun _ => .inl rfl⟩
      | some u => exact ⟨.Address u,by simp [core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleU64Found]; rfl,nofun,fun _ => .inr ⟨u,rfl,right u rfl⟩⟩
  obtain ⟨f,sought,import_,inside_⟩ := found
  refine ⟨f,named',sought,?_⟩
  constructor
  case known => exact answers.known
  case plain =>
    obtain ⟨b,extern,hb⟩ := extern_is r
    have : b = true := hb.mpr ext
    subst this
    simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.section,extern,core.bool.Bool.then]
  case imported =>
    by_cases home : d.home = .outside
    · simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.imported,import_ home,home]
    · rcases inside_ home with rfl | ⟨u,rfl,_⟩ <;> simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.imported,home]
  case address =>
    have asks : bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.address { context := C, object := o, reloc := r, own := ⟨some n,f⟩ } =
        bald_macho_reloc_target.reloc_target (targets C) o r := by
      by_cases home : d.home = .outside
      · rw [import_ home]; simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.address,RelocContext.target_context,bind_ok]; rfl
      · rcases inside_ home with rfl | ⟨u,rfl,same⟩
        · simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.address,RelocContext.target_context,bind_ok]; rfl
        · rw [same]; rfl
    have home := answers.home
    rw [← asks] at home
    unfold MachoRelocNames.At
    cases h : d.home <;> rw [h] at home <;> exact home
  case apart => exact answers.apart
  case start => exact answers.start
  case ordinary => exact answers.ordinary
  case stub =>
    intro calls
    obtain ⟨selector,rest⟩ := answers.call calls
    refine ⟨(stub_is tidy.objc_stub row named).trans (by rw [selector]),?_⟩
    split
    · rename_i home
      rw [ite_eq_left home] at rest
      obtain ⟨u,at_,is_,low⟩ := rest
      refine ⟨u,?_,is_,low⟩
      rw [import_ home]
      simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.import_stub,bald_macho_reloc.Site.import,
        bald_macho_name_map.NameMap.Insts.CoreOpsIndexIndexShared0NameIdV.index,entry_is tidy.stub,at_,core.option.Option.expect]
    · rename_i home
      rw [ite_eq_right home] at rest
      exact ⟨_,stub_is tidy.weak_stub row named,rest⟩
  case slot =>
    intro slots
    have rest := answers.slot slots
    split
    · rename_i home
      rw [ite_eq_left home] at rest
      obtain ⟨u,at_,is_,low⟩ := rest
      refine ⟨u,?_,is_,low⟩
      rw [import_ home]
      simp [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.import_slot,bald_macho_reloc.Site.import,
        bald_macho_name_map.NameMap.Insts.CoreOpsIndexIndexShared0NameIdV.index,entry_is tidy.got,at_,core.option.Option.expect]
    · rename_i home
      rw [ite_eq_right home] at rest
      exact ⟨_,by
        simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.slot,core.option.Try.branch,bind_ok]
        exact (slot_is tidy row named false).trans (by rw [ite_eq_right (by decide)]),rest⟩
  case thread =>
    intro threads
    obtain ⟨cells,valid,checked⟩ := answers.thread threads
    refine ⟨⟨_,by
      simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.thread_slot,core.option.Try.branch,bind_ok]
      exact (slot_is tidy row named true).trans (by rw [ite_eq_left rfl]),cells⟩,?_,checked⟩
    obtain ⟨x',run,fine⟩ := valid
    refine ⟨x',?_,fine⟩
    simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.thread_local,core.option.Option.map_or]
    exact run
  case relaxed => exact answers.relaxed

/-! ### Sections -/

/-- What Bald's tables have for section `k` of object `o`, which starts at `base` there and at `a` in the output. -/
structure Placed (C : RelocContext) (o : bald_macho_ids.ObjectId) (x : MachoTargets.Object) (k : bald_macho_ids.InputSectionId) (s : MachoTargets.Sect)
    (c : Context) (j a : Nat) : Prop where
  object : C.objects.val[o.val]? = some x
  sect : x.sections.val[k.val]? = some s
  low : MachoRelocNames.Low s.addr
  went : MachoTargets.Went (targets C) o k a
  /-- The claim takes an address of the section where Bald does. -/
  inside : ∀ v : Int, c.inside j v = if MachoTargets.literal s ∧ ¬(s.addr.val ≤ v ∧ v ≤ s.addr.val + s.size.val) then none else some (a + (v - s.addr.val))

/-- **The section of a relocation**, which names it by its place in the object's list, counted from one. -/
theorem section_law (tidy : Tidy C) {k : bald_macho_ids.InputSectionId} {s : MachoTargets.Sect} {c : Context} {j a : Nat} (placed : Placed C o x k s c j a)
    {r : Info} (ext : ¬external r) (is : number r = k.val + 1) :
    ∃ found, symbol r = ok none ∧ seek C o r none = ok found ∧
      MachoRelocNames.Section Names { context := C, object := o, reloc := r, own := ⟨none,found⟩ } c j s.addr := by
  obtain ⟨object,sect,low,went,inside⟩ := placed
  obtain ⟨_,named,_,none_⟩ := symbol_is r
  cases none_ ext
  have has : MachoTargets.Has (targets C) o.val k.val s := ⟨x,object,sect⟩
  obtain ⟨a',run,va⟩ := (MachoTargets.section_is (T := targets C) object ext is).1 a went
  have found : ∃ f : Found, seek C o r none = ok f ∧ (f = .Nothing ∨ ∃ u, f = .Address u ∧ bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u)) := by
    have total : ∃ a, RelocContext.known_target C o r = ok a ∧ ∀ u, a = some u → bald_macho_reloc_target.reloc_target (targets C) o r = ok (.Ok u) := by
      unfold RelocContext.known_target
      cases q : C.known with
      | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],nofun⟩
      | some K =>
        simp only [core.option.Try.branch,bind_ok]
        have tells := tidy.known K (by rw [q]; rfl)
        obtain ⟨a,run⟩ := section_total (T := targets C) tells object ext is sect
        exact ⟨a,run,fun u h => known_section (T := targets C) tells object ext is sect low (by rw [← h]; exact run)⟩
    obtain ⟨a,run,right⟩ := total
    unfold seek
    simp only [core.option.Option.and_then,bind_ok,run]
    cases a with
    | none => exact ⟨.Nothing,by simp [core.option.Option.map_or],.inl rfl⟩
    | some u => exact ⟨.Address u,by simp [core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleU64Found]; rfl,.inr ⟨u,rfl,right u rfl⟩⟩
  obtain ⟨f,sought,which⟩ := found
  refine ⟨f,named,sought,?_⟩
  have object' := object
  rw [← MachoTargets.wide] at object'
  have emptied (m : bald_macho_name_map.NameMap Std.U64) : ∃ b, bald_macho_name_map.NameMap.is_empty m = ok b := ⟨_,rfl⟩
  constructor
  case named =>
    obtain ⟨b,extern,hb⟩ := extern_is r
    have : b = false := by simpa using fun h => ext (hb.mp h)
    subst this
    simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.section,extern,bind_ok]
    simp only [core.bool.Bool.then,Bool.false_eq_true,not_false_eq_true,decide_true,ite_true]
    have start := MachoTargets.start_is (T := targets C) ext is has
    change (do let v ← bald_macho_reloc_target.section_in_addr C.objects o r; ok (some v)) = _
    rw [show bald_macho_reloc_target.section_in_addr C.objects o r = ok s.addr from start]; simp only [bind_tc_ok]
  case low => exact low
  case imported => rcases which with rfl | ⟨u,rfl,_⟩ <;> rfl
  case weak_stub =>
    obtain ⟨b,run⟩ := emptied C.imports.weak_stub
    simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.weak_stub,run,bind_ok]
    cases b <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  case selector_stub =>
    obtain ⟨b,run⟩ := emptied C.imports.objc_stub
    simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.selector_stub,run,bind_ok]
    cases b <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  case apart =>
    intro v
    simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.apart,RelocContext.symbol_plus]
    split
    · rfl
    · simp [bald_macho_ids.ObjectId.index,MachoTargets.at_slice object',core.option.Try.branch,core.option.FromResidual.from_residual]
  case place =>
    refine .inl ⟨a',?_,by unfold MachoRelocNames.Low; obtain ⟨_,_,_,_,_,h⟩ := went; omega,fun v => ?_⟩
    · rcases which with rfl | ⟨u,rfl,same⟩
      · simp only [bald_macho_reloc.Site.Insts.Bald_macho_reloc_fieldNamesError.address,RelocContext.target_context,bind_ok]; exact run
      · rw [run] at same; cases ok_inj same; rfl
    · obtain ⟨y,ran,fine⟩ := MachoTargets.literal_is (T := targets C) ext is has v
      refine ⟨y,ran,?_⟩
      rw [inside]
      split
      · rename_i bad
        split at bad
        · cases bad
        · rename_i good
          cases bad
          refine ⟨fine.mpr fun l => by_contra fun h => good ⟨l,h⟩,by rw [va]⟩
      · rename_i bad
        split at bad
        · rename_i no
          cases y with
          | Ok u => exact absurd (fine.mp rfl no.1) no.2
          | Err e => exact ⟨e,rfl⟩
        · cases bad

#print axioms symbol_law
#print axioms section_law

end MachoRelocLookups
