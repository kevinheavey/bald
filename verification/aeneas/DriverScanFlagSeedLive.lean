import DriverScanFlagSeed

/-! Per-file interface for DriverScanSeeds. Use the same Walk and output
vector for all jobs. A job supplies its own object, globals and placement.
Nothing here chooses files, schedules work, or constructs a binding. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverScanFlagSeed
open DriverGlobalFlagsExtract DriverProductionFlags DriverScanSeeds
open DriverScanPrepareExtract (Call objects scanPre wired commonFields x86Fields perFile filterImports
  scanPreWithWarnings perFileWithWarnings dispatchFields)

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]

private def symbol (a : bald_reloc.bald_elf_abi.Sym) : SharedTypes.bald_elf_abi.Sym :=
  ⟨a.st_name,a.st_info,a.st_other,a.st_shndx,a.st_value,a.st_size⟩

private def lost : bald_reloc.bald_resolve_types.LostCopy → SharedTypes.bald_resolve_types.LostCopy
  | .None => .None
  | .Unique => .Unique
  | .Weak => .Weak
  | .Strong => .Strong

/-- Match the columns used at the two extraction boundaries in index
order. The scanner's ShortBytes and symbol_features types are opaque.
The original file bytes, ELF identity, symbol table and split are shared.
No name resolution or file reading theorem is assumed here. -/
structure Same (s : Walk ρ) (b : BaldStage.Binding σ) (p : Inputs σ) : Prop where
  files : s.files.val.map (fun o =>
      (o.data,o.e_machine,o.elf32,o.first_global,o.symbols.val.map symbol)) =
    p.options.files.val.map (fun o => (o.data,o.e_machine,o.elf32,o.first_global,o.symbols.val))
  binding : s.r.globals.val.map (fun g => definition g.def) = b.globals.map (fun g => g.def)
  attributes : s.r.globals.val.map (fun g =>
      (g.strong,g.rank,g.undef_type,g.visibility,g.tls,lost g.lost_copy,g.version_alias,g.variant_cc,g.unique)) =
    b.globals.map (fun g =>
      (g.strong,g.rank,g.undef_type,g.visibility,g.tls,g.lost_copy,g.version_alias,g.variant_cc,g.unique))
  resolution : p.common.resolution.globals.val = b.globals
  maps : s.r.file_globals.val = p.common.resolution.file_globals.val
  ids : s.r.file_globals.val.map Slice.val = b.files
  swept : s.r.gc_dead_globals.val = p.common.resolution.gc_dead_globals.val
  absoluteIds : s.r.absolute_assigned.val = p.common.resolution.absolute_assigned.val
  movingIds : s.r.moving_absolute_assigned.val = p.common.resolution.moving_absolute_assigned.val
  scripts : s.r.script_symbols.val.map (fun a => (a.global,a.sym_type)) =
    p.common.resolution.script_symbols.val.map (fun a => (a.global,a.sym_type))

/-- The only flag argument is the successful builder result. All other
fields overwritten by the GNU first caller are set by wired. -/
def job (s : Walk ρ) (v : alloc.vec.Vec Std.U8) (p : Inputs σ) : Inputs σ :=
  wired p (fun _ => v.slice) s.weak

variable {s : Walk ρ} {b : BaldStage.Binding σ} {p : Inputs σ} {v : alloc.vec.Vec Std.U8}

/-- All sizes, ID bounds and the borrow agree with the *same* execution. -/
theorem reached_iff (same : Same s b p) (size : Fits s.r.globals.val.length) :
    (∀ j < s.r.globals.val.length, SafeSlot j) ∧
    (Reached s.files s.r b (job s v p) ↔ s.vector = ok v) := by
  have h := DriverGlobalFlagsExtract.reached (p := job s v p) (files := s.files)
    (r := s.r) (b := b) rfl rfl rfl same.binding same.resolution size s.ahead s.dead
  exact ⟨h.1,h.2.trans (vector_ok s v).symm⟩

/-- DSO-free means no Dynamic slot, even outside the used ID maps. -/
def NoDSO (b : BaldStage.Binding σ) : Prop := ∀ g ∈ b.globals, regular g.def

structure JobFacts (s : Walk ρ) (b : BaldStage.Binding σ) (p : Inputs σ) : Prop
    extends Same s b p where
  size : Fits s.r.globals.val.length
  noDSO : NoDSO b
  arch : ((objects p).find? fun f => f.machine != 0).map DriverScanPrepareExtract.File.machine = some 62
  ordinary : ∀ f ∈ p.options.files.val, p.hasIfunc f.symbol_features = false
  wide : p.obj.elf32 = false
  object : p.options.files.val[p.file.val]? = some p.obj
  globals : s.r.file_globals.val[p.file.val]? = some p.globals

theorem local_iff (same : Same s b p) (size : Fits s.r.globals.val.length)
    (run : s.vector = ok v) :
    v.val.length = p.common.resolution.globals.val.length ∧
    ((∀ f ∈ v.val, f &&& 1#u8 = 0#u8) ↔ NoDSO b) ∧
    ((context (job s v p)).common.has_interposable = false ↔ NoDSO b) ∧
    ((options (job s v p)).has_interposable = false ↔ NoDSO b) := by
  have h := (reached_iff same size).2.mpr run
  exact ⟨h.exactly.1,h.exactly.2,h.disabled_iff⟩

theorem static_job (h : JobFacts s b p) (run : s.vector = ok v) :
    DriverScanSeeds.Static (job s v p) := by
  have atFile := h.globals
  rw [h.maps] at atFile
  exact ((reached_iff h.toSame h.size).2.mpr run).static h.noDSO h.wide h.ordinary h.object atFile

/-- Check all builders agreeing at the extracted call. This prevents a
constant return from concealing a different caller policy. -/
theorem caller (h : JobFacts s b p) (run : s.vector = ok v)
    (build : Call → Slice Std.U8) (atCall : build s.call = v.slice) :
    let q := job s v p
    scanPre (fun c => (build c).val.map DriverScanPrepareExtract.byte) (objects p)
      true {dynamicWeak := s.weak} false p.emitSymtab p.options.relax
      p.options.no_reloc_overflow none = some (commonFields q,x86Fields q) ∧
    s.run s.call = ok (context q).common.global_flags.val := by
  rw [DriverScanPrepareExtract.scanPre_fields p build _ h.arch]
  have eq : wired p build s.weak = job s v p := by
    unfold job wired
    change build (DriverScanPrepareExtract.productionCall (s.weak == some true)) = _ at atCall
    rw [atCall]
  rw [eq]
  exact ⟨rfl,(vector_ok s v).mp run⟩

/-- The actual successful dispatch from the captured context at the
first per-file call. These are the class arguments and whether the
new_demands closure calls filter_imports. -/
def dispatch (s : Walk ρ) (v : alloc.vec.Vec Std.U8) (p : Inputs σ) :=
  ((scanPre (fun _ => v.val.map DriverScanPrepareExtract.byte) (objects p)
    true {dynamicWeak := s.weak} false p.emitSymtab p.options.relax
    p.options.no_reloc_overflow none).bind (fun pair => perFile pair p.obj.elf32)).map
      (fun (elf32,args,capture) => (elf32,args,filterImports capture))

theorem dispatch_static (h : JobFacts s b p) (run : s.vector = ok v) :
    dispatch s v p =
      some (false,[false,false,false,p.options.no_reloc_overflow,absolute (job s v p)],false) := by
  have localBit := (local_iff h.toSame h.size run).2.2.2.mpr h.noDSO
  have ordinary : (context (job s v p)).common.has_ifuncs = false := by
    change p.options.files.val.any (fun f => p.hasIfunc f.symbol_features) = false
    simp only [List.any_eq_false]; intro f mem; simp [h.ordinary f mem]
  have obs := DriverScanPrepareExtract.start_seed p (fun _ => v.slice) s.weak h.arch
  change dispatch s v p = some (p.obj.elf32,[false,false,
    (options (job s v p)).has_interposable || (context (job s v p)).common.has_ifuncs ||
      (absolute (job s v p) && false),p.options.no_reloc_overflow,absolute (job s v p)],
      (options (job s v p)).has_interposable) at obs
  rw [obs,h.wide,localBit,ordinary]
  simp

/-- Follow the first call through the diagnostic filter and Warnings::scan.
The build argument is observed only at the extracted policy. -/
def viaWarnings (s : Walk ρ) (p : Inputs σ) (build : Call → Slice Std.U8)
    (diagnostics noinhibit messagesEmpty : Bool) :=
  ((scanPreWithWarnings (fun c => (build c).val.map DriverScanPrepareExtract.byte) (objects p)
    true {dynamicWeak := s.weak} false p.emitSymtab p.options.relax
    p.options.no_reloc_overflow none diagnostics noinhibit).bind
    (fun (pair,report,sink) =>
      perFileWithWarnings dispatchFields pair p.obj.elf32 report sink messagesEmpty)).map
      (fun (elf32,args,capture) => (elf32,args,filterImports capture))

theorem same_dispatch (h : JobFacts s b p) (run : s.vector = ok v)
    (build : Call → Slice Std.U8) (atCall : build s.call = v.slice)
    (diagnostics noinhibit messagesEmpty : Bool) :
    viaWarnings s p build diagnostics noinhibit messagesEmpty = dispatch s v p := by
  unfold viaWarnings dispatch
  rw [DriverScanPrepareExtract.firstDispatch _ _ _ h.arch,(caller h run build atCall).1]
  have actual := (caller h run (fun _ => v.slice) rfl).1
  exact congrArg (fun z => (z.bind (fun pair => perFile pair p.obj.elf32)).map
    (fun (elf32,args,capture) => (elf32,args,filterImports capture))) actual.symm

/-- Live interface. No initial slot state or table is provided by the job. -/
theorem liveWithWarnings (h : JobFacts s b p) (run : s.vector = ok v)
    (diagnostics noinhibit messagesEmpty : Bool) :
    let q := job s v p
    DriverScanSeeds.Static q ∧
    viaWarnings s p (fun _ => v.slice) diagnostics noinhibit messagesEmpty =
      some (false,[false,false,false,p.options.no_reloc_overflow,absolute q],false) ∧
    ∃ x, start q = ok x ∧ Ready q x ∧ seed x = ok fresh ∧
      fresh.got.val = [] ∧ fresh.imports.val = [] := by
  have st := static_job h run
  obtain ⟨x,hx,ready⟩ := DriverScanSeeds.prepare _ st
  obtain ⟨elf32,args,filter,len,site,init,seeded⟩ :=
    DriverScanPrepareExtract.callsWithWarnings p (fun _ => v.slice) s.weak h.arch
      diagnostics noinhibit messagesEmpty
  have actual := (same_dispatch h run (fun _ => v.slice) rfl diagnostics noinhibit messagesEmpty).trans
    (dispatch_static h run)
  change viaWarnings s p (fun _ => v.slice) diagnostics noinhibit messagesEmpty =
    some (elf32,args,filter) at site
  have off : filter = false := congrArg (fun z => z.2.2) (Option.some.inj (site.symm.trans actual))
  change start (job s v p) = _ at init
  refine ⟨st,actual,x,hx,ready,?_,rfl,rfl⟩
  rw [init] at hx
  refine AllPaths.Every.step (P := fun y => seed y = ok fresh) (fun table _ => ?_) x hx
  refine AllPaths.Every.value ?_
  rw [seeded,off]
  rfl

/-- The projected interface follows by erasing the warning observations. -/
theorem live (h : JobFacts s b p) (run : s.vector = ok v) :
    let q := job s v p
    DriverScanSeeds.Static q ∧
    dispatch s v p = some (false,[false,false,false,p.options.no_reloc_overflow,absolute q],false) ∧
    ∃ x, start q = ok x ∧ Ready q x ∧ seed x = ok fresh ∧
      fresh.got.val = [] ∧ fresh.imports.val = [] := by
  have checked := liveWithWarnings h run false false true
  rw [same_dispatch h run _ rfl] at checked
  exact checked

/-- No vector argument at the driver boundary. Failures in the serial
walk short-circuit before any input record is made. -/
def first (s : Walk ρ) (p : Inputs σ) : Result (Inputs σ) := do
  let table ← s.vector
  ok (job s table p)

theorem first_error (e : Error) (bad : s.run s.call = fail e) :
    first s p = fail e := by
  rw [first,failed s e bad]
  simp

theorem first_div (bad : s.run s.call = div) : first s p = div := by
  rw [first,diverged s bad]
  simp

/-- No extra success premise about converting the returned bytes to a
vector. A successful serial execution supplies the record and its borrow. -/
theorem first_from_walk {fs : List Std.U8} (run : s.run s.call = ok fs) (p : Inputs σ) :
    ∃ q, first s p = ok q ∧ q.common.global_flags.val = fs := by
  obtain ⟨v,hv,bytes⟩ := returns s run
  exact ⟨job s v p,by simp only [first,hv,bind_ok],bytes⟩

/-- The first successful caller exports the vector for reuse at this
same walk and the per-file Static and Ready interfaces. No condition
on the template's initial flag table or on the returned bytes. -/
theorem first_success (h : JobFacts s b p) {q : Inputs σ} (good : first s p = ok q) :
    ∃ table, s.vector = ok table ∧ q = job s table p ∧
      q.common.global_flags = table.slice ∧
      s.run s.call = ok q.common.global_flags.val ∧
      q.common.global_flags.val.length = s.r.globals.val.length ∧
      q.common.global_flags.val.length = q.common.resolution.globals.val.length ∧
      (context q).common.has_interposable = false ∧ (options q).has_interposable = false ∧
      (∀ f ∈ q.common.global_flags.val, f &&& 1#u8 = 0#u8) ∧
      Reached s.files s.r b q ∧
      (∀ j g, s.r.globals.val[j]? = some g →
        SafeSlot j ∧ ∃ (id : bald_reloc.bald_input_types.GlobalId), ∃ f, id.val = j ∧
          bald_reloc.global_flags_of (s.call.policy s.files s.r) (id,g) false = ok f ∧
          q.common.global_flags.val[j]? = some f) ∧
      (∀ build : Call → Slice Std.U8, build s.call = table.slice →
        ∀ diagnostics noinhibit messagesEmpty,
          viaWarnings s p build diagnostics noinhibit messagesEmpty = dispatch s table p) ∧
      DriverScanSeeds.Static q ∧
      dispatch s table p = some (false,[false,false,false,p.options.no_reloc_overflow,absolute q],false) ∧
      ∃ x, start q = ok x ∧ Ready q x ∧ seed x = ok fresh ∧
        fresh.got.val = [] ∧ fresh.imports.val = [] := by
  obtain ⟨table,run,rfl⟩ : ∃ table, s.vector = ok table ∧ job s table p = q := by
    unfold first at good
    cases eq : s.vector <;> simp [eq] at good
    exact ⟨_,rfl,good⟩
  have built := (vector_ok s table).mp run
  have len := (collected (s.call.policy s.files s.r) rfl 0 _ _ ((result s).symm.trans built)).1
  have bits := local_iff h.toSame h.size run
  exact ⟨table,run,rfl,rfl,built,len,bits.1,bits.2.2.1.mpr h.noDSO,
    bits.2.2.2.mpr h.noDSO,bits.2.1.mpr h.noDSO,(reached_iff h.toSame h.size).2.mpr run,
    slot_byte s h.size run,same_dispatch h run,live h run⟩

#print axioms same_dispatch
#print axioms liveWithWarnings
#print axioms first_error
#print axioms first_div
#print axioms first_from_walk
#print axioms first_success
#print axioms reached_iff
#print axioms local_iff
#print axioms static_job
#print axioms caller
#print axioms dispatch_static
#print axioms live
end LinkReference.Equivalence.DriverScanFlagSeed
