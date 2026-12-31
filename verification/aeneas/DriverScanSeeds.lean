import DriverScanDirectStep

/-! The fixed-address ELF64 branch of scan_file_in. The catalog extracts
link_classes and the scan loop separately. We supply the intervening record
literals here. The flag bytes and the per-file has_ifunc observations are
inputs, as are the unrelated fields of the common and x86 options. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanSeeds
open Scan.Static bald_reloc_scan_loop bald_reloc_records bald_reloc_scan bald_layout_placement

/-- Demands::default, with the import filter disabled. -/
def fresh : demands.Demands where
  gnu_hidden_calls := none
  got := alloc.vec.Vec.new _
  gnu_relaxed_got := none
  relaxable_got := false
  narrow_got := false
  ifunc_targets := alloc.vec.Vec.new _
  canonical_ifuncs := none
  imports := alloc.vec.Vec.new _
  absolute := alloc.vec.Vec.new _
  has_auth_data := false
  has_pc_relative_imports := false
  notoc_plt := false
  toc_base := false
  relaxed_imports := alloc.vec.Vec.new _
  consumed_deferred := none
  filter := none

/-- scan_prepare's interposition test. GF_UNDEFINED_WEAK alone counts
only for a GNU PIE. -/
def interposable (flags : Slice Std.U8) (lld pie : Bool) : Bool :=
  flags.val.any fun f =>
    (f &&& 1#u8 != 0#u8) || (!lld && pie && (f &&& 32#u8 != 0#u8))

structure Inputs (σ : Type) [Foreign σ] where
  common : ScanCommonInputs (σ := σ)
  options : X86ScanOptions (σ := σ)
  places : ScanTargets (σ := σ)
  obj : bald_input_types.ObjectFile (σ := σ)
  file : bald_input_types.FileId
  globals : Slice bald_input_types.GlobalId
  hasIfunc : bald_input_facts.symbol_features.SymbolFeatures (σ := σ) → Bool
  emitSymtab : Bool
  pie : Bool

variable {σ : Type} [Foreign σ] (p : Inputs σ)

/-- FileCx::new copies the fields of the first scan (before any retry). -/
def context : FileCx (σ := σ) :=
  let c := p.common
  let common := {c with
    pic := p.pie || c.shared
    gnu_hidden_calls := p.emitSymtab && !c.lld && p.pie && !c.shared
    defer_global_got := true
    all_errors := false
    has_ifuncs := p.options.files.val.any (fun file => p.hasIfunc file.symbol_features)
    has_interposable := interposable c.global_flags c.lld p.pie}
  ⟨common,p.file,p.obj,p.globals,common.global_flags,common.shared,common.has_ifuncs⟩

/-- On fixed-address links scan_prepare only tests absolute_global.
Of RELAXABLE, BASE_REL and DYNAMIC, just RELAXABLE is set. -/
def absolute : Bool :=
  p.common.global_flags.val.any fun f => f &&& 14#u8 == 2#u8

/-- has_absolute may be either value. Local absolute symbols are only
searched for PIC. The other fields follow scan_pre's X86ScanOptions. -/
def options : X86ScanOptions (σ := σ) :=
  let c := (context p).common
  {p.options with
    pie := c.pic
    has_absolute := absolute p
    has_interposable := c.has_interposable
    symbolic_ifuncs := none
    keep_slots := !p.options.relax || !c.pic || p.options.far_got.isSome
    initial_exec := none}

def start : Result (X86 (σ := σ)) := do
  let o := options p
  let c := (context p).common
  let symbols := o.has_interposable || c.has_ifuncs || (o.has_absolute && o.pie)
  let table ← _root_.bald_reloc_scan_x86_64_classes.link_classes p.obj.elf32
    (Array.make 5#usize [o.pie,c.shared,symbols,o.no_reloc_overflow,o.has_absolute])
  ok ⟨p.places,o,table⟩

/-- The new_demands closure enables the repeat filter only on links
with interposable symbols. -/
def seed (x : X86 (σ := σ)) : Result demands.Demands :=
  if x.options.has_interposable then demands.Demands.filter_imports fresh else ok fresh

structure Static : Prop where
  wide : p.obj.elf32 = false
  fixed : p.pie = false
  exe : p.common.shared = false
  localOnly : ∀ f ∈ p.common.global_flags.val, f &&& 1#u8 = 0#u8
  ordinary : ∀ file ∈ p.options.files.val, p.hasIfunc file.symbol_features = false
  object : p.options.files.val[p.file.val]? = some p.obj
  fileGlobals : p.common.resolution.file_globals.val[p.file.val]? = some p.globals

/-- Facts exported to the row loop. -/
structure Ready (x : X86 (σ := σ)) : Prop where
  built : _root_.bald_reloc_scan_x86_64_classes.build_rclass false false false false
    (absolute p) = ok x.classes
  direct : (context p).common.gnu_hidden_calls = false
  fixed : (context p).common.pic = false
  ordinary : (context p).has_ifuncs = false
  localOnly : x.options.has_interposable = false
  initial : x.options.initial_exec = none
  keeps : x.options.keep_slots = true
  places : x.placements = p.places
  object : x.options.files.val[p.file.val]? = some (context p).obj
  globals : p.common.resolution.file_globals.val[p.file.val]? = some (context p).globals

theorem prepare (h : Static p) : ∃ x, start p = ok x ∧ Ready p x := by
  have free : interposable p.common.global_flags p.common.lld p.pie = false := by
    rw [interposable,List.any_eq_false]
    intro f mem
    simp [h.fixed,h.localOnly f mem]
  have plain : p.options.files.val.any (fun file => p.hasIfunc file.symbol_features) = false := by
    rw [List.any_eq_false]
    intro file mem
    simp [h.ordinary file mem]
  -- The overflow option selects a table, but build_rclass only uses it for PIE.
  obtain ⟨t,selected,built⟩ :=
    Scan.Classes.classes_exact false false false p.options.no_reloc_overflow (absolute p)
  refine ⟨⟨p.places,options p,t⟩,?_,built,?_,?_,plain,free,rfl,?_,rfl,h.object,h.fileGlobals⟩
  · rw [h.fixed] at free
    unfold start
    simp only [options,context,free,plain,h.wide,h.exe,
      h.fixed,Bool.or_false,Bool.and_false,selected,bind_ok]
  · simp [context,h.fixed]
  · simp [context,h.fixed,h.exe]
  · simp [options,context,h.fixed,h.exe]

theorem seeded (h : Static p) :
    ∃ x, (do
      let x ← start p
      let out ← seed x
      ok (x,out)) = ok (x,fresh) ∧ Ready p x := by
  obtain ⟨x,init,ready⟩ := prepare p h
  exact ⟨x,by simp only [init,bind_ok,seed,ready.localOnly,Bool.false_eq_true,ite_false],ready⟩

variable [Calls σ]

/-- R_X86_64_NONE has class 1. It too must advance, even when the
reference omits it from the active rows. -/
private theorem skip {x : X86 (σ := σ)} (ready : Ready p x)
    (j : Std.Usize) (text : X86Section) (out : demands.Demands)
    {rows : Relocations} {i : Std.Usize} {r : bald_elf_abi.Rela}
    (lt : i.val < count rows) (got : Relocations.get rows i = ok (some r))
    (zero : (row r).code = 0) :
    scan_relocation false (target (σ := σ)) x text (context p) (j,rows,i) true out =
      ok (.Ok 1#usize,x,text,out) := by
  obtain ⟨y,here,scratch⟩ := Scan.Static.read rows i lt
  have sameRow : y = r := by simpa using here.symm.trans got
  subst y
  obtain ⟨_,at_⟩ := scratch none
  obtain ⟨t,built,lookup⟩ := Scan.Classes.static_class false (absolute p)
  have same : t = x.classes := by simpa using built.symm.trans ready.built
  have classValue : Scan.Classes.look x.classes (row r).code = 1 := by
    rw [← same,zero,lookup]; decide
  obtain ⟨c,cls,value⟩ := known x (context p).obj r (by rw [classValue])
  have eq : c = 1#u8 := UScalar.eq_of_val_eq (value.trans classValue)
  subst c
  have abs64 : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64 = ok 2#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64]
    rw [Straight.shl _ _ (by decide)]; rfl
  have full : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL = ok 8#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL]
    rw [Straight.shl _ _ (by decide)]; rfl
  have pie : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS = ok 4#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS]
    rw [Straight.shl _ _ (by decide)]; rfl
  have symbol : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL = ok 128#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL]
    rw [Straight.shl _ _ (by decide)]; rfl
  have abs : X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x 1#u8 = ok false := by
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute,abs64,lift,bind_ok]
    rfl
  have need : X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x (context p) 1#u8 = ok false := by
    simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves,full,pie,symbol,ready.direct,lift,bind_ok]
    rfl
  unfold scan_relocation
  cases skipped : skipPC false (context p) r <;>
    simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,
      Bool.false_eq_true,ite_false,classify_exact _ _ _ _ _ cls,skipped,ite_true,quiet_debug,
      core.result.Result.Insts.CoreOpsTry.branch,abs,need]

def Direct (rows : Relocations) : Prop :=
  ∀ i r, Relocations.get rows i = ok (some r) → (row r).code = 2 ∨ (row r).code = 0

/-- An arbitrary incoming accumulator may already have slots or imports.
Each iteration advances by one and leaves all of it untouched. -/
theorem rows_kept {x : X86 (σ := σ)} (ready : Ready p x)
    (j : Std.Usize) (head : bald_elf_abi.Shdr)
    (header : p.obj.sections.val[j.val]? = some head)
    (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (rows : Relocations) (text : X86Section)
    (pc : Direct rows)
    (out : demands.Demands) :
    scan_relocations (context p).has_ifuncs (target (σ := σ)) x (context p) j rows true text out =
      ok (.Ok (),x,text,out) := by
  rw [ready.ordinary]
  obtain ⟨y,s,b,run,rfl,rfl,rfl⟩ :=
    scan_keeps false (target (σ := σ)) (context p) j rows true head header loaded rfl
      (fun _ y s b => y = x ∧ s = text ∧ b = out) (by
        rintro y s b i lt ⟨hy,hs,hb⟩
        subst y s b
        obtain ⟨r,got,_⟩ := Scan.Static.read rows i lt
        refine ⟨1#usize,x,text,out,?_,Nat.le_refl 1,lt,rfl,rfl,rfl⟩
        rcases pc i r got with code | code
        · exact DriverScanDirect.step _ _ ready.built _ ready.direct j _ _ got code
        · exact skip p ready j text out lt got code) x text out ⟨rfl,rfl,rfl⟩
  exact run

/-- One start suffices for any number of loaded tables. No table or slot
state is supplied by the caller. The step also applies to a PC32 row of
a mixed table when other rows do not satisfy Direct. -/
theorem prepared_rows (h : Static p) :
    ∃ x, start p = ok x ∧ seed x = ok fresh ∧ Ready p x ∧
      ∀ (j : Std.Usize) (rows : Relocations) (text : X86Section) (out : demands.Demands),
        (∀ i r, Relocations.get rows i = ok (some r) → (row r).code = 2 →
          scan_relocation false (target (σ := σ)) x text (context p) (j,rows,i) true out =
            ok (.Ok 1#usize,x,text,out)) ∧
        (∀ head, p.obj.sections.val[j.val]? = some head →
          head.sh_flags &&& 2#u64 ≠ 0#u64 → Direct rows →
          scan_relocations (context p).has_ifuncs (target (σ := σ)) x (context p) j rows true text out =
            ok (.Ok (),x,text,out)) := by
  obtain ⟨x,init,ready⟩ := prepare p h
  refine ⟨x,init,by simp [seed,ready.localOnly],ready,fun j rows text out => ⟨?_,?_⟩⟩
  · intro i r got pc
    exact DriverScanDirect.step x _ ready.built _ ready.direct j text out got pc
  · intro head header loaded pc
    exact rows_kept p ready j head header loaded rows text pc out

#print axioms prepared_rows
#print axioms prepare
#print axioms seeded
#print axioms rows_kept
end LinkReference.Equivalence.DriverScanSeeds
