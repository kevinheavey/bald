import DriverProductionDeferredReached
import DriverProductionDeferredBind

/-! The serial contents boundary. The caller is not a catalog root. Its
correspondence obligation ranges over all returned outcomes, including
successful sections, and only projects an outer return. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage
open LinkRoutes (Content)
namespace DriverProductionDeferred
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]

/-- Rust's question mark, retaining the outer Aeneas result. -/
def propagate {α ε β : Type} (x : Result (core.result.Result α ε × L × Slice Std.U8))
    (next : α → L → Slice Std.U8 → Result (Option β)) : Result (Option β) := do
  let (status,l,u) ← x
  match status with
  | .Ok b => next b l u
  | .Err _ => ok none

/-- An ordered list of allocated, non-reporting GNU shares. The successful
continuation receives all the returned slices, in order. -/
def serial (finish : List (Bool × Slice Std.U8) → Result (Option Content)) :
    List (Part σ L) → Result (Option Content)
  | [] => finish []
  | p :: ps => propagate p.execute fun b _ u => serial (fun tail => finish ((b,u) :: tail)) ps

def Returned (p : Part σ L) : Prop := ∃ b l u, p.execute = ok (.Ok b,l,u)

theorem serial_error {p : Part σ L} {before : List (Part σ L)}
    (prior : ∀ q ∈ before, Returned q) (err : ∃ e l u, p.execute = ok (.Err e,l,u))
    (after : List (Part σ L)) (finish : List (Bool × Slice Std.U8) → Result (Option Content)) :
    serial finish (before ++ p :: after) = ok none := by
  induction before generalizing finish with
  | nil =>
    obtain ⟨e,l,u,ran⟩ := err
    simp [serial,propagate,ran]
  | cons q qs ih =>
    obtain ⟨b,l,u,ran⟩ := prior q (by simp)
    simp only [List.cons_append,serial,propagate,ran,bind_ok,uncurry]
    exact ih (fun w mem => prior w (List.mem_cons_of_mem _ mem)) _

variable {τ : Type} [bald_output_apply_types.Foreign τ] {inner : Inner}
  {c : LinkRoutes.Calls (inner.types τ)} {prog : Program τ} {o : Sections} {addr : Addresses}
  {p : Part σ L} {pos : Std.Usize} {a : Assignment} {n : Std.U32}
  {id : Slots.bald_input_types.GlobalId} {g : Slots.bald_resolve_types.Global}

/-- External interface for the missing caller. Jobs are selected from the
same arguments that Calls.contents receives. No equality is required of a
panic or divergence. -/
structure Writer (σ L : Type) [Foreign σ] [ForeignCalls σ]
    (c : LinkRoutes.Calls (inner.types τ)) where
  jobs : Settings → List (Parsed τ) → Binding τ → Sections → Addresses → Option (List (Part σ L))
  finish : Settings → List (Parsed τ) → Binding τ → Sections → Addresses →
    List (Bool × Slice Std.U8) → Result (Option Content)
  agrees : ∀ x us b s v ps answer, jobs x us b s v = some ps →
    serial (finish x us b s v) ps = ok answer → c.contents x us b s v = answer

/-- Copy the three ABI words across the two catalog namespaces. -/
def copyRow (x : SharedTypes.bald_elf_abi.Rela) : bald_elf_abi.Rela where
  r_info := x.r_info
  r_offset := x.r_offset
  r_addend := x.r_addend

/-- Agreement of the scratch view with the parsed records. Compact
storage must decode to the same three words. -/
def View (t : bald_reloc_records.Relocations)
    (xs : List SharedTypes.bald_elf_abi.Rela) : Prop :=
  match t with
  | .Full rows => rows.val = xs.map copyRow
  | .Compact rows => rows.val.map bald_reloc_records.CompactRela.decode =
      xs.map (fun x => ok (copyRow x))

theorem View.read {t : bald_reloc_records.Relocations} {xs x}
    (view : View t xs) (listed : xs[pos.val]? = some x) : t.at pos = ok (copyRow x) := by
  have get {T : Type} (s : Slice T) :
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s pos = ok s.val[pos.val]? := rfl
  unfold View at view
  cases t with
  | Full rows =>
    simp only [bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,view,
      List.getElem?_map,listed,Option.map,bind_ok,core.option.Option.copied,
      core.option.Option.expect,Result.ofOption]
  | Compact rows =>
    have eq := congrArg (fun l => l[pos.val]?) view
    simp only [List.getElem?_map,listed,Option.map_some] at eq
    obtain ⟨c,at_,decoded⟩ := Option.map_eq_some_iff.mp eq
    simp only [bald_reloc_records.Relocations.at,bald_reloc_records.Relocations.get,get,at_,
      core.option.Option.map,
      bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,
      decoded,bind_ok,bind_tc_ok,core.option.Option.expect,Result.ofOption]

/-- The actual live site and the transfers between the binding, assignment
and section extractions. The slot definition is read after layout policy. -/
structure Site (prog : Program τ) (p : Part σ L) (a : Assignment) (n : Std.U32)
    (pos : Std.Usize)
    (obj : Parsed τ) (x : SharedTypes.bald_elf_abi.Rela) : Prop where
  file : prog.files[p.job.section.file.val]? = some obj
  firstGlobal : obj.file.first_global = a.obj.first_global
  live : prog.live p.job.section.file.val p.job.section.section.val = true
  listed : (obj.rows p.job.section.section.val)[pos.val]? = some x
  view : View p.relas (obj.rows p.job.section.section.val)
  allocated : ∃ h, p.obj.sections.val[p.job.section.section.val]? = some h ∧
    h.sh_flags &&& 2#u64 ≠ 0#u64
  strict : p.layout.report_errors = none
  ids : prog.binding.files[p.job.section.file.val]? =
    (a.context.resolution.file_globals.val[a.file.val]?).map (·.val)
  definitions : ∀ (i : Nat) (w : SharedTypes.bald_resolve_types.Global (σ := τ)) (v : Slots.bald_resolve_types.Global),
    prog.binding.globals[i]? = some w →
    a.context.resolution.globals.val[i]? = some v →
      (w.def = .DeferredUndef ↔ v.def = .DeferredUndef)
  bound : Bound prog p.job.section.file.val n.val
  before : ∀ s, p.make = ok s → ∃ st b u, Before p s pos st b u p.first p.state false p.dst
  inside : pos.val < p.stop.val

theorem contents (w : Writer σ L c) {before after}
    (jobs : w.jobs prog.settings prog.files prog.binding o addr = some (before ++ p :: after))
    (prior : ∀ q ∈ before, Returned q)
    {obj : Parsed τ} {x : SharedTypes.bald_elf_abi.Rela}
    (site : Site prog p a n pos obj x) (m : Mapped a n id g) (h : Input p a n (copyRow x)) :
    c.contents prog.settings prog.files prog.binding o addr = none ∧
    ∀ old, LinkRoutes.Stage.apply c prog.inner o addr old = none := by
  obtain ⟨winner,bound,deferred⟩ := site.bound
  obtain ⟨row,file,key,_⟩ := m.table
  have global := m.global
  have hit : prog.binding.globals[id.val]? = some winner := by
    simpa [Option.bind_some,Binding.of,site.file,site.firstGlobal,Nat.not_lt.mpr global,site.ids,file,key] using bound
  have atSlot : a.context.resolution.globals.val[id.val]? = some g := by
    simpa [LinkReference.Slots.index] using m.symbol
  have absent := (site.definitions _ _ _ hit atSlot).mp deferred
  obtain ⟨e,l,u,bad,_⟩ := reached m absent h
    (pos := pos) ⟨site.inside,site.view.read site.listed,site.before⟩
  have stopped := w.agrees _ _ _ _ _ _ _ jobs (serial_error prior ⟨e,l,u,bad⟩ after _)
  exact ⟨stopped,fun old => by simp [LinkRoutes.Stage.apply,Program.inner,stopped]⟩

/-- A driver call that is enabled but returns Err, as distinct from one
whose input is missing. -/
theorem action (stopped : c.contents prog.settings prog.files prog.binding o addr = none)
    (mix : Nat → List LinkRoutes.Stores → ByteArray) (files : CoreLink.Files) (args : List String)
    (s : LinkRoutes.State (inner.types τ)) {xs shape size}
    (command : s.command = some (prog.settings,xs)) (objects : s.objects = some prog.files)
    (binding : s.binding = some prog.binding) (frames : s.frames = some shape) (sections : c.sections shape = o)
    (addresses : s.addresses = some addr) (extent : s.size = some size) :
    LinkRoutes.act c mix files args s .contents = some none := by
  simp [Option.bind,LinkRoutes.act,command,objects,binding,frames,sections,addresses,extent,stopped]

/-- For the actual stage inputs and final layout, no assumptions about
scan, unwind, extent or later writers succeeding are needed. -/
theorem link (files : CoreLink.Files) (args : List String)
    (selected : LinkRoutes.Stage.inputs c files args = some prog.inner)
    (placed : LinkRoutes.Stage.arrange c prog.inner = some o)
    (assigned_ : LinkRoutes.Stage.assign c prog.inner = some addr)
    (refuses : ∀ old, LinkRoutes.Stage.apply c prog.inner o addr old = none) :
    LinkRoutes.Stage.link c files args = none := by
  unfold LinkRoutes.Stage.link
  rw [selected]
  cases hs : LinkRoutes.Stage.scan c prog.inner <;> cases hu : LinkRoutes.Stage.unwind c prog.inner <;>
    cases he : LinkRoutes.Stage.extent c prog.inner o addr <;>
    simp_all [Option.bind]

#print axioms link
#print axioms serial_error
#print axioms View.read
#print axioms contents
#print axioms action
end DriverProductionDeferred
