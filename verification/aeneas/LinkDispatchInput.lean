import LinkDispatchValueInput
import LinkDispatchExample
import LinkFastScalar

/-! Feed the decoded Rust RELA row and the selected definition into
the full translated x86-64 writer. The ambient object, job and layout
can vary by site. The object's file must index its file-globals table. -/
open Aeneas Aeneas.Std Result
open LinkRepair.Extracted LinkReference.Extracted LinkLayout
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- An absent discarded-size entry is certified by an empty map. For
a nonempty map, the more general writer theorem accepts any lookup
implementation with evidence about just the selected key. -/
@[instance_reducible] def queries : Direct.Calls where
  lookup m _ := if m.size = 0 then ok none else fail .panic

def profile (l : Direct.bald_output_apply_types.RelocationLayout) :=
  { l with shared := false, pie := false, lld := false, dynamic := none, unapplied := none }

structure Prepared (n tag : Std.U32) (z : Std.U64) where
  input : Direct.ApplyInput
  present : FilePresent input
  tables : tag = code .size32 ∨ tag = code .size64 →
    Sizes.Site (profile input.layout) input.obj input.job.section.section ∧
    @Sizes.Tables queries (profile input.layout) input.obj input.resolution
      ⟨input.job.section.file,n⟩ z

/-- The surrounding link supplies file and resolution tables at each site.
Only the two SIZE relocations need a size witness. -/
abbrev Context := (n tag : Std.U32) → (z : Std.U64) → Prepared n tag z

private def seed : Direct.ApplyInput := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

open Sizes.Example in
private def sample (n : Std.U32) (z : Std.U64) : Direct.ApplyInput :=
  { seed with
    layout := Sizes.Example.layout seed.layout seed.obj z
    obj := source seed.obj n
    job := { seed.job with «section» := ⟨0#u32,0#u32⟩ }
    resolution := resolution seed.resolution }

open Sizes.Example in
/-- An inhabited environment for every input symbol number and size. -/
def Context.singleton : Context := by
  intro n tag z
  refine ⟨sample n z,⟨row,?_⟩,fun _ => ?_⟩
  · change [row][(UScalar.cast .Usize 0#u32).val]? = some row
    have h : (UScalar.cast .Usize 0#u32).val = 0 := by scalar_tac
    rw [h]; rfl
  · let _ := queries
    exact ⟨site seed.layout seed.obj z n, tables seed.layout seed.obj seed.resolution n z⟩

structure Environment where
  dispatch : Context
  symbols (n : Std.U32) (v : Std.U64) : Values.Input n v

def Environment.singleton (host : System.Platform.numBits = 64) : Environment :=
  ⟨Context.singleton, Values.sample host false⟩

def args (x : Direct.ApplyInput) (n tag : Std.U32) (i : Std.Usize) (base off : Std.U64)
    (addr : Std.U64) (a : Std.I64) :
    Direct.ApplyInput :=
  { x with
    job := { x.job with addr := base }
    layout := profile x.layout
    rela := ⟨off, ⟨BitVec.ofNat 64 (tag.val + 2^32 * n.val)⟩, a⟩
    shared_dyn := none
    branch_routes := none
    off := i
    rtype := tag
    sym_idx := UScalar.cast .Usize n
    symbol := UScalar.hcast .I64 addr
    addend := a
    place := UScalar.hcast .I64 (core.num.U64.wrapping_add base off) }

/-- Run at a given site. Neither the expected address nor the expected
size is an argument. Both must come from the supplied Rust tables. -/
def atSite (x : Direct.ApplyInput) (symbols : Values.Table)
    (n tag : Std.U32) (buf : Buffer)
    (i : Std.Usize) (base off : Std.U64) (a : Std.I64) :
    Result (Option Buffer) := do
  let value ← Values.fetch symbols n
  match value with
  | none => ok none
  | some addr => do
    let reply ← @scalarOrApply queries buf (args x n tag i base off addr a)
    match reply with
    | (.Ok false,dst) => ok (some dst)
    | _ => ok none

theorem atSite_writes {k : Kind} {buf : Buffer} {i : Std.Usize} {base off : Std.U64}
    {t : bald_elf_replace_reloc.Target} {a : Std.I64} {dst : Buffer}
    {n : Std.U32} (ctx : Prepared n (code k) t.size) (syms : Values.Input n t.address)
    (ord : k ≠ .literal) (small : buf.val.length + 8 ≤ Std.Usize.max)
    (okWrite : Fresh.project k buf i base off t a = ok (some dst)) :
    atSite ctx.input syms.toTable n (code k) buf i base off a = ok (some dst) := by
  let _ := queries
  have h : Static k (args ctx.input n (code k) i base off t.address a) base off t n :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ctx.present,
      fun tag => ctx.tables (tag.imp (congrArg LinkRepair.Extracted.code)
        (congrArg LinkRepair.Extracted.code))⟩
  have run := Dispatch.apply h ord buf small
  have write : Direct.apply false buf (args ctx.input n (code k) i base off t.address a) = ok (.Ok false,dst) := by
    rw [run]
    simp only [show (args ctx.input n (code k) i base off t.address a).off = i from rfl,
      show (args ctx.input n (code k) i base off t.address a).addend = a from rfl,
      okWrite, respond,bind_ok,reply]
  simp [atSite,Values.fetch_eq syms,scalar_agrees h ord buf small,write]

def invoke (env : Environment) (n tag : Std.U32) (buf : Buffer)
    (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (a : Std.I64) :
    Result (Option Buffer) :=
  atSite (env.dispatch n tag t.size).input (env.symbols n t.address).toTable n tag buf i base off a

/-- The same output for every well-indexed object, job and input symbol. -/
def Applied (k : Kind) (buf : Buffer) (i : Std.Usize) (base off : Std.U64)
    (t : bald_elf_replace_reloc.Target) (a : Std.I64) (dst : Buffer) : Prop :=
  ∀ (n : Std.U32) (ctx : Prepared n (code k) t.size) (syms : Values.Input n t.address),
    atSite ctx.input syms.toTable n (code k) buf i base off a = ok (some dst)

theorem Applied.invoke_at {k : Kind} {buf : Buffer} {i : Std.Usize} {base off : Std.U64}
    {t : bald_elf_replace_reloc.Target} {a : Std.I64} {dst : Buffer}
    (h : Applied k buf i base off t a dst) (env : Environment) (n : Std.U32) :
    invoke env n (code k) buf i base off t a = ok (some dst) :=
  h n (env.dispatch n (code k) t.size) (env.symbols n t.address)

theorem applied {k : Kind} {buf : Buffer} {i : Std.Usize} {base off : Std.U64}
    {t : bald_elf_replace_reloc.Target} {a : Std.I64} {dst : Buffer}
    (ord : k ≠ .literal) (small : buf.val.length + 8 ≤ Std.Usize.max)
    (okWrite : Fresh.project k buf i base off t a = ok (some dst)) :
    Applied k buf i base off t a dst := by
  intro _ ctx syms
  exact atSite_writes ctx syms ord small okWrite

end LinkReference.Dispatch
