import LinkDispatchWrite

/-! Feed the decoded Rust RELA row and the selected definition into
the full translated x86-64 writer. The ambient object, job and layout
can vary by site. The object's file must index its file-globals table. -/
open Aeneas Aeneas.Std Result
open LinkRepair.Extracted LinkReference.Extracted LinkLayout
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Environment where
  input : Direct.ApplyInput
  present : FilePresent input

/-- Supply values for the unused fields of a one-file input. Only
the file ID and its entry in the global table affect FilePresent. -/
private def seed : Direct.ApplyInput := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

private def sample : Direct.ApplyInput :=
  let row : Slice Direct.bald_input_types.GlobalId := ⟨0,.nil,Nat.zero_le _⟩
  let g := { seed.resolution with file_globals := ⟨1,.cons row .nil,by scalar_tac⟩ }
  let j := { seed.job with «section» := ⟨0#u32,0#u32⟩ }
  { seed with job := j, resolution := g }

/-- A witness that the universal statement in Applied has inputs. -/
def Environment.singleton : Environment :=
  let row : Slice Direct.bald_input_types.GlobalId := ⟨0,.nil,Nat.zero_le _⟩
  ⟨sample,row,by
    change [row][(UScalar.cast .Usize 0#u32).val]? = some row
    have h : (UScalar.cast .Usize 0#u32).val = 0 := by scalar_tac
    rw [h]; rfl⟩

/-- Bind the one live external query to the size supplied by resolution.
The dispatcher also works with any implementation agreeing at this query. -/
@[instance_reducible] def queries (t : bald_elf_replace_reloc.Target) : Direct.Calls where
  size _ _ _ _ _ := ok (some t.size)

def args (env : Environment) (n tag : Std.U32) (i : Std.Usize) (base off : Std.U64)
    (t : bald_elf_replace_reloc.Target) (a : Std.I64) :
    Direct.ApplyInput :=
  { env.input with
    job := { env.input.job with addr := base }
    layout := { env.input.layout with
      shared := false, pie := false, lld := false, dynamic := none, unapplied := none }
    rela := ⟨off, ⟨BitVec.ofNat 64 (tag.val + 2^32 * n.val)⟩, a⟩
    shared_dyn := none
    branch_routes := none
    off := i
    rtype := tag
    sym_idx := UScalar.cast .Usize n
    symbol := UScalar.hcast .I64 t.address
    addend := a
    place := UScalar.hcast .I64 (core.num.U64.wrapping_add base off) }

def invoke (env : Environment) (n tag : Std.U32) (buf : Buffer)
    (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (a : Std.I64) :
    Result (Option Buffer) := do
  let reply ← @Direct.apply (queries t) false buf (args env n tag i base off t a)
  match reply with
  | (.Ok false,dst) => ok (some dst)
  | _ => ok none

/-- The same output for every well-indexed object, job and input symbol. -/
def Applied (k : Kind) (buf : Buffer) (i : Std.Usize) (base off : Std.U64)
    (t : bald_elf_replace_reloc.Target) (a : Std.I64) (dst : Buffer) : Prop :=
  ∀ (env : Environment) (n : Std.U32),
    invoke env n (code k) buf i base off t a = ok (some dst)

theorem applied {k : Kind} {buf : Buffer} {i : Std.Usize} {base off : Std.U64}
    {t : bald_elf_replace_reloc.Target} {a : Std.I64} {dst : Buffer}
    (ord : k ≠ .literal) (small : buf.val.length + 8 ≤ Std.Usize.max)
    (okWrite : Fresh.project k buf i base off t a = ok (some dst)) :
    Applied k buf i base off t a dst := by
  intro env n
  let _ := queries t
  have h : Static k (args env n (code k) i base off t a) base off t n :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,env.present,fun _ => rfl⟩
  have run := Dispatch.apply h ord buf small
  have write : Direct.apply false buf (args env n (code k) i base off t a) = ok (.Ok false,dst) := by
    rw [run]
    simp only [show (args env n (code k) i base off t a).off = i from rfl,
      show (args env n (code k) i base off t a).addend = a from rfl,
      okWrite, respond,bind_ok,reply]
  simp [invoke,write]

end LinkReference.Dispatch
