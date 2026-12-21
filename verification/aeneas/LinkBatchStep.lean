import LinkBatchLookup

/-! A batch consists of two runs over the same records. Each run
starts with the physical input section. A later call consumes the
slice returned by its predecessor. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types

inductive Writer where
  | fresh (site : Action → Dispatch.Environment)
  | repair

def Writer.write (w : Writer) (x : Action) (buf : Buffer) (base : Std.U64)
    (exec : Bool) (t : Destination) : Result (Option Buffer) := do
  match w with
  | .fresh site =>
    let offset ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x.row.offset
    match offset with
    | .Err _ => ok none
    | .Ok i => Dispatch.invoke (site x) x.row.sym x.row.kind buf i base x.row.offset t x.row.addend
  | .repair =>
    let reply ← bald_elf_replace_reloc.apply buf base exec
      (x.row.kind,x.row.offset,x.row.addend) t staticMode
    match reply with
    | (.Ok none,dst) => ok (some dst)
    | _ => ok none

/-- The repair writer handles a NONE entry before inspecting the target. -/
theorem repair_none (src : Buffer) (base : Std.U64) (exec : Bool) (r : Raw)
    (target : Destination) (tag : r.kind.val = 0) (inRange : r.offset.val ≤ src.val.length) :
    bald_elf_replace_reloc.apply src base exec (r.kind,r.offset,r.addend)
      target staticMode = ok (.Ok none,src) := by
  obtain ⟨i,cast,_⟩ := castPos r.offset (inRange.trans src.property)
  have code : r.kind = 0#u32 := UScalar.eq_of_val_eq tag
  unfold bald_elf_replace_reloc.apply
  dsimp only [Aeneas.Std.uncurry]
  simp only [cast,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    lift,bind_ok,code]
  rfl

/-- A fresh link checks the offset and skips the special symbol-free
row before dispatch. A repair passes the row to the Rust writer. -/
def Writer.noop (w : Writer) (base : Std.U64) (exec : Bool) (src : Buffer) (r : Raw) :
    Result (Option Buffer) := do
  if r.offset.val ≤ src.val.length then
    match w with
    | .fresh _ => ok (some src)
    | .repair =>
      let reply ← bald_elf_replace_reloc.apply src base exec (r.kind,r.offset,r.addend)
        nullTarget staticMode
      match reply with
      | (.Ok none,dst) => ok (some dst)
      | _ => ok none
  else ok none

theorem noop_ok (w : Writer) (base : Std.U64) (exec : Bool) (src : Buffer) (r : Raw)
    (tag : r.kind.val = 0) (inRange : r.offset.val ≤ src.val.length) :
    w.noop base exec src r = ok (some src) := by
  cases w <;> simp [Writer.noop,inRange,repair_none src base exec r nullTarget tag inRange]

def step (selector : SelectorFn) (w : Writer) (j : Job) (l : Layout) (g : Global) (id : Nat) (exec : Bool)
    (buf : Buffer) (x : Action) : Result (Option Buffer) := do
  let u := buildUse j l id exec buf x
  let found ← selector j l g u x
  match found with
  | .resolved t => w.write x buf u.base exec t
  | _ => ok none

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {x : Action} {a : Site}

theorem step_ok (ready : prepare r = .ok j) (file : Implements j l out)
    {selector : SelectorFn} (pick : correct selector j l) (live : a ∈ sites j.source (oracle j.source.input))
    (den : x.denotes a) {p : Part} (mem : p ∈ j.parts) (owner : a.owner = p.block.id)
    (g : Global) (exec : Bool) (buf : Buffer)
    (len : buf.val.length = p.size) (host : p.size + 8 ≤ Std.Usize.max) :
    let field := place l (oracle j.source.input) a
    a.offset + field.write.bytes.length ≤ p.size ∧
    ∃ dst : Buffer, (∀ w, step selector w j l g p.block.id exec buf x = ok (some dst)) ∧
      dst.val.map UScalar.val = (buf.val.take a.offset).map UScalar.val ++ field.write.bytes ++
        (buf.val.drop (a.offset + field.write.bytes.length)).map UScalar.val := by
  intro f
  let u := buildUse j l p.block.id exec buf x
  obtain ⟨q,m,atQ,_,fit⟩ := (supported ready).2.2.2.2.2 a live
  have equal := part_unique ready m mem (atQ.trans owner)
  subst q
  have within : a.offset + f.write.bytes.length ≤ p.size := by rw [Field.length]; exact fit
  have wordEq : (scalar (atId l p.block.id).address : Std.U64).val = (atId l p.block.id).address :=
    scalar64 (by have bound := base_fits file mem; omega)
  obtain ⟨t,found,weak,plain,val⟩ := pick live den g p.block.id exec buf
  obtain ⟨kind,ord,tag,offset,add,_⟩ := den
  have exactField : u.operand.field (operandValue x.kind t).val = f := by
    rw [Operand.field,val]
    simp only [u,Use.operand,buildUse,wordEq,f,place,owner,offset,add,kind]
  have valid : f.fits out.size := file.2.valid.1.1 _ (file.2.field live)
  have accepts := ((Bool.and_eq_true _ _).mp valid).2
  have inBounds : x.row.offset.val + f.width ≤ buf.val.length := by rw [len,offset]; exact fit
  have enc : u.operand.encode (operandValue x.kind t).val = some f.write := by
    simp only [Operand.encode,exactField]
    apply ite_eq_left
    exact (Bool.and_eq_true ..).mpr ⟨by rw [show u.operand.kind = f.kind from kind]; exact accepts,
      decide_eq_true inBounds⟩
  obtain ⟨i,cast,idx⟩ := castPos x.row.offset (by omega)
  obtain ⟨dst,repair,fresh,frame⟩ :=
    Fresh.write_target t weak plain u ord rfl (fun _ => rfl) i idx (by change buf.val.length + 8 ≤ _; omega) enc
  rw [idx,offset] at frame
  refine ⟨within,dst,?_,frame⟩
  intro w
  rw [step,found,bind_ok]
  change w.write x buf u.base exec t = ok (some dst)
  cases w with
  | fresh site =>
    rw [Writer.write,cast,bind_ok,tag]
    exact fresh (site x) x.row.sym
  | repair =>
    change bald_elf_replace_reloc.apply buf _ exec (code x.kind,x.row.offset,x.row.addend)
      t staticMode = _ at repair
    rw [Writer.write,tag,repair,bind_ok]

end LinkReference.Batch
