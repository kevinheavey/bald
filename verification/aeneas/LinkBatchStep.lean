import LinkBatchSizes
import LinkSlotInput
import LinkSlotBase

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
  | fresh (first : Bool) (file : bald_output_apply_merge.bald_input_types.ObjectFile)
      (ambient : Direct.ApplyInput) (slots : Slots.Base)
  | repair

inductive Loaded where
  | fresh (layout : Direct.ApplyInput) (symbols : Dispatch.Values.Table)
  | repair (symbols : Symbols)

def Writer.load (w : Writer) (s : Symbols) : Loaded :=
  match w with
  | .fresh first file ambient slots =>
    .fresh (s.configure ambient) (Slots.table slots s first file)
  | .repair => .repair s

/-- A fresh layout may use any physical file and resolution tables
that supply the size required at each live use. Only a SIZE tag
demands a size entry in the prepared dispatch context. -/
def Provides (j : Job) (l : Layout) (idx : Nat) (obj : FileInfo) (s : Symbols)
    (layout : Direct.ApplyInput) :=
  ∀ {a}, a ∈ sites j.source (oracle j.source.input) → ∀ {x : Action},
    x.denotes a → x.indexed idx obj → ∀ {t : Destination},
    s.rows[x.row.sym.val]? = some (some t) →
    Addressed t a.kind (place l (oracle j.source.input) a).target →
    ∃ ctx : Dispatch.Prepared x.row.sym (code x.kind) t.size, ctx.input = layout

/-- The address and the flag at an original ELF slot must let the
translated merge reader fetch the selected destination directly.
The bits for wide addresses, imports and discards are immaterial. -/
def SuppliesValues (s : Symbols) (table : Dispatch.Values.Table) :=
  Slots.Shape s → ∀ {n : Std.U32} {t : Destination}, s.rows[n.val]? = some (some t) →
    (t.weak_undefined → t.address.val = 0) →
      ∃ i : Dispatch.Values.Input n t.address, i.toTable = table

theorem normalized_values (s : Symbols) (slots : Slots.Base) (first : Bool)
    (file : bald_output_apply_merge.bald_input_types.ObjectFile) :
    SuppliesValues s (Slots.table slots s first file) := by
  intro shape n t hit weak
  exact ⟨Slots.input slots first file shape hit weak,rfl⟩

inductive LoadedFor (j : Job) (l : Layout) (idx : Nat) (obj : FileInfo) (s : Symbols) : Loaded → Prop
  | fresh (ambient table) (provided : Provides j l idx obj s ambient)
      (values : SuppliesValues s table) : LoadedFor j l idx obj s (.fresh ambient table)
  | repair : LoadedFor j l idx obj s (.repair s)

theorem Writer.loaded (w : Writer) (j : Job) (l : Layout) (idx : Nat) (obj : FileInfo) (s : Symbols) :
    LoadedFor j l idx obj s (w.load s) := by
  cases w with
  | repair => exact .repair
  | fresh first file ambient slots =>
    refine .fresh _ _ ?_ (normalized_values s slots first file)
    intro a _ x _ _ t hit addressed
    exact ⟨Symbols.prepared ambient (code x.kind) hit fun h => (addressed.1 h).2,rfl⟩

def step (w : Loaded) (base : Std.U64) (exec : Bool) (buf : Buffer)
    (x : Action) : Result (Option Buffer) := do
  match w with
  | .fresh layout symbols =>
    let offset ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from x.row.offset
    match offset with
    | .Err _ => ok none
    | .Ok i =>
      Dispatch.atSite layout symbols x.row.sym x.row.kind buf i base x.row.offset x.row.addend
  | .repair s =>
    match s.rows[x.row.sym.val]? with
    | some (some t) =>
      let reply ← bald_elf_replace_reloc.apply buf base exec
        (x.row.kind,x.row.offset,x.row.addend) t staticMode
      match reply with
      | (.Ok none,dst) => ok (some dst)
      | _ => ok none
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
def Loaded.noop (w : Loaded) (base : Std.U64) (exec : Bool) (src : Buffer) (r : Raw) :
    Result (Option Buffer) := do
  if r.offset.val ≤ src.val.length then
    match w with
    | .fresh _ _ => ok (some src)
    | .repair _ =>
      let reply ← bald_elf_replace_reloc.apply src base exec (r.kind,r.offset,r.addend)
        nullTarget staticMode
      match reply with
      | (.Ok none,dst) => ok (some dst)
      | _ => ok none
  else ok none

theorem noop_ok (w : Loaded) (base : Std.U64) (exec : Bool) (src : Buffer) (r : Raw)
    (tag : r.kind.val = 0) (inRange : r.offset.val ≤ src.val.length) :
    w.noop base exec src r = ok (some src) := by
  cases w <;> simp [Loaded.noop,inRange,repair_none src base exec r nullTarget tag inRange]

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {x : Action} {a : Site}

theorem step_ok (ready : prepare r = .ok j) (file : Implements j l out)
    {selector : SelectorFn} (pick : correct selector j l) (live : a ∈ sites j.source (oracle j.source.input))
    (wide : a.kind ≠ .literal → 4 ≤ a.kind.form.width)
    {idx : Nat} {obj : FileInfo} (den : x.denotes a) (indexed : x.indexed idx obj)
    {ms : List ByteArray} {b : ByteArray} (archive : r.members = .ok ms)
    (member : (r.regular ++ ms)[idx]? = some b) (read : readInfoAs 8 1 b = .ok obj)
    (size : b.size ≤ Std.Usize.max)
    (partition : Partitioned obj) (symbols : obj.symbols.size ≤ 2^32)
    {p : Part} (mem : p ∈ j.parts) (owner : a.owner = p.block.id)
    (g : Global) (exec : Bool) (buf : Buffer)
    (len : buf.val.length = p.size) (host : p.size + 8 ≤ Std.Usize.max) :
    let field := place l (oracle j.source.input) a
    a.offset + field.write.bytes.length ≤ p.size ∧
    ∃ dst : Buffer, (∀ s, SameRows s (collect selector j l g idx b obj) → ∀ w,
      LoadedFor j l idx obj s w → step w
        (scalar (atId l p.block.id).address) exec buf x = ok (some dst)) ∧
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
  obtain ⟨t,hit,addressed⟩ :=
    collected ready file pick archive member read size partition live den indexed g
  have action := den
  have validTarget := addressed
  obtain ⟨weak,plain,val⟩ := addressed
  obtain ⟨kind,ord,tag,offset,add,_,_⟩ := den
  rw [← kind] at val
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
  have shared : WordField x.kind := ⟨ord,by rw [kind]; exact wide (kind ▸ ord)⟩
  obtain ⟨dst,repair,fresh,frame⟩ :=
    Fresh.write_target t (fun h => (weak h).1) plain u shared rfl (fun _ => rfl) i idx
      (by change buf.val.length + 8 ≤ _; omega) enc
  rw [idx,offset] at frame
  refine ⟨within,dst,?_,frame⟩
  intro s same w supplied
  rw [← same.rows] at hit
  cases supplied with
  | fresh ambient table provided values =>
    obtain ⟨ctx,rfl⟩ := provided live action indexed hit validTarget
    have shape : Slots.Shape s := by
      constructor
      · rw [same.boundary,same.rows]
        exact (Slots.shape partition symbols).boundary
      · rw [same.rows]
        exact (Slots.shape partition symbols).count
    obtain ⟨input,rfl⟩ := values shape hit fun h => (weak h).1
    rw [step,cast,bind_ok,tag]
    exact fresh x.row.sym ctx input
  | repair =>
    change bald_elf_replace_reloc.apply buf (scalar (atId l p.block.id).address) exec
      (code x.kind,x.row.offset,x.row.addend) t staticMode = _ at repair
    simp only [step,hit,tag,repair,bind_ok]

end LinkReference.Batch
