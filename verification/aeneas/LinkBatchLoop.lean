import LinkBatchStep
import LinkLegacyDecode
import LinkReferenceReplay

/-! Both executions start at the beginning of the relocation tables.
Every successful call returns the next iteration's entire buffer. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types

noncomputable def runRows (w : Loaded) (l : Layout)
    (id : Nat) (sec : Section) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) : List Nat → Buffer → Result (Option Buffer)
  | [],src => ok (some src)
  | pos :: tail,src => do
    let a ← decodeFor idx b f sec size pos
    match a with
    | none => ok none
    | some item =>
      let next ← match item with
        | .inl r => w.noop (scalar (atId l id).address) (sec.flags &&& 4 != 0) src r
        | .inr x => step w (scalar (atId l id).address) (sec.flags &&& 4 != 0) src x
      match next with
      | none => ok none
      | some buf => runRows w l id sec idx b f size tail buf

/-- One output buffer for the repair writer and any fresh layout
that supplies the live input rows of this file. -/
def Written (j : Job) (s : Symbols) (l : Layout) (id : Nat) (sec : Section)
    (idx : Nat) (b : ByteArray) (f : FileInfo) (size : b.size ≤ Std.Usize.max)
    (ps : List Nat) (src dst : Buffer) :=
  ∀ w, LoadedFor j l idx f s w → runRows w l id sec idx b f size ps src = ok (some dst)

section
variable {j : Job} {s : Symbols} {l : Layout} {id idx : Nat} {sec : Section}
    {b : ByteArray} {f : FileInfo} {size : b.size ≤ Std.Usize.max} {ps : List Nat}
    {src dst : Buffer}

theorem Written.normal (h : Written j s l id sec idx b f size ps src dst) (w : Writer) :
    runRows (w.load s) l id sec idx b f size ps src = ok (some dst) :=
  h _ (w.loaded ..)

theorem Written.supplied (h : Written j s l id sec idx b f size ps src dst)
    {input : Direct.ApplyInput} (supports : Provides j l idx f s input)
    {table : Dispatch.Values.Table} (values : SuppliesValues s table) :
    runRows (.fresh input table) l id sec idx b f size ps src =
      ok (some dst) ∧
    runRows (.repair s) l id sec idx b f size ps src = ok (some dst) :=
  ⟨h _ (.fresh input table supports values),h _ .repair⟩

end

/-- Select and load once, even when several records use the same symbol. -/
noncomputable def run (select : SelectorFn) (w : Writer) (j : Job) (l : Layout) (g : Global)
    (id : Nat) (sec : Section) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) : List Nat → Buffer → Result (Option Buffer) :=
  runRows (w.load (collect select j l g idx b f)) l id sec idx b f size

def contents (buf : Buffer) : List Nat := buf.val.map UScalar.val

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
variable {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section} {p : Part}
variable {size : b.size ≤ Std.Usize.max} {select : SelectorFn}

private theorem no_rela (read : readInfoAs 8 1 b = .ok f) (absent : f.table = 0)
    {pos : Nat} (real : Rela b f sec pos) : False := by
  obtain ⟨_,t,mem,kind,_⟩ := real
  have clean := List.all_eq_true.mp (anonymous_table read absent).2.2 t mem
  simp [symbolIndependent,Section.relocations,kind] at clean

/-- A symbol-free input has neither relocation tables nor synthetic
slots. Even an arbitrary loaded writer returns the original buffer. -/
theorem anonymous_section (read : readInfoAs 8 1 b = .ok f) (absent : f.table = 0)
    (sec : Section) (w : Loaded) (l : Layout) (id : Nat)
    (idx : Nat) (size : b.size ≤ Std.Usize.max) (src : Buffer) :
    count f = 0 ∧ rowOffsets f sec = [] ∧
      runRows w l id sec idx b f size (rowOffsets f sec) src = ok (some src) := by
  obtain ⟨empty,_,free⟩ := anonymous_table read absent
  have none : tablesFor f sec = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem
    have clean := List.all_eq_true.mp free t mem
    simp [symbolIndependent] at clean
    obtain ⟨_,_,rela,_⟩ := clean
    simp [rela]
  simp [count,empty,rowOffsets,none,offsetsOf,runRows]

theorem replay (ready : prepare r = .ok j) (file : Implements j l out)
    (pick : correct select j l) (mem : p ∈ j.parts)
    (widths : ∀ a ∈ sites j.source (oracle j.source.input), a.kind ≠ .literal → 4 ≤ a.kind.form.width) {ms : List ByteArray}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f)
    (partition : f.table ≠ 0 → Partitioned f)
    (symbols : f.symbols.size ≤ 2^32)
    (host : p.size + 8 ≤ Std.Usize.max)
    (g : Global) (callbacks : CallbackRows b f sec) {ps : List Nat} {rs : List Site}
    (count : p.size = sec.size)
    (order : Records b f sec idx p.block.id ps rs)
    (live : ∀ a ∈ rs, a ∈ sites j.source (oracle j.source.input))
    (src : Buffer) (len : src.val.length = p.size) :
    ∃ dst, (∀ s, SameRows s (collect select j l g idx b f) →
      Written j s l p.block.id sec idx b f size ps src dst) ∧
      Replays out (atId l p.block.id).address rs (contents src) (contents dst) := by
  induction order generalizing src with
  | nil => exact ⟨src,fun _ _ _ _ => rfl,Replays.empty ..⟩
  | @marker pos tail rest valid skip _ ih =>
    obtain ⟨r,get,nop,_,within,_⟩ := noop_read (idx := idx) size valid skip
    have marker : decodeFor idx b f sec size pos = ok (some (.inl r)) := by
      simp [decodeFor,get]
    have bounded : r.offset.val ≤ src.val.length := by omega
    obtain ⟨dst,written,same⟩ := ih live src len
    refine ⟨dst,?_,same⟩
    intro s sameRows w supplied
    simp only [runRows,marker,bind_ok,noop_ok _ _ _ src r nop bounded,written s sameRows w supplied]
  | @cons pos a tail rest row _ ih =>
    have boundary := partition (fun absent => no_rela read absent row.1)
    obtain ⟨x,get,den,indexed⟩ := decodedFor size read row.1
      (Nat.lt_of_lt_of_le boundary.nonempty boundary.bound) callbacks row.2
    have active := live a List.mem_cons_self
    have owner := row.2.owner
    obtain ⟨room,buf,next,frame⟩ :=
      step_ok ready file pick active (widths a active) den indexed archive member read size boundary symbols mem owner g (sec.flags &&& 4 != 0) src len host
    have one : Replays out (atId l p.block.id).address [a] (contents src) (contents buf) := by
      rw [← owner]
      apply Replays.store file (supported ready) active
      · simpa only [contents,List.length_map,len] using room
      · simpa only [contents,List.map_take,List.map_drop] using frame
    have length : buf.val.length = p.size := by
      simpa only [contents,List.length_map,len] using one.1
    obtain ⟨dst,runTail,more⟩ := ih (fun y m => live y (List.mem_cons_of_mem _ m)) buf length
    refine ⟨dst,?_,one.cons more⟩
    intro s sameRows w supplied
    simp only [runRows,get,bind_ok,next s sameRows w supplied,runTail s sameRows w supplied]

end LinkReference.Batch
