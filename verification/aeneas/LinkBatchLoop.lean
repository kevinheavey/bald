import LinkBatchStep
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
    (id : Nat) (exec : Bool) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) : List Nat → Buffer → Result (Option Buffer)
  | [],src => ok (some src)
  | pos :: tail,src => do
    let a ← decode idx b f size pos
    match a with
    | none => ok none
    | some item =>
      let next ← match item with
        | .inl r => w.noop (scalar (atId l id).address) exec src r
        | .inr x => step w (scalar (atId l id).address) exec src x
      match next with
      | none => ok none
      | some buf => runRows w l id exec idx b f size tail buf

/-- Select and load once, even when several records use the same symbol. -/
noncomputable def run (select : SelectorFn) (w : Writer) (j : Job) (l : Layout) (g : Global)
    (id : Nat) (exec : Bool) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) : List Nat → Buffer → Result (Option Buffer) :=
  runRows (w.load (collect select j l g idx b f)) l id exec idx b f size

def contents (buf : Buffer) : List Nat := buf.val.map UScalar.val

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
variable {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section} {p : Part}
variable {size : b.size ≤ Std.Usize.max} {select : SelectorFn}

theorem replay (ready : prepare r = .ok j) (file : Implements j l out)
    (pick : correct select j l) (mem : p ∈ j.parts) {ms : List ByteArray}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (partition : Partitioned f) (symbols : f.symbols.size ≤ 2^32)
    (host : p.size + 8 ≤ Std.Usize.max)
    (g : Global) (exec : Bool) {ps : List Nat} {rs : List Site}
    (count : p.size = sec.size)
    (order : Records b f sec idx p.block.id ps rs)
    (live : ∀ a ∈ rs, a ∈ sites j.source (oracle j.source.input))
    (src : Buffer) (len : src.val.length = p.size) :
    ∃ dst, (∀ s, SameRows s (collect select j l g idx b f) → ∀ w : Writer,
      runRows (w.load s) l p.block.id exec idx b f size ps src = ok (some dst)) ∧
      Replays out (atId l p.block.id).address rs (contents src) (contents dst) := by
  induction order generalizing src with
  | nil => exact ⟨src,fun _ _ _ => rfl,Replays.empty ..⟩
  | @marker pos tail rest valid skip _ ih =>
    obtain ⟨r,get,nop,_,within,_⟩ := noop_read (idx := idx) size valid skip
    have bounded : r.offset.val ≤ src.val.length := by omega
    obtain ⟨dst,written,same⟩ := ih live src len
    refine ⟨dst,?_,same⟩
    intro s sameRows w
    simp only [runRows,get,bind_ok,noop_ok _ _ _ src r nop bounded,written s sameRows w]
  | @cons pos a tail rest row _ ih =>
    obtain ⟨x,get,den,indexed⟩ := decoded size read row.1 row.2
    have active := live a List.mem_cons_self
    have owner := row.2.owner
    obtain ⟨room,buf,next,frame⟩ :=
      step_ok ready file pick active den indexed archive member read size partition symbols mem owner g exec src len host
    have one : Replays out (atId l p.block.id).address [a] (contents src) (contents buf) := by
      rw [← owner]
      apply Replays.store file (supported ready) active
      · simpa only [contents,List.length_map,len] using room
      · simpa only [contents,List.map_take,List.map_drop] using frame
    have length : buf.val.length = p.size := by
      simpa only [contents,List.length_map,len] using one.1
    obtain ⟨dst,runTail,more⟩ := ih (fun y m => live y (List.mem_cons_of_mem _ m)) buf length
    refine ⟨dst,?_,one.cons more⟩
    intro s sameRows w
    simp only [runRows,get,bind_ok,next s sameRows w,runTail s sameRows w]

end LinkReference.Batch
