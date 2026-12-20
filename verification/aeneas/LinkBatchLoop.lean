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

noncomputable def run (select : SelectorFn) (w : Writer) (j : Job) (l : Layout) (g : Global)
    (id : Nat) (exec : Bool) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (size : b.size ≤ Std.Usize.max) : List Nat → Buffer → Result (Option Buffer)
  | [],src => ok (some src)
  | pos :: tail,src => do
    let a ← decode idx b f size pos
    match a with
    | none => ok none
    | some x =>
      let next ← step select w j l g id exec src x
      match next with
      | none => ok none
      | some buf => run select w j l g id exec idx b f size tail buf

def contents (buf : Buffer) : List Nat := buf.val.map UScalar.val

private theorem pair {ps : List Nat} {rs : List Site} {P : Nat → Site → Prop}
    (len : rs.length = ps.length)
    (each : ∀ (i pos : Nat), ps[i]? = some pos → ∃ a, rs[i]? = some a ∧ P pos a) :
    List.Forall₂ P ps rs := by
  induction ps generalizing rs with
  | nil =>
    have e : rs = [] := List.eq_nil_of_length_eq_zero len
    subst rs
    exact .nil
  | cons pos tail ih =>
    cases rs with
    | nil => simp at len
    | cons a rest =>
      obtain ⟨x,h,row⟩ := each 0 pos rfl
      have eq : a = x := Option.some.inj h
      subst x
      exact .cons row (ih (Nat.succ.inj len) (fun i p atPos => by
        simpa using each (i+1) p (by simpa using atPos)))

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
variable {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section} {p : Part}
variable {size : b.size ≤ Std.Usize.max} {select : SelectorFn}

theorem replay (ready : prepare r = .ok j) (file : Implements j l out)
    (pick : correct select j l) (mem : p ∈ j.parts) (read : readInfoAs 8 1 b = .ok f)
    (host : p.size + 8 ≤ Std.Usize.max)
    (g : Global) (exec : Bool) {ps : List Nat} {rs : List Site}
    (order : List.Forall₂ (fun pos a => Rela b f sec pos ∧ Record idx b f p.block.id pos a) ps rs)
    (live : ∀ a ∈ rs, a ∈ sites j.source (oracle j.source.input))
    (src : Buffer) (len : src.val.length = p.size) :
    ∃ dst, (∀ w, run select w j l g p.block.id exec idx b f size ps src = ok (some dst)) ∧
      Replays out (atId l p.block.id).address rs (contents src) (contents dst) := by
  induction order generalizing src with
  | nil => exact ⟨src,fun _ => rfl,Replays.empty ..⟩
  | @cons pos a tail rest row _ ih =>
    obtain ⟨x,get,den⟩ := decoded size read row.1 row.2
    have active := live a List.mem_cons_self
    have owner := row.2.owner
    obtain ⟨room,buf,next,frame⟩ := step_ok ready file pick active den mem owner g exec src len host
    have one : Replays out (atId l p.block.id).address [a] (contents src) (contents buf) := by
      rw [← owner]
      apply Replays.store file (supported ready) active
      · simpa only [contents,List.length_map,len] using room
      · simpa only [contents,List.map_take,List.map_drop] using frame
    have length : buf.val.length = p.size := by
      simpa only [contents,List.length_map,len] using one.1
    obtain ⟨dst,runTail,more⟩ := ih (fun y m => live y (List.mem_cons_of_mem _ m)) buf length
    refine ⟨dst,?_,one.cons more⟩
    intro w
    simp only [run,get,bind_ok,next,runTail]

theorem ordered {rs : List Site} (rows : Rows idx b f sec p.block.id rs) :
    List.Forall₂ (fun pos a => Rela b f sec pos ∧ Record idx b f p.block.id pos a)
      (rowOffsets f sec) rs :=
  pair rows.2.1 fun i pos atPos => by
    obtain ⟨a,m,h⟩ := rows.2.2 i pos atPos
    exact ⟨a,m,(rows.1 pos).mp (List.mem_iff_getElem?.mpr ⟨i,atPos⟩),h⟩

end LinkReference.Batch
