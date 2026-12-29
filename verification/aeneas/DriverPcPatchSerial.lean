import DriverPcPatch
import DriverSerialCaller

/-! Run a selected share after scratch selection and cache binding.
This proves one step of the existing serial caller for an arbitrary tail. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionDeferred DriverProductionPublish DriverFieldTransfer LinkRoutes

namespace DriverPcPatch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]
  {q : Part σ L} {r : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64}

/-- Inputs to the constructor and the read, before executing any row.
Both the full and the compact representation are admitted by View. -/
structure Site (q : Part σ L) (r : bald_elf_abi.Rela) (n : Std.U32) (w : Std.U64) : Prop where
  tables : ∃ vs fs f, Apply.Tables q.job q.obj q.layout vs fs ∧
    vs.val[n.val]? = some w ∧ fs.val[n.val]? = some f ∧ f &&& SPECIAL = 0#u8
  live : w ≠ 0#u64
  record : ∃ rows x, View q.relas rows ∧ rows[q.first.val]? = some x ∧ copyRow x = r
  next : q.stop.val = q.first.val + 1
  code : r.r_info.val % 2^32 = 2
  symbol : r.r_info.val / 2^32 = n.val
  lo : q.base.val ≤ r.r_offset.val
  hi : q.base.val + q.dst.val.length < UScalar.size .Usize
  room : r.r_offset.val + 4 ≤ q.base.val + q.dst.val.length
  alloc : q.dst.val.length ≤ Std.Usize.max / 2
  reach : let x := delta w.val r.r_addend.val (q.job.addr.val + r.r_offset.val);
          -2^31 ≤ x ∧ x < 2^31

def position (q : Part σ L) := q.job.output.start.val + q.base.val

/-- Select the four bytes in the returned slice using the record and
share base. Projecting a trace never converts a failed call into stores. -/
def observe (q : Part σ L) : Result (Option Stores) := do
  let x ← q.relas.at q.first
  let (status,_,u) ← q.execute
  match status with
  | .Ok false => ok (some (contribution (position q) q.dst (fieldPiece (localOff x q.base).val u)))
  | _ => ok none

theorem runShare (h : Site q r n w) :
    ∃ S u, q.make = ok S ∧ S.job = q.job ∧ S.base = q.base ∧
      Executed false false q.look S q.state q.dst q.relas q.first q.stop r w u ∧
      q.execute = ok (.Ok false,q.state,u) ∧
      observe q = ok (some (contribution (position q) q.dst (fieldPiece (localOff r q.base).val u))) := by
  obtain ⟨vs,fs,f,tables,value,flag,free⟩ := h.tables
  obtain ⟨S,made,settled,job,_,base,values,flags⟩ :=
    Apply.new_settled false q.job q.obj q.resolution q.layout q.src q.base tables
  have plain : Apply.Plainly q.look q.state S n w := by
    refine ⟨by rw [values]; exact value,⟨f,?_,free⟩,miss q _ _,h.live⟩
    rw [flags,List.getElem?_take_of_lt (List.getElem?_eq_some_iff.mp value).1,flag]
  obtain ⟨rows,x,view,listed,eq⟩ := h.record
  have read : q.relas.at q.first = ok r := by rw [← eq]; exact view.read listed
  obtain ⟨kind,sym⟩ := decode h.code h.symbol
  obtain ⟨u,ran⟩ := fallback false false q.dst settled plain read h.next kind sym
    (by rw [base]; exact h.lo) (by rw [base]; exact h.hi)
    (by rw [base]; exact h.room) h.alloc (by rw [job]; exact h.reach)
  have exec : q.execute = ok (.Ok false,q.state,u) := by
    simp only [Part.execute,Part.make,made,bind_tc_ok,ran.loopRun]
  exact ⟨S,u,made,job,base,ran,exec,by simp only [observe,read,exec,bind_ok,uncurry]⟩

/-- The actual caller appends the complete slice. Its memory effect
is also the copy and edit trace used by the publication proof. -/
theorem serialStep (h : Site q r n w) (notes acc : Stores) (tail : List (Part σ L)) :
    ∃ u : Slice Std.U8,
      let ws := contribution (position q) q.dst (fieldPiece (localOff r q.base).val u)
      observe q = ok (some ws) ∧
      DriverSerialCaller.execute notes acc (q :: tail) =
        DriverSerialCaller.execute notes
          (acc ++ DriverSerialCaller.emit q (LinkBytes.bytes u.val)) tail ∧
      ∀ b : ByteArray, position q + q.dst.val.length ≤ b.size →
        write b (DriverSerialCaller.emit q (LinkBytes.bytes u.val)) = write b ws := by
  obtain ⟨S,u,_,_,base,ran,exec,observed⟩ := runShare h
  have stores := ran.writes
  rw [base] at stores
  refine ⟨u,observed,?_,fun _ room => sameWrite stores room⟩
  rw [DriverSerialCaller.step]
  simp only [propagate,exec,bind_ok,uncurry]

#print axioms runShare
#print axioms serialStep
end DriverPcPatch
