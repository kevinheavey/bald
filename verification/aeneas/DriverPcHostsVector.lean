import DriverPcHostsSerial

/-! The serial and placement translations have distinct Rust namespaces.
Copy all sixteen fields. The script-name marker set by empty_section
differs from LayoutExample.made even in the absence of a script. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial.bald_layout_merge_types (OutputSection)
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcHosts
open LoadStage DriverPcWritable
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def project (s : OutputSection) : Step.Section :=
  ⟨s.name,s.flags,s.sh_type,s.script_command,s.align,s.size,s.entsize,s.addr,s.lma,s.offset,
   s.rank,s.mbind_node,s.inputs,s.script_name_primary,s.backend_metadata,s.script_input_policy⟩

def vector (out : OutSecs) := over project out.secs.slice

def primary (s : Step.Section) : Step.Section := {s with script_name_primary := true}

def Corresponds (actual legacy : Step.Section) : Prop :=
  legacy.script_name_primary = false ∧ actual = primary legacy

theorem marker : project (changed aData data) ≠ datum := by
  intro h
  exact Bool.false_ne_true (congrArg (·.script_name_primary) h.symm)

theorem projected {out rows} (run : Run PC.program out rows) :
    (vector out).val = (hosts PC.program).map primary ∧
    List.Forall₂ Corresponds (vector out).val (hosts PC.program) ∧
    (vector out).val.map (fun s => (OutputNames.bytes s.name,s.sh_type.val,s.flags.val,
      s.align.val,s.size.val,s.inputs.val)) =
      [(LinkReserved.ascii ".text",1,6,1,9,1),(LinkReserved.ascii ".data",1,3,1,2,1),
       (LinkReserved.ascii ".bss",8,3,1,0,1)] := by
  have e : (vector out).val = finalRows.map project := by
    rw [vector,over,Slice.from_val]
    exact congrArg (List.map project) run.exact.1.secs
  rw [e,concrete]
  refine ⟨rfl,.cons ⟨rfl,rfl⟩ (.cons ⟨rfl,rfl⟩ (.cons ⟨rfl,rfl⟩ .nil)),?_⟩
  decide +kernel

theorem members {out rows} (run : Run PC.program out rows) (s : Step.Section) :
    s ∈ (vector out).val ↔ s = primary code ∨ s = primary datum ∨ s = primary tail := by
  rw [(projected run).1,concrete]
  simp

namespace Actual
def code := primary DriverPcWritable.code
def datum := primary DriverPcWritable.datum
def tail := primary DriverPcWritable.tail

private theorem each {xs : Slice Step.Section} (h : xs.val.Perm [code,datum,tail])
    {P : Step.Section → Prop} (a : P code) (b : P datum) (c : P tail) : ∀ s ∈ xs.val, P s := by
  intro s m
  have k := h.subset m
  simp at k
  rcases k with rfl|rfl|rfl <;> assumption

theorem ready {xs : Slice Step.Section} (h : xs.val.Perm [code,datum,tail]) : DefaultOrder.Inputs false xs := by
  refine ⟨by rw [h.length_eq]; scalar_tac,each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_,
    each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_,each h ?_ ?_ ?_⟩
  all_goals first
    | decide
    | exact fun _ h => absurd h (by decide)
    | exact ⟨fun _ => by decide,fun _ => by decide⟩
    | exact fun _ _ h => absurd (LayoutExample.short (by simp [code,primary,DriverPcWritable.code,host,LayoutExample.text,LayoutExample.made])) h
    | exact fun r _ => LayoutExample.plain rfl rfl false (by decide) (fun k => by
        by_cases e : k = 34
        · subst k; decide
        · simp only [RelroNames.kept,show (k == 34) = false from beq_eq_false_iff_ne.mpr e]
          decide) (by decide) r

def ordered := [ranked false code,ranked false datum,ranked false tail]

theorem batch {xs : Slice Step.Section} {order : Slice LoadBody.Id}
    (row : LoadBody.Ordered xs order ordered)
    (whole : ∀ k s, xs.val[k]? = some s → k ∈ order.val.map LoadBody.number) :
    Batch xs order ordered PC.program.options.now := by
  rw [request.2.2.2.2.1]
  refine ⟨row,whole,by simp [ordered],by decide,?_,?_,?_,?_,?_⟩
  all_goals
    intro s m
    simp only [ordered,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
  all_goals first
    | exact ⟨by decide,by decide,by decide⟩
    | decide
    | exact fun h => absurd h.1 (by decide)
    | exact fun h => h.2 rfl
    | exact ⟨(LayoutExample.asked rfl false).trans (congrArg ok (by decide)),LayoutExample.no_header rfl rfl⟩

/-- The same permutation-invariant order and address proofs, applied
to the actual marker values. No normalization of the caller's fields. -/
theorem pass {before : Slice Step.Section} (merge : before.val.Perm ((hosts PC.program).map primary)) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given before)
        (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys ordered ids.slice v n o a scan last := by
  rw [concrete] at merge
  change before.val.Perm [code,datum,tail] at merge
  obtain ⟨ids,xs,run,row,whole⟩ := arrange (ready merge) merge rfl rfl rfl rfl (by decide) (by decide)
  obtain ⟨ys,v,n,o,a,scan,last,ok⟩ := pc_address_pass (site_ok ids.slice)
    (x := ranked false code) (y := ranked false datum) (z := ranked false tail)
    (batch row whole) rfl rfl rfl (by decide) (by decide) ids.slice ⟨fun _ => true,by simp [site]⟩
  exact ⟨ids,xs,ys,v,n,o,a,scan,last,run,ok⟩

#print axioms ready
#print axioms batch
#print axioms pass
end Actual
#print axioms marker
#print axioms projected
#print axioms members
end DriverPcHosts
