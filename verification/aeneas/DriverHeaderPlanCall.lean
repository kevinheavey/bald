import DriverHeaderFormationPc
import DriverHeaderTailInputs

/-! Join the measured write_inner operands and the final PC layout.
The reduction and globals accessor are external. In particular, the
global chunks of the view must be the ordered chunks of this call.
The placement pass and the metadata job need not supply a successful
plan, section count, mapping length, or writer split. -/
namespace DriverHeaderPlanCall
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent DriverHeaderTail
open HeaderHandover (Layout)
open DriverHeaderFormation (form safe)

variable {δ μ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_types.Foreign μ]
    {l : Layout (σ := δ)} {g : GlobalsOf δ} {strip : Bool}
    {x : BaldStage.Program μ} {s : BaldStage.Sections}

/-- Project the globals slice and local_count, then the three fields of
SymbolMetadata consumed by the size calculation. -/
structure Measured where
  globals : Slice Symbol
  localPrefix : Std.Usize
  count : Std.Usize
  localBytes : Slice Std.Usize
  globalBytes : Slice Std.Usize

def caller (l : Layout (σ := δ)) (strip : Bool) (m : Measured) : Request :=
  DriverHeaderFormation.request (tail l) l.image.file_data_end strip m.count
    (Slice.len m.globals) m.localPrefix m.localBytes m.globalBytes

/-- Every occurrence contributes a terminator, including an empty name.
Forall₂ retains empty chunks and fixes their order, unlike a total. -/
def Depths (bytes : Slice Std.Usize) (cs : List (List Symbol)) : Prop :=
  List.Forall₂ (fun n c => n.val = (c.map (fun v => (v.2.val ++ [0#u8]).length)).sum)
    bytes.val cs

theorem depths {bytes : Slice Std.Usize} {cs : List (List Symbol)} (h : Depths bytes cs) :
    bytes.val.map (·.val) = cs.map nameBytes := by
  unfold Depths at h
  generalize bytes.val = ns at h ⊢
  induction h with
  | nil => rfl
  | cons eq _ ih =>
    simp only [List.map_cons,ih,eq,nameBytes,List.length_append,List.length_cons,List.length_nil]

structure Observed (l : Layout (σ := δ)) (g : GlobalsOf δ) (m : Measured) : Prop where
  records : m.globals.val = (g.globalRows l.symbols.symtab.global_syms).chunks.flatten
  localPrefix : m.localPrefix.val = (g.globalRows l.symbols.symtab.global_syms).locals
  count : m.count.val = (l.symbols.symtab.local_chunks.val.map (localRecords (δ := δ) g.indexed)).flatten.length
  locals : Depths m.localBytes (l.symbols.symtab.local_chunks.val.map (localRecords (δ := δ) g.indexed))
  globals : Depths m.globalBytes (g.globalRows l.symbols.symtab.global_syms).chunks

variable {m : Measured}

theorem same (h : Observed l g m) (b : Bool) :
    caller l b m = request l g b := by
  have size : (Slice.len m.globals).val = m.globals.val.length := by simp
  simp only [caller,DriverHeaderFormation.request,request,requestFrom,h.count,
    List.length_flatten,List.map_map,Function.comp_def,size,h.records,h.localPrefix,
    depths h.locals,depths h.globals]

/-- In the stripped branch write_inner ignores all three totals. Do not
impose bounds or a metadata correctness obligation on that branch. -/
theorem runs (h : strip = false → Observed l g m) :
    run (caller l strip m) = run (request l g strip) := by
  cases strip with
  | false => rw [same (h rfl)]
  | true => rfl

/-- The tail's section vector is the copy used by the plan, and its
order is exactly the retained order (including any empty BSS removal). -/
theorem projection {a : BaldStage.Addresses} (h : Inputs strip x s a l g) (m : Measured) :
    (caller l strip m).tail.order.val = l.sections.order.val ∧
    (caller l strip m).tail.outsecs.val = a.outputs.map DriverHeaderShape.asHeader := by
  have out : a.outputs = (sections l).val := h.outputs.trans (sectionValues l).symm
  refine ⟨rfl,?_⟩
  rw [out]
  exact Slice.from_val _ _

/-- Obtain the mapping argument and shoff from placement and metadata.
Neither the caller nor the tail is required to succeed as a premise. -/
theorem measured {a : BaldStage.Addresses} (h : Inputs strip x s a l g)
    (obs : strip = false → Observed l g m) :
    safe (caller l strip m) ∧ ∃ z,
      form (caller l strip m) = ok (z,z.plan.shoff,z.size) ∧ run (request l g strip) = ok z ∧
      a.finish ≤ z.tables.symtab_off.val ∧ z.size.val ≤ Std.Usize.max := by
  obtain ⟨xs,before,ss,row,hosts,stage,keep,retain⟩ := h.hosts
  have sites := h.sites
  rw [stage] at sites
  have plain : (tail l).emit_relocs.val = [] := by
    simp [tail,over,HeaderHandover.slice_val,h.plain]
  have gather : strip = false →
      m.count.val + (Slice.len m.globals).val ≤ 2^24 ∧
      m.localPrefix.val ≤ (Slice.len m.globals).val ∧
      (m.localBytes.val.map (·.val)).sum + (m.globalBytes.val.map (·.val)).sum ≤ 2^30 := by
    intro no
    let r := request l g strip
    obtain ⟨count,bytes⟩ := h.gather (by rw [stripMode h.same,no]; rfl)
    have limits : r.locals + r.globals ≤ 2^24 ∧ r.localGlobals ≤ r.globals ∧
        r.localNames.sum + r.globalNames.sum ≤ 2^30 :=
      ⟨count,(g.globalRows l.symbols.symtab.global_syms).bounded,bytes⟩
    rw [show r = caller l strip m from (same (obs no) strip).symm] at limits
    exact limits
  obtain ⟨guarded,y,form_,run_,_,_,_,lo,hi,_⟩ := DriverHeaderFormation.pc
    (tail := tail l) (end_ := l.image.file_data_end) strip m.count (Slice.len m.globals)
    m.localPrefix m.localBytes m.globalBytes row hosts sites retain keep (projection h m).2
    ((x86 _).mpr h.src.arch) plain h.loaded h.small gather
  exact ⟨guarded,y,form_,(runs obs).symm.trans run_,lo,hi⟩

#print axioms depths
#print axioms same
#print axioms runs
#print axioms projection
#print axioms measured
end DriverHeaderPlanCall
