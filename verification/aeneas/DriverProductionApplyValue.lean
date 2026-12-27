import DriverProductionApplyValueBinding
import DriverProductionApplyValueCache

/-! Direct evidence for the ordinary-symbol argument of
DriverFieldTransfer.transfer. Section preparation, row scheduling and
publication are separate boundaries. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage (Plan Addresses Target)
namespace DriverProductionApplyValue

variable {σ ρ τ μ L : Type} [Foreign σ] [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_symbols.ForeignCalls ρ] [bald_layout_assign_values.Foreign τ]
    [bald_layout_assign_values.Calls τ] [bald_output_apply_merge.Foreign μ] [bald_output_apply_merge.Calls μ]
    {x : Site ρ} {c : GlobalValues.Context τ} {g : Plan} {a : Addresses} {t : Target}
    {d : LinkResolve.Defn} {slots : Slots.FileSymbolContext} {n id : Std.U32}
    {o : Slots.bald_input_types.ObjectFile} {ids : Slice Slots.bald_input_types.GlobalId}
    {S : Section (σ := σ)} {wide P : Bool}

/-- The arrays at the section boundary come from assign_globals.
The flag slice has the length selected by Section.new in Apply.new_settled. -/
structure Installed (wide : Bool) (slots : Slots.FileSymbolContext)
    (o : Slots.bald_input_types.ObjectFile) (S : Section (σ := σ)) : Prop where
  arrays : ∃ (vs : Slice Std.U64) (fs : Slice Std.U8), ∃ values flags,
    vs.val.length = o.symbols.val.length ∧ fs.val.length = o.symbols.val.length ∧
    Slots.assign_globals wide false (BuiltinFn _ _) slots
      (UScalar.cast .Usize S.job.section.file,o) o.first_global vs fs (fun _ => ok ()) =
        ok (values,flags) ∧
    S.values = values ∧ S.symbol_flags.val = flags.val.take values.val.length

/-- Connect the returned arrays to the actual file row consumed by
Section.new. The section worker supplies Tables and the constructor run. -/
theorem Installed.ofTables [ForeignCalls σ] {job : bald_output_apply_types.Job}
    {obj : bald_input_types.ObjectFile} {layout : bald_output_apply_types.RelocationLayout (σ := σ)}
    {vs values : Slice Std.U64} {fs flags : Slice Std.U8}
    (vl : vs.val.length = o.symbols.val.length) (fl : fs.val.length = o.symbols.val.length)
    (wrote : Slots.assign_globals wide false (BuiltinFn _ _) slots
      (UScalar.cast .Usize job.section.file,o) o.first_global vs fs (fun _ => ok ()) =
        ok (values,flags))
    (tables : Apply.Tables job obj layout values flags)
    {M resolution src base} (made : Section.new M false job obj resolution layout src base = ok S) :
    Installed wide slots o S := by
  obtain ⟨T,run,_,jobEq,_,_,vals,bytes⟩ := Apply.new_settled M job obj resolution layout src base tables
  have eq : T = S := by simpa only [ok.injEq] using run.symm.trans made
  subst T
  exact ⟨vs,fs,values,flags,vl,fl,by rw [jobEq]; exact wrote,vals,bytes⟩

/-- The wide bit is independent of all six SPECIAL flags. -/
theorem clear (wide : Bool) (v : Std.U64) :
    wideFlag wide v 0#u8 &&& SPECIAL = 0#u8 := by
  unfold wideFlag
  split <;> decide +kernel

/-- Recover the actual written pair. The prefix, other suffix rows and
original contents of the two arrays need no value specification. -/
theorem installed (u : Use slots (UScalar.cast .Usize S.job.section.file) o n id ids)
    (arrays : Installed wide slots o S) {h v} (live : Live slots id h v)
    (nz : v ≠ 0#u64) :
    S.values.val[n.val]? = some v ∧
    S.symbol_flags.val[n.val]? = some (wideFlag wide v 0#u8) := by
  obtain ⟨vs,fs,values,flags,vl,fl,wrote,vals,bytes⟩ := arrays.arrays
  obtain ⟨read,flag⟩ := u.fill live nz vl fl wrote
  rw [vals,bytes,List.getElem?_take_of_lt (List.getElem?_eq_some_iff.mp read).1]
  exact ⟨read,flag⟩

/-- Use ofSpots for the physical section and its reference address.
The result supplies the same word to the reference and the PC32 worker. -/
theorem plainly (reg : Regular x d) (linked : CallsSite c x)
    (place : x.target g a t d ∧ 2 < (x.p.out_sec : Std.U32).val)
    (generation : Generation c x slots id)
    (u : Use slots (UScalar.cast .Usize S.job.section.file) o n id ids)
    (arrays : Installed wide slots o S)
    (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) P) (l : L)
    {job obj layout} (honest : MergeLookup.Honest (cache l) job obj layout)
    (first : obj.first_global = o.first_global) (enabled : layout.resolution ≠ none) :
    ∃ v : Std.U64, g.address (g.layout a t) d = some v.val ∧
      Apply.Plainly (viaCache look cache) l S n v := by
  obtain ⟨v,_,addr,nz,live⟩ := generated reg linked place.2 place.1 generation
  obtain ⟨read,flag⟩ := installed u arrays live nz
  refine ⟨v,addr,read,⟨_,flag,clear wide v⟩,?_,nz⟩
  apply globalMiss honest enabled
  · rw [Apply.number,first]
    exact u.global
  · rw [Apply.number]
    obtain ⟨_,symbol,_⟩ := u.symbol
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp symbol).1 o.symbols.property

/-- The binding and layout stage inputs suffice without any assumed
reference address, expected flag byte or cache answer. -/
theorem production {α : Type} [bald_output_apply_types.Foreign α]
    {us : List (BaldStage.Parsed α)} {b : BaldStage.Binding α} {m : BaldStage.Match}
    {demand : BaldStage.Demand} {sizes : List Nat} {s : BaldStage.Sections}
    (provider : Provider us x) (stands : BaldStage.StandsFor us m x.provider d)
    (strong : d.binding = 1)
    (arranged : BaldStage.Arranged demand sizes s m b t g)
    (numbered : BaldStage.Numbered s m b t.job.source.input)
    (files : (m.slots ++ m.note.toList).Nodup) (distinct : ((g.layout a t).map LinkPlan.Base.id).Nodup)
    (file : x.id.file.val < m.slots.length)
    (placed : s.placements x.id.file.val x.sec.val = some (SymbolStage.row x.p))
    (alone : ∀ e ∈ g.entries, e.owner ≠ d.sectionId ∧ e.id ≠ d.sectionId)
    {q : LinkObjects.Part} (mem : q ∈ g.parts t) (part : q.block.id = d.sectionId)
    (outputs : ∀ i, x.p.out_sec.output_section = ok (some i) →
      ∀ y, s.outputs[i.val]? = some y → ∃ z, x.outs.val[i.val]? = some z ∧
      SymbolStage.At a i.val z.addr.val ∧ 0 < z.addr.val ∧
      z.addr.val + x.p.offset.val + x.sym.st_value.val < 2^64)
    (linked : CallsSite c x)
    (route : Routed us b c slots (UScalar.cast .Usize S.job.section.file) o ids)
    {h} (winner : b.of us S.job.section.file.val n.val = some h)
    (kind : h.def = .Section x.provider) (kept : swept slots id = false)
    (u : Use slots (UScalar.cast .Usize S.job.section.file) o n id ids)
    (arrays : Installed wide slots o S)
    (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) P) (l : L)
    {job obj layout} (honest : MergeLookup.Honest (cache l) job obj layout)
    (first : obj.first_global = o.first_global) (enabled : layout.resolution ≠ none) :
    ∃ v : Std.U64, g.address (g.layout a t) d = some v.val ∧
      Apply.Plainly (viaCache look cache) l S n v := by
  obtain ⟨reg,own⟩ := provider.regular stands strong
  have target := ofSpots reg arranged numbered files distinct file placed own alone mem part outputs
  have generatedRows := route.generation u (h := h) (by rw [Apply.number,winner]) kind kept
  exact plainly reg linked target generatedRows u arrays look cache l honest first enabled

#print axioms Installed.ofTables
#print axioms production
#print axioms clear
#print axioms installed
#print axioms plainly

end DriverProductionApplyValue
