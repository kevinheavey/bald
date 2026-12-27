import DriverHeaderFormation

/-! The record destructured by the caller is the source of both byte
lists. The foreign boundary is their contents, n_locals, the length
of SymtabPlan.globals().0 and the local_count of its backing vector.
The layout copies into TailLayout, including the final order, still
belong to the caller. No link-time symbol resolution is assumed here. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderFormation
open DriverProductionExtent DriverHeaderShape LoadStage bald_output_section_headers

def request (tail : TailLayout) (end_ : Std.U64) (strip : Bool)
    (locals globals localGlobals : Std.Usize) (localBytes globalBytes : Slice Std.Usize) : Request :=
  ⟨tail,end_,strip,locals.val,globals.val,localGlobals.val,
    localBytes.val.map (·.val),globalBytes.val.map (·.val)⟩

/-- Formation and the PC placement contract, on one order and the same
two metadata vectors. The mapping argument and accessor result appear
as separate observations. Success here says nothing about I/O. -/
theorem pc {xs : Slice Step.Section} {ss : List Step.Section} {a : BaldStage.Addresses}
    {tail : TailLayout} {end_ : Std.U64} (strip : Bool)
    (locals globals localGlobals : Std.Usize) (localBytes globalBytes : Slice Std.Usize)
    {before : Slice LoadBody.Id} (row : LoadBody.Ordered xs before ss)
    (hosts : ss.map fields = pcFields)
    (sites : LayoutStage.Sited (xs.val.map staged) a)
    (retain : ∃ f : LoadBody.Id → Bool, tail.order.val = before.val.filter f ∧
      ∀ i ∈ before.val, f i = false →
        ∃ o, a.outputs[LoadBody.number i]? = some o ∧ o.size.val = 0)
    (keep : a.outputs.map (·.name) = xs.val.map (·.name))
    (copy : tail.outsecs.val = a.outputs.map asHeader)
    (arch : tail.arch = .X86_64) (plain : tail.emit_relocs.val = [])
    (loaded : a.finish ≤ end_.val) (data : end_.val ≤ 2^30)
    (gather : strip = false → locals.val + globals.val ≤ 2^24 ∧ localGlobals.val ≤ globals.val ∧
      (localBytes.val.map (·.val)).sum + (globalBytes.val.map (·.val)).sum ≤ 2^30) :
    let r := request tail end_ strip locals globals localGlobals localBytes globalBytes
    safe r ∧ ∃ z, form r = ok (z,z.plan.shoff,z.size) ∧ run r = ok z ∧ Exact r z ∧
      Directory r z ∧ extent r = some z.size.val ∧ a.finish ≤ z.tables.symtab_off.val ∧
      z.size.val ≤ Std.Usize.max ∧
      ∀ notes own elf, HeaderPlan.Shaped (z.work r notes own elf) z.size.val := by
  let r := request tail end_ strip locals globals localGlobals localBytes globalBytes
  obtain ⟨_,finalRow,pcHosts⟩ := filtered row hosts sites retain
  obtain ⟨h,order,bytes⟩ := layout (r := r) finalRow pcHosts sites keep copy arch plain loaded data gather
  obtain ⟨guarded,z,actual,call,info,ext⟩ := formed h plain
  have low : a.finish ≤ z.tables.symtab_off.val := by
    rw [info.base]
    exact h.loaded.trans (RunPacking.up_spec (by decide : 0 < 8) _).1
  exact ⟨guarded,z,actual,call,info,
    directory h plain order bytes call info.symbols info.strings info.names info.rows,
    ext,low,info.fits.1,info.shaped⟩

#print axioms request
#print axioms pc
end DriverHeaderFormation
