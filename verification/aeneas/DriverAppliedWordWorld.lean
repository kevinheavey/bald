import DriverAppliedWordPlacement

/-! Cross-translation coherence remains a caller obligation. Project the
resolved file's symbol attributes and global indices before applying
the slot theorem. Read both output ranges in one address assignment. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionApplyTables DriverProductionApplyValue
open BaldStage (Addresses Sections)
namespace DriverAppliedWord

variable {σ ρ μ : Type} [Foreign σ] [bald_layout_assign_symbols.Foreign ρ]
    [bald_output_apply_merge.Foreign μ]
    {slots : Slots.FileSymbolContext} {obj : Slots.bald_input_types.ObjectFile}
    {res : bald_resolve_types.Resolution (σ := σ)} {j : bald_output_apply_types.Job}
    {f : File σ} {mo : bald_output_apply_merge.bald_input_types.ObjectFile (σ := μ)}
    {ml : bald_output_apply_merge.MergeLayout (σ := μ)}
    {n id : Std.U32} {ids : Slice Slots.bald_input_types.GlobalId}

structure Reference (res : bald_resolve_types.Resolution (σ := σ))
    (f : File σ) (j : bald_output_apply_types.Job) (n id : Std.U32)
    (ids : Slice Slots.bald_input_types.GlobalId) : Prop where
  row : res.file_globals.val[j.section.file.val]? = some ids
  global : f.obj.first_global.val ≤ n.val
  redirect : ids.val[n.val - f.obj.first_global.val]? = some id
  symbol : ∃ y, f.obj.symbols.val[n.val]? = some y ∧ y.st_info &&& 15#u8 ≠ 3#u8 ∧
    y.st_info &&& 15#u8 ≠ 6#u8

theorem Views.useSlot (same : Views slots obj j f res mo ml) (ref : Reference res f j n id ids) :
    Use slots (UScalar.cast .Usize j.section.file) obj n id ids := by
  refine ⟨by rw [Apply.number,← same.ids]; exact ref.row,
    by rw [← same.first]; exact ref.global,by rw [← same.first]; exact ref.redirect,?_⟩
  obtain ⟨y,here,sec,tls⟩ := ref.symbol
  have eq := congrArg (fun xs => xs[n.val]?) same.info
  simp only [List.getElem?_map,here,Option.map_some] at eq
  obtain ⟨z,found,info⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨z,found,by rw [info]; exact sec,by rw [info]; exact tls⟩

/-- One output index in the address plan, value callee, prepared
layout and relocation layout. Keep the size as well as the address. -/
structure World (a : Addresses) (x : Site ρ) (slots : Slots.FileSymbolContext)
    (l : bald_output_apply_types.RelocationLayout (σ := σ)) : Prop where
  values : x.outs.val.map (fun o => (o.addr,o.size)) =
    a.outputs.map (fun o => (o.addr,o.size))
  prepared : slots.layout.sections.outsecs.val.map (fun o => (o.addr,o.size)) =
    a.outputs.map (fun o => (o.addr,o.size))
  applied : l.outsecs.val.map (fun o => (o.addr,o.size)) =
    a.outputs.map (fun o => (o.addr,o.size))

variable {a : Addresses} {s : Sections} {x : Site ρ} {lo hi : Nat}
    {l : bald_output_apply_types.RelocationLayout (σ := σ)}

/-- Only the selected provider's host needs to lie in the interval.
The definition may name the end of its host. -/
def Hosted (x : Site ρ) (s : Sections) (a : Addresses) (lo hi : Nat) : Prop :=
  ∀ i, x.p.out_sec.output_section = ok (some i) →
    ∀ y, s.outputs[i.val]? = some y → ∃ o, a.outputs[i.val]? = some o ∧
      lo ≤ o.addr.val ∧ o.addr.val + o.size.val ≤ hi ∧
      x.p.offset.val + x.sym.st_value.val ≤ o.size.val

theorem World.output (world : World a x slots l) (host : Hosted x s a lo hi)
    {add : Int} (window : Window lo hi add) :
    ∀ i, x.p.out_sec.output_section = ok (some i) →
      ∀ y, s.outputs[i.val]? = some y → ∃ z, x.outs.val[i.val]? = some z ∧
      SymbolStage.At a i.val z.addr.val ∧ 0 < z.addr.val ∧
      z.addr.val + x.p.offset.val + x.sym.st_value.val < 2^64 := by
  intro i out y atY
  obtain ⟨o,there,low,high,room⟩ := host i out y atY
  have eq := congrArg (fun xs => xs[i.val]?) world.values
  simp only [List.getElem?_map,there,Option.map_some] at eq
  obtain ⟨z,found,same⟩ := Option.map_eq_some_iff.mp eq
  have addr : z.addr = o.addr := congrArg Prod.fst same
  have := window.limit
  have := window.positive
  exact ⟨z,found,⟨o,there,by rw [addr]⟩,by rw [addr]; omega,by rw [addr]; omega⟩

#print axioms Views.useSlot
#print axioms World.output
end DriverAppliedWord
