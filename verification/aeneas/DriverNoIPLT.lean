import DriverNoIPLTScan
import DriverNoIPLTConfigure
import OutputHeaderLayout

/-! The IFUNC field consumed by bald-output. The input to the layout
calls is the ordered result of the scanner jobs, not a supplied IPLT.
Only the IFUNC field of the final layout is constrained here. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverNoIPLT
open bald_layout_dyn.bald_layout_dyn_got

abbrev Sections := bald_layout_dyn.bald_layout_types.IfuncSections
abbrev Layout {δ : Type} [bald_output_header_layout.Foreign δ] :=
  bald_output_header_layout.bald_layout_types.Layout (σ := δ)

def sections (x : Sections) : bald_output_header_layout.bald_layout_types.IfuncSections where
  iplt := x.iplt
  igot := x.igot
  rela_iplt := x.rela_iplt
  in_rela_dyn := x.in_rela_dyn
  tail := match x.tail with
    | .None => .None
    | .Retpoline => .Retpoline
    | .AnyCaller b => .AnyCaller b
  ibt := x.ibt
  pac := x.pac

variable {σ φ τ δ : Type} [bald_reloc_scan_x86_64.Foreign σ]
  [bald_reloc_scan_x86_64.Calls σ] [bald_reloc_scan_loop.Foreign φ]
  [bald_layout_ifunc_aliases.Foreign τ] [bald_output_header_layout.Foreign δ]

/-- Field projection through DynShape and SyntheticLayout. A Some is
copied in full as well. Other fields belong to other layout passes. -/
def store (base : Layout (δ := δ)) (r : Option Sections × Out) : Layout (δ := δ) :=
  {base with synthetic := {base.synthetic with ifunc_sections := r.1.map sections}}

abbrev Files := Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ))
abbrev Origins := bald_layout_ifunc_aliases.origins.Origins (σ := τ)

structure Route where
  routing : IfuncRouting
  retpoline : Bool
  ibt : Bool
  pac : Bool
  replacing : Bool

/-- Successful callee returns and the copy at the caller boundary.
Neither the count of keys nor the option discriminant is specified. -/
def Delivered (c : Copies φ) (p : BaldStage.Program σ) (jobs : Nat → DriverScanSeeds.Inputs σ)
    (files : Files (τ := τ)) (o : Origins (τ := τ)) (flags : Slice Std.U8)
    (out : Out) (a : Route) (layout : Layout (δ := δ)) (iplt : Table)
    (r : Option Sections × Out) : Prop :=
  ∃ scans : Slice Scan, (List.range p.files.length).mapM (fun i => run c (jobs i)) =
    some scans.val ∧ scans.val.length = p.files.length ∧
    Calls files o flags scans out a.routing a.retpoline a.ibt a.pac a.replacing iplt r ∧
    layout.synthetic.ifunc_sections = r.1.map sections

/-- Construct all returns and the output field for any surrounding
layout. The file bytes identify the same input sequence across crates. -/
theorem production (c : Copies φ) (p : BaldStage.Program σ) (jobs : Nat → DriverScanSeeds.Inputs σ)
    (files : Files (τ := τ)) (o : Origins (τ := τ)) (flags : Slice Std.U8)
    (h : InputsFor p jobs flags)
    (same : files.val.map (fun f => BaldStage.bytesOf f.data) =
      p.files.map (fun u => BaldStage.bytesOf u.file.data))
    (out : Out) (a : Route) (base : Layout (δ := δ)) :
    ∃ iplt r, Delivered c p jobs files o flags out a (store base r) iplt r ∧
      iplt.keys.val = [] ∧ r = (none,out) ∧
      (store base r).synthetic.ifunc_sections = none := by
  have len : files.val.length = p.files.length := by simpa using congrArg List.length same
  obtain ⟨scans,go,count,no⟩ := batch c p jobs flags h (len ▸ files.property)
  obtain ⟨iplt,calls,nil⟩ :=
    configured files o flags scans no out a.routing a.retpoline a.ibt a.pac a.replacing
  exact ⟨iplt,(none,out),⟨scans,go,count,calls,rfl⟩,nil,rfl,rfl⟩

/-- For an already assembled layout the same copy equations suffice.
No equality to a fabricated layout is required. -/
theorem guard {c : Copies φ} {p : BaldStage.Program σ} {jobs : Nat → DriverScanSeeds.Inputs σ}
    {files : Files (τ := τ)} {o : Origins (τ := τ)} {flags : Slice Std.U8}
    {out : Out} {a : Route} {layout : Layout (δ := δ)} {iplt : Table}
    {r : Option Sections × Out} (h : InputsFor p jobs flags)
    (d : Delivered c p jobs files o flags out a layout iplt r) :
    iplt.keys.val = [] ∧ r = (none,out) ∧ layout.synthetic.ifunc_sections = none ∧
      core.option.Option.is_some layout.synthetic.ifunc_sections = false := by
  obtain ⟨scans,go,count,⟨largest,after,t,direct,u,g,keep,rfl,call⟩,copy⟩ := d
  have fit : p.files.length ≤ Std.Usize.max := by
    exact count ▸ scans.property
  obtain ⟨ss,go',_,no⟩ := batch c p jobs flags h fit
  have eq := Option.some.inj (go.symm.trans go')
  rw [← eq] at no
  obtain ⟨l,t',d',g',_,_,keep',_,nil⟩ := collected files o flags scans no
  have both := ParseRun.same (g.symm.trans g')
  simp only [Prod.mk.injEq] at both
  obtain ⟨_,_,rfl,rfl⟩ := both
  obtain rfl := ParseRun.same (keep.symm.trans keep')
  have empty : (table u).keys.val = [] := by rw [transfer,nil,List.map_nil]
  obtain rfl := ParseRun.same (call.symm.trans (configure out _ empty _ _ _ _ _ _ _ _))
  exact ⟨empty,rfl,copy,by rw [copy]; rfl⟩

#print axioms production
#print axioms guard
end LinkReference.Equivalence.DriverNoIPLT
