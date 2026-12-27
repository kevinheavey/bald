import DriverNoIPLTGather
import LayoutDyn

/-! The same IpltTable on the two sides of the layout-dyn-inputs return.
No default-section lookup or size bound is needed on the early return. -/
open Aeneas Aeneas.Std Result bald_layout_dyn
open bald_layout_dyn.bald_layout_dyn_got
namespace LinkReference.Equivalence.DriverNoIPLT

abbrev Table := bald_iplt_table.IpltTable
abbrev Out := bald_layout_script_types.OutSecs

def key : bald_layout_ifunc_aliases.bald_got_key.GotTarget → bald_got_key.GotTarget
  | .Global g => .Global g
  | .Local f s => .Local f s

/-- Transfer the whole table, preserving aliases and both sets. -/
def table (t : bald_layout_ifunc_aliases.bald_iplt_table.IpltTable) : Table where
  slots := ⟨t.slots.entries.map fun (k,i) => (key k,i)⟩
  keys := .from (t.keys.val.map key) (by rw [List.length_map]; exact t.keys.property)
  canonical := ⟨t.canonical.keys.map key⟩
  resolver_words := ⟨t.resolver_words.keys.map key⟩

theorem transfer (t) : (table t).keys.val = t.keys.val.map key := by
  simp [table]

/-- Forward direction, including totality. In particular there is no
assumption about the outcome of the call or other sections in out. -/
theorem configure (out : Out) (iplt : Table) (empty : iplt.keys.val = [])
    (routing : IfuncRouting) (arch : bald_elf_types.Arch)
    (lld pic retpoline ibt pac replacing : Bool) :
    configure_ifunc_sections out iplt routing arch (lld,pic) retpoline ibt pac replacing =
      ok (none,out) := by
  have test : alloc.vec.Vec.is_empty iplt.keys = ok true := by
    simp [alloc.vec.Vec.is_empty,empty]
  unfold configure_ifunc_sections
  simp only [test,bind_ok,ite_true,uncurry]

variable {τ : Type} [bald_layout_ifunc_aliases.Foreign τ]

/-- Input and result equations of the actual callees on the static GNU
route. No restrictions on the returned flags, direct or canonical sets.
The justification for skipping the alias branches is in collected. -/
def Calls (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (o : bald_layout_ifunc_aliases.origins.Origins (σ := τ)) (flags : Slice Std.U8)
    (scans : Slice Scan) (out : Out) (routing : IfuncRouting) (retpoline ibt pac replacing : Bool)
    (iplt : Table) (result : Option bald_layout_types.IfuncSections × Out) : Prop :=
  ∃ largest after t direct u,
    bald_layout_ifunc_aliases.stubs.gather scans (files,o) gnu flags initial ⟨[]⟩ =
      ok (some largest,after,t,direct) ∧
    bald_layout_ifunc_aliases.retain_direct t direct = ok u ∧
    iplt = table u ∧
    configure_ifunc_sections out iplt routing .X86_64 (false,false) retpoline ibt pac replacing =
      ok result

theorem configured (files : Slice (bald_layout_ifunc_aliases.bald_input_types.ObjectFile (σ := τ)))
    (o : bald_layout_ifunc_aliases.origins.Origins (σ := τ)) (flags : Slice Std.U8)
    (scans : Slice Scan) (no : ∀ s ∈ scans.val, Ordinary s)
    (out : Out) (routing : IfuncRouting) (retpoline ibt pac replacing : Bool) :
    ∃ iplt, Calls files o flags scans out routing retpoline ibt pac replacing iplt (none,out) ∧
      iplt.keys.val = [] := by
  obtain ⟨largest,t,direct,gathered,_,_,retained,_,keys⟩ :=
    collected files o flags scans no
  have nil : (table t).keys.val = [] := by rw [transfer,keys,List.map_nil]
  exact ⟨table t,⟨largest,flags,t,direct,t,gathered,retained,rfl,
    configure out _ nil _ _ _ _ _ _ _ _⟩,nil⟩

#print axioms transfer
#print axioms configure
#print axioms configured
end LinkReference.Equivalence.DriverNoIPLT
