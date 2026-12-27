import DriverPcWritablePair
import OrphanNames

/-! The GNU final link's serial walk calls scripted_orphan_name on
unclaimed, unmerged ordinary inputs. The classified path gets there
through unclaimed_name. With no replacing script both use the translated
default_orphan_name. The outer dispatch is outside this extraction. -/
open Aeneas Aeneas.Std Result
namespace DriverPcHosts
open DriverPcWritable (code datum tail)
open OutputNames (bytes dotted)
open LinkReserved (ascii)
open bald_layout_bin_names
set_option maxRecDepth 8000

private theorem ordinary {n : Slice Std.U8} (member : n ∈ [code.name,datum.name,tail.name]) :
    LinkReference.Named.outputName (bytes n) = bytes n ∧
    ∀ t ∈ [".ctors",".dtors"], dotted (ascii t) (bytes n) = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl <;> decide +kernel

private theorem same {s n : Slice Std.U8} (h : bytes s = bytes n) : s = n :=
  (Slice.eq_iff s n).mpr (List.map_injective_iff.mpr (fun _ _ e => UScalar.eq_of_val_eq e) h)

/-- Object names are arbitrary. The CRT predicate need not even succeed,
since none of these sections is a legacy constructor or destructor list. -/
theorem orphan {σ : Type} [Foreign σ] (linked : OrphanNames.Linked σ)
    (obj : Str) (n : Slice Std.U8) (member : n ∈ [code.name,datum.name,tail.name])
    (rules : OrphanNaming) (gnu : rules.lld = false) (plain : rules.keep_text_prefix = false) :
    default_orphan_name obj 62#u16 n rules = ok n := by
  obtain ⟨fixed,never⟩ := ordinary member
  obtain ⟨s,run,spelling⟩ := OrphanNames.orphan_exact linked obj n rules gnu plain
    fun ⟨t,mt,h⟩ => by rw [never t mt] at h; cases h
  exact run.trans (congrArg ok (same (spelling.trans fixed)))

def naming : OrphanNaming := ⟨true,false,false,false,false,false,true⟩

abbrev nameCalls (crt : Str → Result Bool) : Foreign Unit :=
  ⟨_root_.bald_layout_default_names.small_name,_root_.bald_layout_default_names.gnu_extra_output_name,
    _root_.bald_layout_default_names.output_name,crt⟩

theorem names (obj : Str) (crt : Str → Result Bool) :
    letI := nameCalls crt
    ∀ n ∈ [code.name,datum.name,tail.name], default_orphan_name obj 62#u16 n naming = ok n := by
  let _ := nameCalls crt
  exact fun n m => orphan (σ := Unit) ⟨rfl,rfl,rfl⟩ obj n m naming rfl rfl

theorem titled (n : Slice Std.U8) (member : n ∈ [code.name,datum.name,tail.name]) :
    OrphanNames.Titled n (bytes n) := by
  let _ := nameCalls (fun _ => ok false)
  exact ⟨Unit,inferInstance,Slice.new _,n,naming,⟨rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl,rfl,
    names _ _ n member⟩

open LinkReference.Equivalence.DriverPositiveExample

/-- Use the name read from any retained atom, including either empty
BSS contribution. A slice carrying those bytes is the destination itself. -/
theorem retained (obj : Str) (crt : Str → Result Bool) (a : SystemLink.Atom)
    (ha : a ∈ PC.program.atoms.toList) (n : Slice Std.U8) (read : bytes n = ascii a.data.name) :
    letI := nameCalls crt
    default_orphan_name obj 62#u16 n naming = ok n ∧ OrphanNames.Titled n (ascii a.data.name) := by
  have rows : PC.program.atoms.toList.map (fun x => ascii x.data.name) =
      [bytes code.name,bytes datum.name,bytes tail.name,bytes code.name,bytes datum.name,bytes tail.name] := by
    have e := congrArg (List.map fun r => ascii r.2.2.1) DriverPcWritable.original
    rw [DriverPcWritable.contributions,List.map_map] at e
    exact e.trans (by decide +kernel)
  have m := List.mem_map_of_mem (f := fun x : SystemLink.Atom => ascii x.data.name) ha
  rw [rows,← read] at m
  have here : n ∈ [code.name,datum.name,tail.name] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    rcases m with h|h|h|h|h|h <;> rw [same h] <;> simp
  exact ⟨names obj crt n here,read ▸ titled n here⟩

#print axioms retained
#print axioms orphan
#print axioms names
#print axioms titled
end DriverPcHosts
