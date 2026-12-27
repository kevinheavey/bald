import DriverClashesBridge
import DriverProductionDuplicate

/-! Compile with the ELF ResolveWalk. Feed the translated walk a Reporter
indexed by its input view, preserving every argument of Report.report. -/
open Aeneas Aeneas.Std Result bald_resolve_walk bald_resolve_types
open LinkReference.Equivalence.DriverProductionDuplicate
namespace DriverClashesBridge.Walk

variable {σ : Type} [Foreign σ]

def view (i : Inputs (σ := σ)) : View where
  lld := i.policy.lld_duplicates
  many := i.policy.allow_multiple_def
  files := i.files.val.map fun v =>
    ⟨v.first_global.val, v.gsym_meta.val.map fun m => m.flags.val,
      v.symbols.val.map fun x => (x.st_shndx.val,x.st_value.val)⟩

private theorem flags (i : Inputs (σ := σ)) (f j : Nat) :
    (view i).just f j = justSection i f j := by
  cases h : i.files.val[f]? with
  | none => simp [View.just,view,justSection,List.getElem?_map,h]
  | some v =>
    cases m : v.gsym_meta.val[j - v.first_global.val]? <;>
      simp [View.just,view,justSection,List.getElem?_map,h,m]

private theorem values (i : Inputs (σ := σ)) (f j : Nat) :
    (view i).absolute f j = absolute i f j := by
  cases h : i.files.val[f]? with
  | none => simp [View.absolute,view,absolute,List.getElem?_map,h]
  | some v =>
    cases m : v.symbols.val[j]? <;> simp [View.absolute,view,absolute,List.getElem?_map,h,m]

def source : Definition → Source
  | .Section p => .section p.file p.sym
  | .Common a b => .common a b
  | .LinkerDefined => .linkerDefined
  | .Absolute a b c d => .absolute a b c d
  | .WeakUndef => .weakUndef
  | .DeferredUndef => .deferredUndef
  | .Dynamic a b c d => .dynamic a b c d
  | .DiscardedCommon a => .discardedCommon a

theorem guard_exact (i : Inputs (σ := σ)) (d : Definition) (f j : Nat) :
    (view i).skip (source d) f j = suppressed i d f j := by
  cases d <;> simp only [View.skip,source,suppressed,flags,values]

variable {N R : Type}

def row (convertName : bald_global_name.ShortBytes (σ := σ) → N) (g : Global (σ := σ)) : Row N :=
  let lost := match g.lost_copy with
    | .None => Lost.none
    | .Strong => .strong
    | .Unique => .unique
    | .Weak => .weak
  ⟨convertName g.name,g.strong,source g.def,g.rank,g.undef_type,g.visibility,g.tls,lost,
    g.version_alias,g.variant_cc,g.unique⟩

def hear {v : View} (r : Reporter v N R) (convertName : bald_global_name.ShortBytes (σ := σ) → N) :
    Report (σ := σ) R :=
  ⟨fun c g f j hit => r.report c (row convertName g) f j hit.previous_unique⟩

/-- Only the opaque name needs a conversion. Its behavior can affect
success and the message, but never the guard or kind on success. -/
theorem clashes {v : View} (r : Reporter v N R) (i : Inputs (σ := σ))
    (same : v = view i) (convertName : bald_global_name.ShortBytes (σ := σ) → N) :
    Clashes i (hear r convertName) r.vector := by
  subst v
  intro gnu c g f j hit out run
  rw [← guard_exact]
  exact r.effect gnu c (row convertName g) f j hit.previous_unique out run

theorem reports {v : View} (r : Reporter v N R) (i : Inputs (σ := σ))
    (same : v = view i) (convertName : bald_global_name.ShortBytes (σ := σ) → N) :
    Reports i (hear r convertName) (fun c => (r.vector c).val.map isDuplicate) :=
  (clashes r i same convertName).reports

#print axioms guard_exact
#print axioms clashes
#print axioms reports
end DriverClashesBridge.Walk
