import LinkDeltaHistory
import LinkReferenceDynamicTls
import LinkReferenceDynamicTlsConsumer
import LinkReferenceDynamicLibc
import LinkReferenceDynamicCopy
import LinkReferenceDynamicHostIndirect
import LinkReferenceDynamicTlsStartup
import LinkReferenceDynamicSharedLanguage

/-! One output path may change profiles, layouts, dependencies and
loader policy between edits. A failed input, layout or loader audit
leaves the last publication in place. Audit even a zero-store update:
its providers may have changed without changing any consumer byte. -/
namespace LinkDelta.Dynamic
open LinkReference.Dynamic

inductive Target where
  | ordinary (j : Job)
  | plugin (j : Job) (exe : Option ByteArray)
  | extended (j : Job) (main : Option Nat)
  | provider (j : Job)
  | consumer (x : TlsUse.Image)
  | startup (x : Libc.Image)
  | tlsStartup (x : TlsStartup.Image)
  | language (x : TlsStartup.Image)

def Target.fresh : Target → Except String ByteArray
  | .ordinary j => link j
  | .plugin j exe => Plugin.link j exe
  | .extended j main => Copies.link j main
  | .provider j => Tls.link j
  | .consumer x => TlsUse.link x
  | .startup x => Libc.link x
  | .tlsStartup x => TlsStartup.link x
  | .language x => SharedLanguage.link x

def Target.layout : Target → Layout
  | .ordinary j => plan j
  | .plugin j _ => plan j
  | .extended j _ => plan j
  | .provider j => plan j
  | .consumer x => x.layout
  | .startup x => x.layout
  | .tlsStartup x | .language x => x.consumer.layout

def Target.diagnostic : Target → String
  | .ordinary _ => "invalid dynamic layout"
  | .plugin _ _ => "invalid dynamic layout"
  | .extended _ _ => "invalid dynamic layout"
  | .provider _ => "invalid TLS layout"
  | .consumer _ => "invalid TLS consumer layout"
  | .startup _ => "invalid startup layout"
  | .tlsStartup _ => "invalid TLS executable layout"
  | .language _ => "invalid language library layout"

def Target.Evidence (t : Target) (b : ByteArray) : Type :=
  match t with
  | .ordinary j => Certificate j b
  | .plugin j exe => Plugin.Certificate j b exe
  | .extended j main => Copies.Certificate j main b (fun _ _ => 0)
  | .provider j => Tls.Certificate j b
  | .consumer x => TlsUse.Certificate x b
  | .startup x => Libc.Certificate x b
  | .tlsStartup x => TlsStartup.Certificate x b
  | .language x => TlsStartup.Certificate x b true

def Target.check (t : Target) (b : ByteArray) : Except String (t.Evidence b) :=
  match t with
  | .ordinary j => audit j b
  | .plugin j exe => Plugin.audit j b exe
  | .extended j main => Copies.audit j main b
  | .provider j => Tls.audit j b
  | .consumer x => TlsUse.audit x b
  | .startup x => Libc.audit x b
  | .tlsStartup x => TlsStartup.audit x b
  | .language x => SharedLanguage.audit x b

def Target.validate (t : Target) (b : ByteArray) := (t.check b).map fun _ => ()

def pending (s : State Unit) (t : Target) :=
  cells s.input t.layout.size t.layout.cells

def repairTarget : Repair Unit Target := fun s t =>
  finish s (pending s t) () t.diagnostic t.validate

private theorem phases (t : Target) :
    t.fresh = (do
      let some b := t.layout.build | throw t.diagnostic
      let _ ← t.check b
      return b) := by
  cases t <;> rfl

theorem exact_target : Equivalent repairTarget Target.fresh := by
  intro s t
  rw [repairTarget,pending,finish_exact s _ _ _ _ t.layout.build
    (cells_exact s.input t.layout.size t.layout.cells),phases]
  cases t.layout.build with
  | none => rfl
  | some b =>
    simp only [Target.validate]
    cases t.check b <;> rfl

theorem certified {s : State Unit} {t} {u : Update s} (ok : repairTarget s t = .ok u) :
    pending s t = some u.patch ∧ t.layout.build = some u.file ∧
    ∃ c, t.check u.file = .ok c := by
  have same := exact_target s t
  rw [phases,ok] at same
  refine ⟨(finish_cache ok).2,?_⟩
  cases built : t.layout.build with
  | none => rw [built] at same; contradiction
  | some b =>
    rw [built] at same
    simp only [result,Except.map,Bind.bind,Except.bind,pure,Except.pure] at same
    cases checked : t.check b with
    | error => rw [checked] at same; contradiction
    | ok c =>
      rw [checked] at same
      cases same
      exact ⟨rfl,c,checked⟩

/-- Even if the new input or transitive library closure differs, a
successful same-sized update uses no stores exactly when the old file
already contains the complete fresh image. -/
theorem no_stores {s : State Unit} {t} {u : Update s} (ok : repairTarget s t = .ok u) :
    u.patch.writes = [] ↔ u.file = resize s.input t.layout.size := by
  obtain ⟨prepared,built,_⟩ := certified ok
  have valid := (LinkReference.Cell.pack_iff t.layout.size t.layout.cells).mp ⟨u.file,built⟩
  have ready := (LinkReference.Cell.ready_iff ..).mpr valid
  obtain ⟨apart,fits⟩ := fields valid
  have eq : patch s.input t.layout.size (t.layout.cells.map LinkReference.Cell.write) = u.patch := by
    simpa [pending,cells,guard,ready] using prepared
  have image := u.wrote
  rw [← eq,patch_exact _ apart fits] at image
  rw [← eq,patch_null _ apart fits,image,Option.some.injEq]

variable {E : Type}

/-- Include the ordinary input and selection pipeline, preserving its
diagnostic on any error. The incremental branch never calls a fresh
writer, even for its first link. -/
def repair (prepare : E → Except String Target) : Repair Unit E := fun s e =>
  (prepare e).bind (repairTarget s)

def fresh (prepare : E → Except String Target) (e : E) :=
  (prepare e).bind Target.fresh

theorem exact_repair (prepare : E → Except String Target) :
    Equivalent (repair prepare) (fresh prepare) := by
  intro s e
  unfold repair fresh
  cases prepare e with
  | error => rfl
  | ok t => exact exact_target s t

theorem edits (prepare : E → Except String Target) (s : State Unit) (es : List E) :
    (run (repair prepare) s es).1 = es.map (fresh prepare) ∧
    (run (repair prepare) s es).2.file = (es.map (fresh prepare)).foldl visible s.file :=
  history (exact_repair prepare) s es

end LinkDelta.Dynamic
