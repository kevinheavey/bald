import IncrementalElfWhole
import IncrementalElfHistoryEdits

/-! Stream 92 to stream 11. The generic theorem takes images, not successful
reads. The full-link obligations are exactly those of History.static_agrees.
They concern the original inputs and files and never mention storage. -/
namespace IncrementalElf.Persisted
open CacheImage CacheClaims LinkReference LinkReference.Equivalence SystemLink.Meaning

variable {F N S : Type} {f : Format} {project : View → Option (Retained F N)}
  {m : Model F N S} {a b c : Revision F N S} {inv : Invocation}

structure Store (f : Format) (project : View → Option (Retained F N)) (a : Revision F N S) where
  data : Bytes
  contents : Contents
  image : Image f.hash f.exe f.symbol f.align contents data
  fields : project (view (whole contents)) = some ⟨a.cache,a.layout,a.record⟩

def Store.publication (s : Store f project a) : Publication (reopen f project) a :=
  publish s.image s.fields

def Store.revision (s : Store f project a) := a.persist (pack s.data)

private theorem job (s : Store f project a)
    (h : ∃ p ref, Static inv a p ref ∧ Fresh inv a p) :
    ∃ p ref, Static inv s.revision p ref ∧ Fresh inv s.revision p := by
  obtain ⟨p,ref,st,fr⟩ := h
  refine ⟨p,ref,⟨st.asks,st.machine,st.fixed,st.kind,st.interpreter,st.reference⟩,?_⟩
  cases fr with
  | whole claim domain linked => exact .whole claim domain linked
  | checked ok => exact .checked ok

theorem static_agrees (start : Ready m a) (run : History m a [b,c] [.patch,.patch])
    (s : Store f project a) (t : Store f project b) (u : Store f project c)
    (jobs : ∀ x ∈ [b,c], ∃ p ref, Static inv x p ref ∧ Fresh inv x p) :
    ∀ x ∈ [t.revision,u.revision], Ready (m.reopen (reopen f project)) x ∧
      ∃ p ref, Static inv x p ref ∧ Shows p ref ∧ Shows p x.link.output.bytes := by
  have persisted := History.persist_two start run s.publication t.publication u.publication
  apply persisted.static_agrees (fun _ => start.persist s.publication)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact job t (jobs b (by simp))
  · obtain rfl := List.mem_singleton.mp hx
    exact job u (jobs c (by simp))

namespace Sample

def store {v : Nat} (h : Small v) : Store format Sample.project (Example.rev (UInt8.ofNat v)) :=
  ⟨wire v,contents v,image h,fields h⟩

/-- For these two edits the readback, admission, coverage and write premises
are discharged. As in the original Example, the input contributions are
not ELF object files. No Static or Fresh witness for them is asserted. -/
theorem agreement (jobs : ∀ x ∈ [Example.rev 2,Example.rev 3],
    ∃ p ref, Static inv x p ref ∧ Fresh inv x p) :
    ∀ x ∈ [rev 2,rev 3], Ready model x ∧
      ∃ p ref, Static inv x p ref ∧ Shows p ref ∧ Shows p x.link.output.bytes :=
  static_agrees (Example.full_ready 1) Example.two_steps.1
    (store (v := 1) (.inl rfl)) (store (v := 2) (.inr (.inl rfl)))
    (store (v := 3) (.inr (.inr rfl))) jobs

end Sample
#print axioms static_agrees
#print axioms Sample.agreement
end IncrementalElf.Persisted
