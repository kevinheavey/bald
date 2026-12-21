import LinkRetainedHistory
import LinkHistoryReference

/-! A third placement may come from the native linker. Recover it
from the published file. A forwarding entry must live in that same
file and account for every redirected physical field. -/
namespace LinkRetained
open LinkPlan LinkObjects LinkReference LinkResolve
open LinkHistoryReference (Physical Reaches)

structure Native (j : Job) (file : ByteArray) where
  out : Output
  via : Bool
  layout : Mapping j out.layout file
  ok : Correct j.source out
  bytes : ∀ ref, Correct j.source ref →
    Physical j (if via then .forwarded file else .published file) out ref

def inspect (j : Job) (file : ByteArray) (l : Layout) : Except String (Native j file) := do
  if map : Mapping j l file then
    if h : validateAt j.source l file then
      return ⟨observed j.source l file,false,map,(validateAt_iff ..).mp h,fun _ _ => ⟨rfl,rfl⟩⟩
    let some w := Forward.inferThunk j l file | throw "missing forwarding entry"
    if fields : Forward.Checked j l file w then
      if good : valid j.source.input && covered j.source l then
        match made : LinkLayout.fresh file.size (plan j.source l (oracle j.source.input)) with
        | none => throw "invalid direct placement"
        | some img =>
          have both := (Bool.and_eq_true ..).mp good
          return ⟨⟨l,img⟩,true,map,
            ⟨(valid_exact _).mp both.1,both.2,(LinkLayout.fresh_correct made).1,
              (LinkLayout.fresh_correct made).2.1⟩,
            fun _ ref => ⟨w,fields,fields.observations_eq ref⟩⟩
      throw "invalid direct resolution"
    throw "invalid physical fields"
  throw "unmapped image"

variable {s : State} {e : Edit} {j : Job} {u : LinkDelta.Update s} {b file : ByteArray}

def Native.seen (n : Native j file) : Seen :=
  if n.via then .forwarded file else .published file

/-- The reference, the incremental Lean writer and the Rust
publication can all use different layouts. The two native inspections
(cold and warm) can be supplied independently. -/
theorem Installed.compared (ok : Installed s e j u b) (n : Native j file) :
    let kept := observed j.source u.cache.placement u.file
    let ref := observed j.source (layout j) b
    Agree j.source n.out kept ∧ Physical j n.seen n.out kept ∧
    Agree j.source n.out ref ∧ Physical j n.seen n.out ref :=
  ⟨LinkReference.agree n.ok ok.valid.2,n.bytes _ ok.valid.2,
   LinkReference.agree n.ok ok.fresh.2,n.bytes _ ok.fresh.2⟩

theorem Installed.calls (ok : Installed s e j u b) (n : Native j file)
    {os : List Object} {a : Site} {d : Defn}
    (selected : j.source.input.extraction os) (live : Active j.source os a)
    (name : a.key = some Forward.name) (kind : a.kind = .plt32) (add : a.addend = -4)
    (winner : Chosen (ordered os Forward.name) d) :
    Reaches j n.seen n.out (observed j.source u.cache.placement u.file) a d ∧
    Reaches j n.seen n.out (observed j.source (layout j) b) a d := by
  obtain ⟨first,old,second,new⟩ := ok.compared n
  exact ⟨LinkHistoryReference.reaches first old selected live name kind add winner,
    LinkHistoryReference.reaches second new selected live name kind add winner⟩

end LinkRetained
