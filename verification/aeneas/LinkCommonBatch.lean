import LinkCommonRefines
import LinkBatchRefines

/-! Feed the whole-section proof with the generated Rust fold over
the original COMMON requests, in place of the normalized catalog. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types

open LinkBinding.Common Selector

def fromRequests : SelectorFn := fun j l g u x =>
  match x.symbol with
  | none => ok (.resolved nullTarget)
  | some k =>
    let ds := unmasked j.source.input
    let slots : Sections := Slice.from [] (by simp)
    Stream.pick (seed g (catalog j)) 0#usize slots (rows ds k) u x.weak (Stream.storageBase l k)

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}

theorem requests_correct (ready : prepare r = .ok j) (file : Implements j l out)
    (small : (catalog j).length ≤ 2^64) : correct fromRequests j l := by
  intro a x live den g id exec buf u
  have kind := den.1
  have sym := den.2.2.2.2.2.1
  have weak := den.2.2.2.2.2.2
  cases h : a.key with
  | none =>
    exact ⟨nullTarget,by simp [fromRequests,sym,h],
      by simp [Addressed,operandValue,nullTarget,place,h]⟩
  | some k =>
    let p := seed g (catalog j)
    let slots : Sections := Slice.from [] (by simp)
    have table : Stream.Table p u l (unmasked j.source.input) k := by
      intro d _ win
      obtain ⟨_,_,parsed⟩ := prepared_inputs ready
      rw [effective _ (parsed_plan parsed).sound] at win
      have m : d ∈ catalog j := (List.mem_filter.mp (selected_member win)).1
      have ref : oracle j.source.input k = some d := win
      have addr := (actual file small live h win).2.2
      dsimp only [p,u,seed,buildUse]
      rw [lookupAt_numberOf small m,kind]
      rw [lookupAt_numberOf small m] at addr
      exact ⟨rfl,rfl,by simpa [place,h,ref] using addr⟩
    obtain ⟨t,res,val⟩ := Stream.picked ready file live h p 0#usize slots u table
    refine ⟨t,by rw [fromRequests,sym,h,weak]; exact res,?_⟩
    simpa only [Addressed,Stream.Addressed,place,h,Option.bind_some,u,buildUse,kind] using val

theorem link_requests (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 → Agrees fromRequests r j (layout j) out) := by
  obtain ⟨j,ready,file⟩ := linked ok
  exact ⟨j,ready,fun small => all_parts ready file host (requests_correct ready file small)⟩

theorem audit_requests (ready : prepare r = .ok j) (ok : auditImage j out = .ok l)
    (host : InCore r) (small : (catalog j).length ≤ 2^64) : Agrees fromRequests r j l out :=
  let file := ((auditImage_iff ..).mp ok).2
  all_parts ready file host (requests_correct ready file small)

theorem stripped_requests (ready : prepare r = .ok j) (ok : Stripped.audit j out = .ok l)
    (host : InCore r) (small : (catalog j).length ≤ 2^64) : Agrees fromRequests r j l out :=
  let file := ((Stripped.audit_iff ..).mp ok).2
  all_parts ready file host (requests_correct ready file small)

end LinkReference.Batch
