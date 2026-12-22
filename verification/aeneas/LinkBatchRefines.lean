import LinkLegacyCopy
import LinkBatchNative
import LinkGlobalAssign
import LinkReferenceStrippedProofs

/-! Starting with physical ELF input sections, both writers produce
the complete memory image of every initialized contribution. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types

/-- Leave room for the fresh path's bounds check, even on a host
whose usize is narrower than the addresses in the input. Each live
RELA field must be supported by the replacement writer. -/
structure InCore (r : Request) : Prop where
  size : ∀ ms, r.members = .ok ms → ∀ b ∈ r.regular ++ ms, b.size + 8 ≤ Std.Usize.max
  widths : ∀ {j}, prepare r = .ok j → ∀ a ∈ sites j.source (oracle j.source.input),
    a.kind ≠ .literal → 4 ≤ a.kind.form.width

theorem InCore.inMemory {r : Request} (host : InCore r) : InMemory r := by
  intro ms archive b member
  have := host.size ms archive b member
  omega

def Agrees (select : SelectorFn) (r : Request) (j : Job) (l : Layout) (out : ByteArray) :=
  ∃ ms, r.members = .ok ms ∧
    ∀ p ∈ j.parts, (p.zeroFill ∧ ZeroStorage l out p) ∨
      ∃ idx b f sec, Origin (r.regular ++ ms) p idx b f sec ∧
        p.zeroFill = false ∧ LinkArrays.initialized sec.kind ∧
        ∃ (size : b.size ≤ Std.Usize.max) (fits : sec.size ≤ Std.Usize.max),
          ∀ g, ∃ dst, (∀ w, run select w j l g p.block.id sec idx b f size
              (rowOffsets f sec) (copied b f sec fits) = ok (some dst)) ∧
            (∀ t xs total, FileNumbers t xs idx f total (Equivalent select j l) → ∃ s : Symbols,
              SameRows s (collect select j l g idx b f) ∧ s.owners.val.length = total ∧
              xs.mapM (Keys.publish t) = ok s.row.val ∧ xs.mapM (Keys.lookup t) = ok (s.row.val.map some) ∧
              Written j s l p.block.id sec idx b f size
                (rowOffsets f sec) (copied b f sec fits) dst) ∧
            dst.val.length = p.size ∧
            (contents dst).map some = memory out (atId l p.block.id).address p.size

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}

theorem all_parts {select : SelectorFn} (ready : prepare r = .ok j) (file : Implements j l out)
    (host : InCore r) (pick : correct select j l) : Agrees select r j l out := by
  obtain ⟨ms,archive,_,_,info⟩ := payload ready file
  refine ⟨ms,archive,?_⟩
  intro p mem
  rcases info p mem with ⟨⟨_,_,rfl⟩,zero⟩ | ⟨idx,b,f,sec,src,part⟩
  · exact .inl ⟨rfl,zero⟩
  cases z : p.zeroFill with
  | true =>
    rw [ite_eq_left z] at part
    exact .inl ⟨rfl,part.2⟩
  | false =>
    rw [ite_eq_right (by simp [z])] at part
    obtain ⟨kind,extent,rs,rows,live,read⟩ := part
    have bound := host.size ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
    have size : b.size ≤ Std.Usize.max := by omega
    have fits : sec.size ≤ Std.Usize.max := by omega
    have len := src.2.2.2.2.1
    let input := copied b f sec fits
    have bytesIn : (contents input).length = sec.size := by simp [contents,input,copied_length]
    have count : input.val.length = p.size := copied_length.trans len.symm
    refine .inr ⟨idx,b,f,sec,src,rfl,kind,size,fits,?_⟩
    intro g
    obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
    obtain ⟨dst,result,done⟩ := replay (size := size) ready file pick mem (host.widths ready)
      archive src.1 src.2.1
      (declarations parsed).partition (declarations parsed).count (by omega)
      g (callback_rows src rows) len rows.ordered live input count
    have length : dst.val.length = p.size := by simpa only [contents,List.length_map,count] using done.1
    refine ⟨dst,(result _ ⟨rfl,rfl⟩).normal,?_,length,?_⟩
    · intro t xs total spec
      obtain ⟨s,same,capacity,ids,byName⟩ := native_rows spec g b
      exact ⟨s,same,capacity,ids,byName,result s same⟩
    rw [len]
    by_cases rev : LinkLegacy.reversed b f sec
    · exact callback_complete src rows rev bytesIn done
    refine Replays.complete (b := b) bytesIn ?_ ?_ done
    · intro i hi
      have hit : i < input.val.length := by rw [count,len]; exact hi
      have original : input = table b sec fits := by simp [input,copied,rev]
      rw [original] at hit
      rw [original,contents,List.getElem?_map,List.getElem?_eq_getElem hit,Option.map_some,table_byte hit]
    · intro i hi miss
      obtain ⟨v,mapped,correctByte⟩ := read i (by rwa [len])
      rw [miss] at correctByte
      rw [mapped]
      exact congrArg some correctByte

/-- Choose a translated layout assignment for physical definitions.
The remaining slot and relocation processing is common to both paths. -/
def withMasks (mode : GlobalValue.Mode) (r : Request) (keep : Selection.Eliminate) : SelectorFn :=
  fun j => usingAssignment keep (GlobalValue.assign mode r j) j

theorem resolvesUsing (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (file : Implements j l out) (host : InCore r) (small : (catalog j).length ≤ 2^64)
    {keep : Selection.Eliminate}
    (masked : InMemory r → keep (select j.source.input) = ok (unmasked j.source.input)) :
    correct (withMasks mode r keep) j l := by
  intro a live
  exact resolvesWith ready file small (masked host.inMemory)
    (GlobalValue.assigned mode ready file host.inMemory) live

def resolve (mode : GlobalValue.Mode) (r : Request) : SelectorFn :=
  withMasks mode r (Comdat.surviving r)

theorem resolves (mode : GlobalValue.Mode) (ready : prepare r = .ok j) (file : Implements j l out)
    (host : InCore r) (small : (catalog j).length ≤ 2^64) : correct (resolve mode r) j l :=
  resolvesUsing mode ready file host small (Comdat.surviving_ok ready)

variable (mode : GlobalValue.Mode)

theorem link_agrees (ok : link r = .ok out) (host : InCore r) :
    ∃ j, prepare r = .ok j ∧ ((catalog j).length ≤ 2^64 → Agrees (resolve mode r) r j (layout j) out) := by
  obtain ⟨j,ready,file⟩ := linked ok
  exact ⟨j,ready,fun small => all_parts ready file host (resolves mode ready file host small)⟩

theorem audit_agrees (ready : prepare r = .ok j) (ok : auditImage j out = .ok l)
    (host : InCore r) (small : (catalog j).length ≤ 2^64) : Agrees (resolve mode r) r j l out :=
  let file := ((auditImage_iff ..).mp ok).2
  all_parts ready file host (resolves mode ready file host small)

/-- Stripping the output symbols and section directory leaves the
correspondence with the two Rust writers intact. No reachability
premise is needed once the byte audit has succeeded. -/
theorem stripped_agrees (ready : prepare r = .ok j) (ok : Stripped.audit j out = .ok l)
    (host : InCore r) (small : (catalog j).length ≤ 2^64) :
    Extracted.Agrees j l out ∧ Fresh.Agrees j l out ∧ Binding.Agrees j l out ∧
    Agrees (resolve mode r) r j l out := by
  have file := ((Stripped.audit_iff ..).mp ok).2
  have scope := supported ready
  exact ⟨Extracted.image_agrees file scope, Fresh.image_agrees file scope,
    Binding.image_agrees file scope, all_parts ready file host (resolves mode ready file host small)⟩

end LinkReference.Batch
