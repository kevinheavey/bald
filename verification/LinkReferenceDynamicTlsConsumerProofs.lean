import LinkReferenceDynamicTlsBatch
import LinkReferenceDynamicTlsScope
import LinkReferenceDynamicCopy
import LinkReferenceDynamicGotProofs
import LinkReferenceOrigin

namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records)

variable {x : Image} {b : ByteArray} {u : Use}

/-- No skipped marker, spare resolver call, or overlapping instructions. -/
theorem input_exact {f : FileInfo} {text : Section} {rs : List Record} {helper : Nat} {us : List Use}
    (ok : uses b f text rs helper = .ok us) :
    rs = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold uses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  have h := LinkObjects.checked paired
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.2,of_decide_eq_true (LinkObjects.checked disjoint)⟩

/-- Every selected row contributes to one decoded TLS sequence, in
input order. Every other row goes to ordinary resolution unchanged. -/
theorem split_exact {f : FileInfo} {text : Section} {ps rest : List Nat}
    {syms : List Import} {defs : List Export} {us : List Use}
    (tls : (syms.any (·.kind == 6) || defs.any (·.kind == 6)) = true)
    (ok : separate b f text syms defs ps = .ok (us,rest)) :
    rest = ps.filter (not ∘ selected b f syms defs) ∧
    ∃ helper, (ps.filter (selected b f syms defs)).map (fun p => Relr.Dynamic.Runtime.record b p false) =
      us.flatMap (·.input helper) := by
  unfold separate at ok
  simp only [tls,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.partition_eq_filter_filter] at ok
  split at ok
  · rename_i empty
    cases ok
    exact ⟨rfl,0,by simp [List.isEmpty_iff.mp empty]⟩
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,decoded,ok⟩ := LinkObjects.bind_read ok
  cases ok
  exact ⟨rfl,_,(input_exact decoded).1⟩

private theorem member {us : List Use} (h : u ∈ us) : u.slot ∈ slots us :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem h)

private theorem apart {a b : Slot} (ss : List Slot) (ha : a ∈ ss) (hb : b ∈ ss) (ne : a ≠ b) :
    let off := fun s => bytesFor (ss.take (ss.idxOf s))
    off a + a.width ≤ off b ∨ off b + b.width ≤ off a := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    by_cases ea : s = a
    · subst s; simp [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne]
    by_cases eb : s = b
    · subst s; simp [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea]
    have tail := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ea))
      ((List.mem_cons.mp hb).resolve_left (Ne.symm eb))
    simpa [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea,beq_eq_false_iff_ne.mpr eb,
      Nat.add_assoc] using tail

/-- Repeated requests for the same name and model reach the same slot.
Distinct requests have disjoint extents even when the names agree. -/
theorem sharing {us : List Use} {v : Use} (hu : u ∈ us) (hv : v ∈ us) (m : Map) (base : Nat) :
    (u.slot = v.slot → target m us u.slot base = target m us v.slot base) ∧
    (u.slot ≠ v.slot → target m us u.slot base + u.slot.width ≤ target m us v.slot base ∨
      target m us v.slot base + v.slot.width ≤ target m us u.slot base) := by
  refine ⟨fun h => by rw [h],fun ne => ?_⟩
  simpa [target,offsetOf,Nat.add_assoc] using apart (slots us) (member hu) (member hv) ne

open Relr.Dynamic.Tls (Block Binding dtpoff dtpmod tpoff gd ie desc runDesc)

/-- Interpret the model's GD pair, IE word or static descriptor for
the thread selected by tp. -/
def address (model : Model) (xs : List Block) (tp resolver : Nat) (w : Binding) :=
  let block : Block := ⟨tp,w.id,w.delta,[]⟩
  match model with
  | .gd => gd xs tp (dtpmod block) (dtpoff w.value 0)
  | .ie => some (ie tp (tpoff block w.value 0))
  | .desc => runDesc resolver tp (desc resolver block w.value 0)

/-- The provider is picked in runtime lookup order. For a valid loader
placement, all three forms reach that definition in the calling thread. -/
theorem providerAddress {ms : List Relr.Dynamic.Tls.Module}
    (found : (Relr.Dynamic.Tls.lookup ms u.slot.name).isSome = true) :
    ∃ w m s, Relr.Dynamic.Tls.lookup ms u.slot.name = some w ∧
      m ∈ ms ∧ s ∈ m.defs ∧ s.name = u.slot.name ∧
      ∀ xs tp resolver, Relr.Dynamic.Tls.layout xs → m.block tp ∈ xs →
        dtpoff s.value 0 < (m.block tp).init.length →
        address u.slot.model xs tp resolver w = some ((m.block tp).base + dtpoff s.value 0) := by
  obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨m,hm,s,hs,name,id,delta,value⟩ := (Relr.Dynamic.Tls.selected found).2.2
  refine ⟨w,m,s,found,hm,hs,name,fun xs tp resolver ok mem live => ?_⟩
  obtain ⟨general,initial,descriptor⟩ := Relr.Dynamic.Tls.addresses ok mem resolver _ _ live
  unfold address
  rw [← id,← delta,← value]
  cases u.slot.model
  · exact general
  · exact congrArg some initial
  · exact descriptor

end LinkReference.Dynamic.TlsUse
