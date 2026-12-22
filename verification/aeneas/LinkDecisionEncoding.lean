import LinkDecisionBatch
import LinkPatchPredictBounds

/-! No extra hypothesis about a wire representation or a section trace.
Every accepted set of ET_REL inputs can supply typed Rust calls. Any
eligible calls for the same section projections must give the same program. -/
namespace LinkPatch.Admission
open Aeneas Aeneas.Std Result PatchPolicy Relr Relr.Store Relr.Elf
open bald_input_patch_spans.union LinkReference

def Encodes (prior : Scan.Block) (bs : List Selection.Body) (is : List Input) :=
  Inputs prior is ∧ is.map Input.body = bs

private def owned : WindowView → WindowUnion
  | .Explicit t => .Explicit ⟨t⟩
  | .Regular rows => .Regular rows

private theorem borrowed (v : WindowView) : WindowUnion.impl.view (owned v) = ok v := by
  cases v <;> simp [WindowUnion.impl.view,owned,alloc.vec.Vec.deref,alloc.vec.Vec.val]

private def other (s : Std.U64) := if s = 0#u64 then 1#u64 else 0#u64

private theorem miss (s : Std.U64) : (s == other s) = false := by
  by_cases hit : s = 0#u64
  · subst s; decide
  simp [other,hit]

private def record (p : Scan.Request) (n : Std.U32) : Selection.Policy → Previous
  | .output => ⟨.Output,1#u8,n,p.sec.sechash,p.sec.winhash⟩
  | .hashed b => ⟨.Hashed,1#u8,n,if b then p.sec.sechash else other p.sec.sechash,p.sec.winhash⟩

private theorem one {old : ByteArray} (host : old.size ≤ Std.Usize.max)
    (b : Selection.Body) (room : b.copy.base + b.copy.input.length ≤ old.size)
    (sorted : valid b.copy.input.length 0 b.copy.windows) (oct : ∀ x ∈ b.copy.input, x < 256)
    (small : b.copy.input.length < 2^32) (count : b.copy.windows.length ≤ b.copy.input.length) :
    ∃ i, (Admitted i ∧ i.p.prior = Field.buffer old host) ∧ i.body = b := by
  obtain ⟨p,k,ready,prior,src⟩ := Scan.realize (s := b.source) host room sorted oct
    (by change b.copy.windows.length ≤ _; omega)
  have size : p.sec.body.len.val = b.copy.input.length := by
    obtain ⟨_,fit,_⟩ := of_decide_eq_true ready.fits
    rw [Selection.Body.copy,← src]
    simp only [Scan.Request.source,Scan.Job.copy,Scan.Request.job,Scan.part_bytes,
      List.length_take,List.length_drop]
    omega
  let n : Std.U32 := ⟨BitVec.ofNat _ b.copy.input.length⟩
  have len : p.sec.body.len.val = n.val := by
    change _ = (BitVec.ofNat 32 b.copy.input.length).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,size]
  refine ⟨⟨record p n b.policy,p,owned p.view,k⟩,⟨⟨borrowed _,ready,?_,?_,?_,?_,?_⟩,prior⟩,?_⟩
  · cases b.policy <;> simp [record]
  · cases b.policy <;> simp [record]
  · cases b.policy <;> simp [record]
  · cases b.policy <;> exact len
  · cases b.policy <;> rfl
  · cases b with
    | mk s policy =>
      change p.source k = s at src
      cases policy with
      | output => simp [Input.body,record,src]
      | hashed hit => cases hit <;> simp [Input.body,record,src,miss]


private theorem ofEach {prior : Scan.Block} {bs}
    (all : ∀ b ∈ bs, ∃ i, (Admitted i ∧ i.p.prior = prior) ∧ i.body = b) :
    ∃ is, Encodes prior bs is := by
  induction bs with
  | nil => exact ⟨[],by simp [Encodes,Inputs]⟩
  | cons b bs ih =>
    obtain ⟨i,ok,rfl⟩ := all b List.mem_cons_self
    obtain ⟨is,valid,same⟩ := ih (fun x h => all x (List.mem_cons_of_mem _ h))
    exact ⟨i :: is,by simpa [Inputs] using And.intro ok valid,by simp [same]⟩

variable {previous : ByteArray} {before now : List ByteArray} {hashed : Bool}
    {pred : Predict.Prediction}

theorem encodable (host : previous.size ≤ Std.Usize.max)
    (made : Predict.predict previous before now hashed = .ok pred) :
    ∃ is, Encodes (Field.buffer previous host) pred.edits is := by
  obtain ⟨_,_,_,parts,_,pass,_⟩ := Predict.sound made
  have safe : Parallel.prepare previous.size (pred.edits.map Selection.Body.copy) := by
    simp only [Selection.preflight,Selection.ready,Bool.and_eq_true] at pass
    exact pass.1.1.1.1.1
  apply ofEach
  intro b mem
  obtain ⟨room,sorted,oct⟩ := (Parallel.checked safe).1 b.copy (List.mem_map_of_mem mem)
  obtain ⟨_,_,_,_,body⟩ := (Predict.coverage parts).2 b mem
  obtain ⟨small,count⟩ := Predict.extent body sorted
  exact one host b room sorted oct small count

/-- The Rust projections may use different offsets, window representations
or fingerprints. Equal projections imply the same ordered stores and
executable, including the empty program on an unchanged revision. -/
theorem forecast {host : previous.size ≤ Std.Usize.max} {is}
    (made : Predict.predict previous before now hashed = .ok pred)
    (args : Encodes (Field.buffer previous host) pred.edits is) :
    let ws := Selection.requests (bytes previous) pred.edits
    batch is = ok (some ws) ∧
    ∃ fits, Field.Steps (Field.buffer previous host) ws (Field.buffer pred.out fits) ∧
      ∀ stride (order : List Write), order.Perm (splitAll stride ws) →
        ByteStore.batch previous order = some pred.out := by
  obtain ⟨_,_,_,_,_,pass,valid,_⟩ := Predict.sound made
  obtain ⟨inputs,same⟩ := args
  rw [← same] at pass
  obtain ⟨ws,out,fits,ran,rfl,_,_,steps,cert⟩ := produce inputs pass
  rw [same] at ran steps cert
  have eq := Option.some.inj (cert.wrote.symm.trans valid.wrote)
  subst out
  exact ⟨ran,fits,steps,cert.schedule⟩

end LinkPatch.Admission
#print axioms LinkPatch.Admission.encodable
#print axioms LinkPatch.Admission.forecast
