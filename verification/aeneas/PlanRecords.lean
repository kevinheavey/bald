import PlanBuild
import PlanFits

/-! **Unwind records.** A plan copies each unwind record that the output has around the fields that the linker writes: the pointer to the CIE at byte 4, and those
of relocations. Here the part for a record covers its piece of the new link. `Recalls` is what is assumed of one record. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch WindowGaps
open PlanParts (Record Fresh)
open PatchedLink (Piece Steady)
namespace PlanRecords
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The linker writes byte `k` of the record that starts at `at_` in the unwind section. `relas` are the offsets and widths of the relocated fields. -/
def Linked (relas : List (Std.U64 × Std.U64)) (at_ k : Nat) : Prop :=
  4 ≤ k ∧ k < 8 ∨ ∃ r ∈ relas, at_ ≤ r.1.val ∧ r.1.val ≤ at_ + k ∧ at_ + k < r.1.val + r.2.val

/-- **What is assumed** of a record of `len` bytes at `at_` in the unwind section `sec`, which the last link put at `place`: a full link copies it from the input,
puts it where it was, and writes the same into the same fields. `p` is its piece in the old link and `q` the one in the new link. -/
structure Recalls (data : Slice Std.U8) (sec : Fresh) (relas : List (Std.U64 × Std.U64)) (at_ len : Std.U32) (place : Std.U64) (p q : Piece Std.U8) : Prop where
  place : place.val = p.start
  start : q.start = p.start
  room : q.start + q.bytes.length ≤ q.stop
  size : p.bytes.length = len.val
  within : sec.body.offset.val + at_.val + len.val ≤ data.val.length
  bytes : q.bytes = (data.val.drop (sec.body.offset.val + at_.val)).take len.val
  field : q.field = p.field
  linked : ∀ k, k < len.val → ((q.field k).isSome ↔ Linked relas at_.val k)
  inside : ∀ k, (q.field k).isSome → k < len.val

def num := PlanMeant.num

omit [Foreign σ] [Calls σ] in
/-- The windows of a record are what the linker writes. -/
private theorem windows_exact {relas : List (Std.U64 × Std.U64)} {at_ len : Std.Usize} {ws : List PlanFrames.Window} (windows : PlanFrames.Windows relas at_ len ws)
    (host : UScalar.size .Usize = 2 ^ 64) (small : len.val < 2 ^ 32) (narrow : ∀ r ∈ relas, r.2.val ≤ 8) {k : Nat} (lt : k < len.val) :
    Inside (ws.map num) k ↔ Linked relas at_.val k := by
  have ends {r : Std.U64 × Std.U64} {w} (m : r ∈ relas) (h : PlanFrames.Holds at_ len r w) : at_.val + w.start.val = r.1.val ∧ w.end.val = w.start.val + r.2.val := by
    obtain ⟨a,b,c,_⟩ := h
    have := narrow r m
    have := r.1.hBounds
    rw [host] at a c
    rw [Nat.mod_eq_of_lt (by scalar_tac)] at a
    rw [Nat.mod_eq_of_lt (a := r.2.val) (by omega),Nat.mod_eq_of_lt (by omega)] at c
    exact ⟨a,c⟩
  constructor
  · rintro ⟨_,m,lo,hi⟩
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    change w.start.val ≤ k at lo; change k < w.end.val at hi
    rcases windows.sole w mw with rfl | ⟨r,mr,h⟩
    · exact .inl ⟨lo,hi⟩
    · obtain ⟨a,b⟩ := ends mr h
      exact .inr ⟨r,mr,by omega,by omega,by omega⟩
  · rintro (h | ⟨r,mr,a,b,c⟩)
    · exact ⟨_,List.mem_map_of_mem windows.pointer,h.1,h.2⟩
    · have := r.1.hBounds
      have e : r.1.val % UScalar.size .Usize = r.1.val := by rw [host]; exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨w,mw,h⟩ := windows.every r mr ⟨by omega,by omega⟩
      obtain ⟨x,y⟩ := ends mr h
      refine ⟨_,List.mem_map_of_mem mw,?_,?_⟩
      · change w.start.val ≤ k; omega
      · change k < w.end.val; omega

omit [Foreign σ] [Calls σ] in
private theorem listed (ws : alloc.vec.Vec PlanFrames.Window) : PlanMeant.Shows (.Explicit (alloc.vec.Vec.deref ws)) (ws.val.map num) := by
  refine ⟨⟨_,rfl,by simp [alloc.vec.Vec.deref]⟩,fun i => ⟨ws.val[i.val]?,?_,by simp [num]⟩⟩
  simp [bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied,alloc.vec.Vec.deref]

variable {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ]

/-- **One unwind record fits the new link**: the part covers its piece. A record that the output does not have needs none. -/
theorem record_fits {relas : List (Std.U64 × Std.U64)} {fields blob} {sec : Fresh} {hash_ windows_ : Std.U64} {new : bald_input_fingerprint.FdeRec}
    {old : bald_input_cache_fingerprint.FdeBlobRec} {made : List PatchSec} {data map output : Slice Std.U8} {p q : Piece Std.U8} (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = data)
    (host : UScalar.size .Usize = 2 ^ 64) (narrow : ∀ r ∈ relas, r.2.val ≤ 8)
    (recalls : ∀ place, old.out_off = some place → Recalls data sec relas new.in_off new.len place p q)
    (done : PlanFrames.Made relas fields blob sec hash_ windows_ new old made) :
    old.out_off = none ∧ made = [] ∨
    ∃ part o, made = [part] ∧ part.output = some o ∧ PlanWhole.Covers (PlanFits.image output) map (file,PlanFits.V.ofPart o) [(p,q)] := by
  obtain ⟨_,_,done⟩ := done
  cases out : old.out_off with
  | none => rw [out] at done; exact .inl ⟨rfl,done⟩
  | some place =>
    rw [out] at done
    obtain ⟨part,o,ws,one,is,_,off,size,src,mode,at_,len,ha,hl,windows⟩ := done
    have r := recalls place out
    have length : q.bytes.length = new.len.val := by rw [r.bytes,List.length_take,List.length_drop]; have := r.within; omega
    have source : o.src_off.val = sec.body.offset.val + new.in_off.val := by
      rw [src]; refine Nat.mod_eq_of_lt ?_
      have := r.within; have := data.property; have := UScalar.size .Usize
      simp only [UScalar.size] at *; scalar_tac
    have exact_ {k} (lt : k < new.len.val) := windows_exact windows host (by rw [hl]; exact new.len.hBounds) narrow (k := k) (by omega)
    rw [ha] at exact_
    refine .inr ⟨part,o,one,is,.one (by change o.out_off ≠ none; rw [off]; simp) fun d e => ?_⟩
    rw [own d e]
    refine .window (windows := PlanFits.V.ofUnion (.Explicit ws)) (zero_to := 0#u64) (by simp only [PlanFits.V.ofPart,mode,PlanFits.V.ofMode])
      ⟨fun off' e' => ?_,size.trans length.symm,?_,by simp,r.room⟩ (PlanFits.viewed rfl) (PlanFits.checked_windows (listed ws))
      ⟨r.start,length.trans r.size.symm,r.field,fun k some_ => (exact_ (r.inside k some_)).mpr ((r.linked k (r.inside k some_)).mp some_),fun k win none_ => ?_⟩
    · change o.out_off = some off' at e'
      rw [off] at e'; cases e'; rw [r.start]; exact r.place
    · change q.bytes = (data.val.drop o.src_off.val).take o.size.val
      rw [source,size]; exact r.bytes
    · by_cases lt : k < new.len.val
      · have := (r.linked k lt).mpr ((exact_ lt).mp win)
        rw [none_] at this; simp at this
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by have := r.size; omega)]

#print axioms record_fits

end PlanRecords
