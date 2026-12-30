import FrameAdded
import FramePlt

/-! The plans that `attach_one` adds, one call after the other, lie one behind the other behind the records of the inputs, and are what [FramePlt](FramePlt.lean) asks for. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh
open FramePlans (Chain)
open FramePlt (Stack total_ Ready shipped)
open FrameAdded (Plan Frag Frames File Picked before blank)
namespace FrameBooked
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `attach_one` calls the shipped `describe`, which leaves the link to the next plan alone. -/
structure Linked (σ : Type) [Foreign σ] [Calls σ] : Prop where
  describe_ : ∀ (p q : Plan) cie (e : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries), _root_.bald_output_apply_eh.bald_plt_unwind.x86.describe (σ := σ) p cie e = ok (.Ok (),q) →
    _root_.bald_plt_unwind.x86.describe (shipped p) cie ⟨e.split,e.header,e.ibt,e.bias⟩ = ok (.Ok (),shipped q)

/-- The layout after some calls, from `first` on. `n` is where the records of the inputs end, and `v` has these. -/
structure Book (files : Slice (File (σ := σ))) (v : List (Frag (σ := σ))) (n : Nat) (first eh : Frames (σ := σ)) (ps : List Plan) : Prop where
  chain : Chain eh.generated ps
  stack : Stack n ps.reverse
  size : eh.size.val = n+total_ ps+4
  count : eh.fde_count.val = first.fde_count.val+ps.length
  same : eh.frags = first.frags ∧ eh.base = first.base ∧ eh.header_proof = first.header_proof
  ready : ∀ p ∈ ps, 0 < p.span.val ∧ ∃ own e len back, Ready p own e len back
  /-- A plan without a header of its own has one of the inputs', with the bytes of `standard` and without relocations. -/
  reuse : ∀ p ∈ ps, p.fde.val = 0 → ∃ frag ∈ v, frag.kind = .Cie 0#u32 ∧ frag.out_off = p.cie ∧ ∃ (eh' : Frames (σ := σ)) (usual : Array Std.U8 24#usize),
    eh'.header_proof = first.header_proof ∧ _root_.bald_output_apply_eh.bald_plt_unwind.x86.standard (σ := σ) true false = ok usual ∧ Picked eh' files usual.val frag

theorem opened {files : Slice (File (σ := σ))} {v : List (Frag (σ := σ))} {eh : Frames (σ := σ)} (none_ : eh.generated = none) (long_ : 4 ≤ eh.size.val) : Book files v (eh.size.val-4) eh eh [] where
  chain := none_ ▸ .done
  stack := trivial
  size := by simp only [total_,List.map_nil,List.sum_nil]; omega
  count := rfl
  same := ⟨rfl,rfl,rfl⟩
  ready := by simp
  reuse := by simp

theorem stack_end : ∀ {qs : List Plan} {n : Nat} {p : Plan}, Stack n qs → p.offset.val = n+total_ qs → Stack n (qs ++ [p])
  | [], n, p, _, h => ⟨by simpa [total_] using h,trivial⟩
  | q :: qs, n, p, ⟨a,rest⟩, h => ⟨a,stack_end rest (by simp only [total_,List.map_cons,List.sum_cons] at h ⊢; omega)⟩

/-- What `describe` makes of the plan that `attach_one` gives it. -/
theorem asked (linked : Linked σ) {offset : Std.U64} {code : bald_layout_merge_types.OutputSectionId} {span header : Std.U64} {cie : Option Std.U64}
    {e : _root_.bald_output_apply_eh.bald_plt_unwind.x86.Entries} (plain : e.bias = false) (short : offset.val+28 < 2^32) (low : ∀ c ∈ cie, c.val ≤ offset.val) {p : Plan}
    (ran : _root_.bald_output_apply_eh.bald_plt_unwind.x86.describe (σ := σ) (blank offset code span header false true) cie e = ok (.Ok (),p)) (next : Option Plan) :
    (∃ own e len back, Ready (before p next) own e len back ∧ (own = true ∨ ∃ c, cie = some c)) ∧ p.offset = offset ∧ p.span = span ∧ p.cie = cie.getD offset ∧
      p.section = code ∧ p.code_offset = 0#u64 := by
  have blank_ : (Array.repeat 128#usize 0#u8).val = List.replicate 128 0#u8 := by simp [Array.repeat]
  unfold blank at ran
  generalize Array.repeat 128#usize 0#u8 = zeros at ran blank_
  have run := linked.describe_ _ _ _ _ ran
  obtain ⟨len,back,⟨a,b,c,d,e,f,g,h,i,j⟩,at_,span,named,part,start⟩ := FramePlt.describes (q := .mk none offset code span 0#u64 zeros 0#u8 false true false offset 0#u8 (UScalar.cast .U8 header) 0#u8 none) (p := p) (e := ⟨e.split,e.header,e.ibt,e.bias⟩) rfl rfl rfl rfl plain blank_ short low run
  refine ⟨⟨_,_,len,back,⟨a,b,c,d,e,f,g,h,i,j⟩,?_⟩,at_,span,named,part,start⟩
  cases cie with
  | none => exact .inl rfl
  | some c => exact .inr ⟨c,rfl⟩

/-- What one call adds to the plans: nothing if `FrameAdded.Skips` has a reason, else the plan of the whole section. -/
def Adds (eh : Frames (σ := σ)) (plt : bald_layout_types.PltSections) (sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))) (ps ps' : List Plan) : Prop :=
  ps' = ps ∧ FrameAdded.Skips eh plt sections .X86_64 ∨
    ∃ p s, ps' = p :: ps ∧ SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index sections plt.code = ok s ∧ p.section = plt.code ∧ p.span = s.size ∧
      p.code_offset = 0#u64 ∧ s.size ≠ 0#u64

/-- **One more call of `attach_one`.** For x86-64 with distances of 32 bits, and a PLT that is aligned like its entries. -/
theorem booked (linked : Linked σ) {files : Slice (File (σ := σ))} {n : Nat} {first eh eh' : Frames (σ := σ)} {ps : List Plan} {v : alloc.vec.Vec (Frag (σ := σ))}
    (book : Book files v.val n first eh ps) (frags : alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global first.frags = ok v)
    {plt : bald_layout_types.PltSections} {sections : Slice (bald_layout_merge_types.OutputSection (σ := σ))} {hints : bald_plt_unwind_types.Hints} (narrow : hints.wide = false)
    (plain : hints.bias = false) (short : eh.size.val+24 < 2^32) (ran : _root_.bald_output_apply_eh.bald_plt_unwind.attach_one eh plt sections (.X86_64,files,hints) = ok (.Ok (),eh')) :
    ∃ ps', Book files v.val n first eh' ps' ∧ Adds eh plt sections ps ps' ∧ total_ ps' ≤ total_ ps+255 := by
  rcases FrameAdded.attached (by rw [book.same.1]; exact frags) ran with ⟨rfl,skips⟩ | ⟨s,offset,x64,usual,p,cie,index,some_,off,wide_,std,added,is,header⟩
  · exact ⟨ps,book,.inl ⟨rfl,skips⟩,by omega⟩
  obtain rfl : true = x64 := Result.ok_injective wide_
  rw [narrow] at std
  obtain ⟨described,size,count⟩ := added
  have total := book.size
  have low : ∀ c ∈ cie, c.val ≤ offset.val := fun c m => by
    obtain ⟨frag,_,_,rfl,le,_⟩ := header c m; exact le
  rw [narrow] at described
  obtain ⟨ready,at_,span,named,part,start⟩ := asked linked plain (by omega) low described eh.generated
  have adds : Adds eh plt sections ps (before p eh.generated :: ps) := .inr ⟨_,s,rfl,index,part,span,start,some_⟩
  have some_ : 0 < s.size.val := Nat.pos_of_ne_zero fun h => some_ (UScalar.eq_of_val_eq h)
  have sum : total_ (before p eh.generated :: ps) = p.len.val+total_ ps := rfl
  have rev : total_ ps.reverse = total_ ps := by unfold total_; rw [List.map_reverse,List.sum_reverse]
  simp only at size count
  have byte : p.len.val < 2^8 := p.len.bv.isLt
  refine ⟨before p eh.generated :: ps,⟨?_,?_,?_,?_,?_,?_,?_⟩,adds,by omega⟩
  · rw [is]; exact .next (p := before p eh.generated) book.chain
  · rw [List.reverse_cons]
    refine stack_end book.stack ?_
    show p.offset.val = _
    rw [rev,at_]; omega
  · rw [sum,size,at_]; omega
  · rw [count,book.count,List.length_cons]; omega
  · rw [is]; exact book.same
  · intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨by show 0 < p.span.val; rw [span]; exact some_,by obtain ⟨a,b,c,d,h,_⟩ := ready; exact ⟨a,b,c,d,h⟩⟩
    · exact book.ready q m
  · intro q m zero
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨own,_,_,_,ready,either⟩ := ready
      have start := ready.start
      rcases either with rfl | ⟨c,rfl⟩
      · rw [zero] at start; cases start
      · obtain ⟨frag,mem,kind,rfl,_,picked⟩ := header c rfl
        exact ⟨frag,mem,kind,named.symm,eh,usual,book.same.2.2,std,picked⟩
    · exact book.reuse q m zero

#print axioms opened
#print axioms booked
end FrameBooked
