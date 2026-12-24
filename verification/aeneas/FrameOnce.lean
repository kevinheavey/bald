import FrameCollect

/-! A small link whose inputs all have the same CIE keeps it once, before all of its FDEs. The reference reads
only such streams. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame bald_eh_frame.bald_layout_script_types FrameCollect
namespace FrameOnce

/-- The steps of `collect_serial` for the records `rs` of section `s` when every CIE has the same key. `known` is what its
map holds for this key: the number of the first CIE. -/
inductive Records (s : bald_input_types.InputSectionId) :
    Option EhFrameFragmentId → Placed → List Rec → Option EhFrameFragmentId → Placed → Prop
  | done {known p} : Records s known p [] known p
  | first {p r id q rs known e} : Room p r → Placed.cie p s r = ok (some id,q) → Records s (some id) q rs known e →
      Records s none p (r :: rs) known e
  | again {id p r v rs known e} : alloc.vec.Vec.push p.local_cies id = ok v →
      Records s (some id) { p with local_cies := v } rs known e → Records s (some id) p (r :: rs) known e
  | fde {before p r q rs known e} : Room p r → Placed.fde p s r = ok (true,q) → Records s before q rs known e →
      Records s before p (r :: rs) known e

/-- Each section starts without CIEs of its own. -/
inductive Sections : Option EhFrameFragmentId → Placed → List (bald_input_types.InputSectionId × List Rec) → Placed → Prop
  | done {known p} : Sections known p [] p
  | next {known p s rs before q more e} : Records s known { p with local_cies := alloc.vec.Vec.new _ } rs before q →
      Sections before q more e → Sections known p ((s,rs) :: more) e

/-- Nothing is kept before the first CIE. After it there are only FDEs, and they all belong to it. -/
def Once : Option EhFrameFragmentId → List Frag → Prop
  | none, fs => fs = []
  | some id, fs => id.val = 0 ∧ ∃ c rest, fs = c :: rest ∧ (∃ k, c.kind = .Cie k) ∧ ∀ f ∈ rest, ∃ enc, f.kind = .Fde id enc

theorem records_once {s : bald_input_types.InputSectionId} {known before : Option EhFrameFragmentId} {p q : Placed} {rs : List Rec}
    (run : Records s known p rs before q) : Kept p → Once known p.frags.val → Kept q ∧ Once before q.frags.val := by
  induction run with
  | done => exact fun kept once => ⟨kept,once⟩
  | @first p r id q rs known e room step _ ih =>
    intro kept once
    obtain ⟨id',q',kind,run,number,frags,_,_,kept'⟩ := cie_kept p s r kept room
    simp only [step,ok.injEq,Prod.mk.injEq,Option.some.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    have once : p.frags.val = [] := once
    refine ih kept' ⟨by rw [number,once]; rfl,_,[],by rw [frags,once]; rfl,⟨_,rfl⟩,by simp⟩
  | @again id p r v rs known e push _ ih =>
    intro kept once
    obtain ⟨zero,c,rest,frags,isCie,fdes⟩ := once
    refine ih (reuse_kept p kept v fun x hx => ?_) ⟨zero,c,rest,frags,isCie,fdes⟩
    have is : v.val = p.local_cies.val ++ [id] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      split at push
      · simp only [ok.injEq] at push; subst push; simp
      · simp at push
    rw [is,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact kept.locals x hx
    · exact ⟨c,by rw [zero,frags]; rfl,isCie⟩
  | @fde before p r q rs known e room step _ ih =>
    intro kept once
    have run := fde_kept p s r kept room
    split at run
    · simp [step] at run
    · rename_i id found
      obtain ⟨q',run,frags,_,_,kept'⟩ := run
      simp only [step,ok.injEq,Prod.mk.injEq,true_and] at run
      subst run
      obtain ⟨g,at_,isCie⟩ := kept.locals id (List.mem_of_getElem? found)
      cases before with
      | none =>
        have : p.frags.val = [] := once
        rw [this] at at_
        cases at_
      | some k =>
        obtain ⟨zero,c,rest,old,head,fdes⟩ := once
        refine ih kept' ⟨zero,c,_,by rw [frags,old]; rfl,head,fun f hf => ?_⟩
        rcases List.mem_append.mp hf with hf | hf
        · exact fdes f hf
        · -- The section's CIE can only be the first record, because the others are FDEs.
          have same : id = k := by
            rw [old] at at_
            cases n : id.val with
            | zero => exact UScalar.eq_of_val_eq (n.trans zero.symm)
            | succ n' =>
              rw [n,List.getElem?_cons_succ] at at_
              obtain ⟨_,isFde⟩ := fdes g (List.mem_of_getElem? at_)
              obtain ⟨_,isCie⟩ := isCie
              rw [isFde] at isCie
              cases isCie
          subst same
          rw [List.mem_singleton.mp hf]
          exact ⟨_,rfl⟩

/-- **One CIE.** If the inputs share a CIE, then what `collect_serial` keeps is nothing, or that CIE and then only FDEs. -/
theorem once {sections : List (bald_input_types.InputSectionId × List Rec)} {q : Placed}
    (run : Sections none ⟨alloc.vec.Vec.new _,0#u64,0#usize,alloc.vec.Vec.new _⟩ sections q) :
    Kept q ∧ ∃ known, Once known q.frags.val := by
  have all : ∀ {known p sections q}, Sections known p sections q → Kept p → Once known p.frags.val →
      Kept q ∧ ∃ known, Once known q.frags.val := by
    intro known p sections q run
    induction run with
    | done => exact fun kept once => ⟨kept,_,once⟩
    | next records _ ih =>
      intro kept once
      obtain ⟨kept,once⟩ := records_once records ⟨kept.tight,kept.owners,fun _ h => by simp at h⟩ once
      exact ih kept once
  exact all run kept_empty rfl

#print axioms once
end FrameOnce
