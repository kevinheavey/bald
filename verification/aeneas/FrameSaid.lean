import FrameKeys
import FrameTwins

/-! Bald merges two headers if their keys are equal. Then they are twins: the key has the bytes of the header, and for each relocation its place, type, target and addend. -/
open Aeneas Aeneas.Std Result
open SystemLink.Meaning (Case)
open bald_eh_frame (CieKey)
namespace FrameSaid

abbrev Target := bald_eh_frame.bald_got_key.GotTarget

/-- `k` is the key of the header `h` of input `i`. `Named i n t` says that symbol `n` of input `i` is the target `t`. -/
structure Says (cs : Case) (Named : Nat → Nat → Target → Prop) (k : CieKey) (i : Nat) (h : SystemLink.Frames.Record) : Prop where
  size : k.bytes.val.length = h.size
  bytes : ∀ q (lt : q < k.bytes.val.length), Relr.Elf.bytes (cs.data i).data (h.start+q) = k.bytes.val[q].val
  relocs : List.Forall₂ (fun (x : SystemLink.Reloc) (y : Std.U64 × Target × Std.I64) => h.start ≤ x.offset ∧ x.code < 2^32 ∧ y.1.val = (x.offset-h.start)*2^32+x.code ∧
    Named i x.symbol y.2.1 ∧ y.2.2.val = x.addend) h.relocs.toList k.relocs.val

theorem forall_join {α β γ : Type} {R : α → γ → Prop} {R' : β → γ → Prop} {T : α → β → Prop} (join : ∀ a b c, R a c → R' b c → T a b) :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, List.Forall₂ R xs zs → List.Forall₂ R' ys zs → List.Forall₂ T xs ys
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons a p, .cons b q => .cons (join _ _ _ a b) (forall_join join p q)

/-- **Equal keys, equal headers**, if a target stands for one symbol of the claim. -/
theorem twins {cs : Case} {Named : Nat → Nat → Target → Prop}
    (one : ∀ i n j m t, Named i n t → Named j m t → cs.link.key cs.program.atoms[i]!.file n = cs.link.key cs.program.atoms[j]!.file m) :
    ∀ k i h j t, Says cs Named k i h → Says cs Named k j t → FrameTwins.Twin cs i h j t := by
  intro k i h j t a b
  refine ⟨a.size.symm.trans b.size,fun q lt => (a.bytes q (by rw [a.size]; exact lt)).trans (b.bytes q (by rw [a.size]; exact lt)).symm,?_,fun x m => ?_⟩
  · refine forall_join (fun x y z p q => ?_) a.relocs b.relocs
    obtain ⟨_,s,u,n,v⟩ := p
    obtain ⟨_,s',u',n',v'⟩ := q
    exact ⟨by omega,by omega,v.symm.trans v',one _ _ _ _ _ n n'⟩
  · obtain ⟨n,lt,rfl⟩ := List.mem_iff_getElem.mp (Array.mem_def.mp m)
    exact ((List.forall₂_iff_get.mp a.relocs).2 n lt (a.relocs.length_eq ▸ lt)).1

section
open bald_eh_frame
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol `n` of input `i`, as Bald's collector resolves it. `src` has the sections as the collector sees them. -/
def Named (src : Nat → Source (σ := σ)) (i n : Nat) (t : Target) : Prop :=
  ∃ u : Std.U32, u.val = n ∧ resolve_target (src i).file (src i).obj (src i).resolution u = ok (.Ok t)

/-- **The collector's key says what the header says.** -/
theorem keyed {cs : Case} {src : Nat → Source (σ := σ)} {i : Nat} {h : SystemLink.Frames.Record} {rs : List bald_elf_abi.Rela} {k : CieKey}
    (keys : FrameKeys.Keys (src i) h.start (h.start+h.size) rs k) (room : h.start+h.size ≤ (src i).data.val.length)
    (bytes : ∀ q (lt : q < (src i).data.val.length), Relr.Elf.bytes (cs.data i).data q = (src i).data.val[q].val)
    (same : List.Forall₂ (fun (x : SystemLink.Reloc) (r : bald_elf_abi.Rela) => h.start ≤ x.offset ∧ x.offset = r.r_offset.val ∧ x.symbol = r.r_info.val/2^32 ∧
      x.code = r.r_info.val%2^32 ∧ x.addend = r.r_addend.val) h.relocs.toList rs) : Says cs (Named src) k i h := by
  have is := keys.bytes
  have size : k.bytes.val.length = h.size := by rw [is,List.length_take,List.length_drop]; omega
  refine ⟨size,fun q lt => ?_,?_⟩
  · rw [bytes _ (by omega)]
    simp only [is,List.getElem_take,List.getElem_drop]
  · have loc := keys.relocs
    clear is size keys room bytes
    generalize k.relocs.val = ks at loc
    generalize h.relocs.toList = xs at same
    induction same generalizing ks with
    | nil => cases loc; exact .nil
    | cons one more ih =>
      cases loc with
      | cons a rest =>
        obtain ⟨low,o,s,c,v⟩ := one
        obtain ⟨p,⟨u,isU,run⟩,z⟩ := a
        exact .cons ⟨low,by omega,by rw [p,o,c],⟨u,isU.trans s.symm,run⟩,by rw [z,v]⟩ (ih _ rest)
end

#print axioms twins
#print axioms keyed
end FrameSaid
