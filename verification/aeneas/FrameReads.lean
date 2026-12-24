import FrameParsed
import LinkReferenceUnwind

/-! The FDEs that the walk finds in a section are the records that the reference reads from it. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference Relr.Elf Relr.Elf.Objects
namespace FrameReads

/-- The walk's FDE `i` is the reference's record `r` of file `idx`: it has the same bytes, and stays if the link keeps `r.code`. -/
structure Same (b : ByteArray) (s : Section) (idx : Nat) (dropped : Nat → Bool) (i : FrameParse.Item) (r : Frames.Record) : Prop where
  stays : ∃ sect, r.code = sect + LinkIndex.stride*idx ∧ i.stays = !dropped sect
  size : i.stop.val = i.start.val + 16 + r.instructions.length
  inside : i.stop.val ≤ s.size
  length : number b (s.start+i.start.val+12) 4 = r.len
  body : Relr.Store.read (bytes b) (s.start+i.start.val+16) r.instructions.length = r.instructions

private theorem both {α β : Type} {x : ResultOf α} {k : α → ResultOf β} {y : β} (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

private theorem needs {c : Bool} {m : String} {u : Unit} (h : need c m = .ok u) : c = true := by
  cases c with
  | false => cases h
  | true => rfl

theorem rows {b : ByteArray} {f : FileInfo} {s : Section} {idx : Nat} {dropped : Nat → Bool} :
    ∀ {ps : List Nat} {off : Nat} {is : List FrameParse.Item} {rs : List Frames.Record}, Cfi.records b f s off ps = true →
      FrameParsed.Told b f s dropped off ps is →
      (ps.mapM fun pos => (do
        let off := number b pos 8 - 8
        let some sym := f.symbols[number b (pos+12) 4]? | throw "missing frame target"
        let n := Cfi.stop b s off - (off+16)
        return ⟨sym.sect + LinkIndex.stride * idx,number b (pos+16) 8,number b (s.start+off+12) 4,
          Relr.Store.read (bytes b) (s.start+off+16) n⟩ : ResultOf Frames.Record)) = .ok rs →
      List.Forall₂ (Same b s idx dropped) is rs
  | [], _, _, _, _, told, read => by
    cases told
    simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at read
    subst read; exact .nil
  | p :: ps, off, is, rs, valid, told, read => by
    obtain ⟨i,is,rfl,start,stop,⟨sym,row,stays⟩,told⟩ := told
    rw [Cfi.records,Bool.and_eq_true] at valid
    obtain ⟨first,valid⟩ := valid
    simp only [Cfi.record,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at first
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨long_,upto⟩,_⟩,_⟩,_⟩,_⟩,place⟩,_⟩,_⟩ := first
    have back : number b p 8 - 8 = off := by omega
    rw [List.mapM_cons] at read
    obtain ⟨r,one,read⟩ := both read
    obtain ⟨rest,more,read⟩ := both read
    simp only [pure,Except.pure,Except.ok.injEq] at read
    subst read
    simp only [back,row,pure,Except.pure,Except.ok.injEq] at one
    subst one
    have len : ∀ a k, (Relr.Store.read (bytes b) a k).length = k := by intro a k; simp [Relr.Store.read]
    refine .cons ⟨⟨_,rfl,stays⟩,?_,by rw [stop]; exact upto,by simp only [start],?_⟩ (rows valid told more)
    · simp only [len]; omega
    · simp only [len,start]

/-- **The FDEs of an accepted section are the reference's records**, one for one and in order. -/
theorem reads {files : List ByteArray} {p : Part} {rs : List Frames.Record} (ok : Frames.read files p = .ok rs) :
    ∃ b f s, files[p.block.id/LinkIndex.stride]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
      f.sections[p.block.id%LinkIndex.stride]? = some s ∧ Cfi.valid b f s (rowOffsets f s) = true ∧
      ∀ dropped is, FrameParsed.Told b f s dropped 24 (rowOffsets f s) is →
        List.Forall₂ (Same b s (p.block.id/LinkIndex.stride) dropped) is rs := by
  unfold Frames.read at ok
  obtain ⟨_,_,ok⟩ := both ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i b file
  obtain ⟨f,info,ok⟩ := both ok
  split at ok
  case h_2 => cases ok
  rename_i s section_
  obtain ⟨_,valid,ok⟩ := both ok
  have valid := needs valid
  refine ⟨b,f,s,file,info,section_,valid,fun dropped is told => ?_⟩
  simp only [Cfi.valid,Bool.and_eq_true] at valid
  exact rows valid.2 told ok

/-- The walk over the section `p` gave the FDEs `is`, where the link keeps the code sections of `kept`. -/
def Walked (files : List ByteArray) (kept : Nat → Bool) (p : Part) (is : List FrameParse.Item) : Prop :=
  ∀ b f s, files[p.block.id/LinkIndex.stride]? = some b → readInfoAs 8 1 b = .ok f →
    f.sections[p.block.id%LinkIndex.stride]? = some s →
    FrameParsed.Told b f s (fun sect => !kept (sect+LinkIndex.stride*(p.block.id/LinkIndex.stride))) 24 (rowOffsets f s) is

/-- The FDE `x.2` of the section `x.1` is the record `r`. -/
def Shows (files : List ByteArray) (x : Part × FrameParse.Item) (r : Frames.Record) : Prop :=
  ∃ b f s, files[x.1.block.id/LinkIndex.stride]? = some b ∧ readInfoAs 8 1 b = .ok f ∧
    f.sections[x.1.block.id%LinkIndex.stride]? = some s ∧ x.2.stop.val = x.2.start.val + 16 + r.instructions.length ∧ x.2.stop.val ≤ s.size ∧
    number b (s.start+x.2.start.val+12) 4 = r.len ∧
    Relr.Store.read (bytes b) (s.start+x.2.start.val+16) r.instructions.length = r.instructions

/-- The FDEs that stay, with their sections. -/
def live (p : Part) (is : List FrameParse.Item) : List (Part × FrameParse.Item) := (is.filter (·.stays)).map (p,·)

theorem part_live {files : List ByteArray} {kept : Nat → Bool} {p : Part} {is : List FrameParse.Item} {rs : List Frames.Record}
    (ok : Frames.read files p = .ok rs) (walked : Walked files kept p is) :
    List.Forall₂ (Shows files) (live p is) (rs.filter fun r => kept r.code) := by
  obtain ⟨b,f,s,file,info,section_,_,same⟩ := reads ok
  have all := same _ is (walked b f s file info section_)
  clear walked same ok
  induction all with
  | nil => exact .nil
  | @cons i r is rs one _ ih =>
    obtain ⟨⟨sect,code,stays⟩,size,inside,length,body⟩ := one
    rw [Bool.not_not,← code] at stays
    unfold live at ih ⊢
    cases k : kept r.code with
    | true => simpa [stays,k] using ⟨⟨b,f,s,file,info,section_,size,inside,length,body⟩,by simpa using ih⟩
    | false => simpa [stays,k] using ih

/-- **Of all sections together, the FDEs that stay are the reference's records whose code the link keeps**, in the same order. -/
theorem link_live {files : List ByteArray} {kept : Nat → Bool} : ∀ {ps : List Part} {rss : List (List Frames.Record)}
    {iss : List (List FrameParse.Item)}, ps.mapM (Frames.read files) = .ok rss → List.Forall₂ (Walked files kept) ps iss →
    List.Forall₂ (Shows files) ((ps.zip iss).flatMap fun x => live x.1 x.2) (rss.flatten.filter fun r => kept r.code)
  | [], _, _, read, .nil => by
    simp only [List.mapM_nil,pure,Except.pure,Except.ok.injEq] at read
    subst read; exact .nil
  | p :: ps, _, _, read, .cons one more => by
    rw [List.mapM_cons] at read
    obtain ⟨rs,first,read⟩ := both read
    obtain ⟨rss,rest,read⟩ := both read
    simp only [pure,Except.pure,Except.ok.injEq] at read
    subst read
    simp only [List.zip_cons_cons,List.flatMap_cons,List.flatten_cons,List.filter_append]
    exact List.rel_append (part_live first one) (link_live rest more)

#print axioms reads
#print axioms link_live
end FrameReads
