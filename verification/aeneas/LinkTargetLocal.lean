import LinkReferenceLocal
import LinkTargetPhysical

/-! At a local use the RELA symbol number identifies the definition.
The only data that need to come from the binding environment are the
address array slot for an ordinary section. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkReference.Extracted Relr.Elf

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ordinary_of_bounds {s : Sym} (sect : s.shndx.val < 0xff00)
    (kind : (tag s).val ≤ 3) : Ordinary s := by
  refine ⟨?_,?_,?_⟩
  · intro h; rw [h] at sect; revert sect; decide
  · intro h; rw [h] at sect; revert sect; decide
  · intro h; rw [h] at kind; revert kind; decide

def HasBase (q : Query) (l : Layout) (file : Nat) (s : Sym) :=
  s.shndx.val ≠ shnAbs → ∃ base, q.bases.val[s.shndx.val]? = some (some base) ∧
    base.val = (atId l (s.shndx.val + LinkIndex.stride * file)).address

theorem local_bytes {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat}
    (ok : prepare r = .ok j) (file : Implements j l out) (host : InMemory r) (direct : Direct r)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (internal : external k = false) :
    ∃ ms p idx b f sec pos s spelling, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Rela b f sec pos ∧
      Reads b f (number b (pos+12) 4) s spelling ∧
      k = localKey idx (number b (pos+12) 4) ∧ a.owner = p.block.id ∧
      a.addend = signed64 (number b (pos+16) 8) ∧
      ∀ (bindings : Query) (u : Use), let q := { bindings with key := spelling }
        HasBase q l idx s → 4 ≤ a.kind.form.width → u.operand = operand l p.size a → u.context.pie = false →
        (u.kind = .size32 → u.context.lld = false) → u.buffer.val.length + 8 ≤ Std.Usize.max →
        Stores out l a q s u := by
  obtain ⟨ms,p,idx,b,f,sec,pos,sym,archive,mem,src,table,real,row,
    loc,kind,owner,add,nm,win,placed⟩ := local_origin ok file live named internal
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨s,spelling,read,same⟩ := read_row size table row
  obtain ⟨part,m,id,agree⟩ := image_agrees file (supported ok) a k live named
  have eq := part_unique ok m mem (id.trans owner)
  subst part
  rw [win] at agree
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,src,real,read,nm,owner,add,?_⟩
  intro bindings u q bases sizeOk args fixed mode small
  refine agree q s u ?_ sizeOk args fixed mode small
  rcases placed with ⟨abs,target⟩ | ⟨_,lim,range⟩
  · have sh : s.shndx = 65521#u32 := UScalar.eq_of_val_eq (same.sect.absolute abs)
    exact .absolute _ sh (same.value.trans target.symm) same.size
  · have small := Nat.lt_trans lim
      (direct ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩) f src.2.1)
    have eq := same.sect.direct small
    have sh := eq.trans_lt small
    have plain := ordinary_of_bounds sh (same.header.2.1.trans_le kind)
    have bind : bindOf s = 0#u8 := UScalar.eq_of_val_eq (same.header.1.trans loc)
    obtain ⟨base,atPos,addr⟩ := bases (by unfold shnAbs; omega)
    rw [eq] at addr
    exact .sectionBase _ plain (.inl bind) base atPos addr same.value (by omega) same.size

end LinkReference.Binding
