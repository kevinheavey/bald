import LinkReferenceExports
import LinkTargetLocal

/-! Read the input symbol and the selected global from their respective
ELF tables. Pin and lookup premises refer to the generated output read.
They need no independent numeric address, size or name assumptions. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkReference.Extracted Relr.Elf

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The retained image lookup gives this symbol, or a changed definition
has been pinned to the same location with the same size. -/
inductive Current (q : Query) (g : Sym) : Prop
  | retained (own : q.changed.named q.context.changed q.key = ok none)
      (image : q.globals.named q.context.globals q.key = ok (some g)) (within : Within q)
  | changed (p : Pinned) (own : q.changed.named q.context.changed q.key = ok (some p))
      (prior : Option Sym) (image : q.globals.named q.context.globals q.key = ok prior)
      (addr : p.address = g.value) (size : p.size = g.size)

def Matches (q : Query) (s g : Sym) : Prop :=
  if s.shndx = 65521#u32 then s.value = g.value ∧ s.size = g.size
  else q.imports.preemptible q.context.imports q.key = ok none ∧ Current q g

theorem from_image {s g : Sym} {q : Query} {spelling : Bytes} {sym row : Objects.Symbol}
    {d : Defn} {l : Layout} (input : SameSymbol s spelling sym)
    (global : sym.binding ≠ 0) (regular : AllowedType sym 2)
    (sect : sym.sect = shnAbs ∨ sym.sect = shnCommon ∨ sym.sect < 0xff00)
    (image : SameSymbol g spelling row) (kind : row.kind ≤ 2)
    (addr : row.value = target l d) (size : row.size = d.size)
    (storage : s.shndx ≠ 65522#u32) (match' : Matches q s g) : Source q s l (some d) := by
  have address := image.value.trans addr
  have length := image.size.trans size
  unfold Matches at match'
  split at match'
  · rename_i sh
    exact .absolute _ sh ((congrArg UScalar.val match'.1).trans address)
      ((congrArg UScalar.val match'.2).trans length)
  rename_i normal
  have tagged := sect.resolve_left (fun abs => normal (UScalar.eq_of_val_eq (input.sect.trans abs)))
  have limit := tagged.resolve_left (fun com => storage (UScalar.eq_of_val_eq (input.sect.trans com)))
  have ty := input.header.2.1.trans_le (regular.ordinary
    (fun com => storage (UScalar.eq_of_val_eq (input.sect.trans com))))
  have external' : External s := by
    refine ⟨ordinary_of_bounds (input.sect.trans_lt limit) (by omega),?_,?_⟩
    · intro zero
      exact global (input.header.1.symm.trans (congrArg UScalar.val zero))
    · intro h; rw [h] at ty; revert ty; decide
  obtain ⟨preempt,current⟩ := match'
  cases current with
  | retained own found within =>
    have plain : tag g ≠ 10#u8 := by
      have tag' := image.header.2.1.trans_le kind
      intro h; rw [h] at tag'; revert tag'; decide
    exact .retained _ external' preempt own _ found within plain address length
  | changed p own old found placed extent =>
    exact .changed _ external' preempt p own old found ((congrArg UScalar.val placed).trans address)
      ((congrArg UScalar.val extent).trans length)

/-- The same generated key indexes both ELF string tables. Read the
winner from the global portion of the linked image's own symbol table. -/
theorem global_bytes {r : Request} {j : Job} {out : ByteArray} {a : Site} {k : Nat} {d : Defn}
    (ok : prepare r = .ok j) (file : Executable j out) (host : InMemory r)
    (fits : out.size ≤ Std.Usize.max)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (ext : external k) (win : lookup j.source.input k = some d) :
    ∃ ms p idx b f sec pos s spelling i g, let t := outputTables j
      r.members = .ok ms ∧ p ∈ j.parts ∧ Origin (r.regular ++ ms) p idx b f sec ∧
      Rela b f sec pos ∧ Reads b f (number b (pos+12) 4) s spelling ∧
      k = key (spelling.val.map UScalar.val) ∧ a.owner = p.block.id ∧
      a.addend = signed64 (number b (pos+16) 8) ∧
      t.firstGlobal ≤ i ∧ Reads out t.decoded i g spelling ∧
      g.value.val = target (layout j) d ∧ g.size.val = d.size ∧
      ∀ (bindings : Query) (u : Use), let q := { bindings with key := spelling }
        s.shndx ≠ 65522#u32 → Matches q s g → u.operand = operand (layout j) p.size a → u.context.pie = false →
        (u.kind = .size32 → u.context.lld = false) → u.buffer.val.length + 8 ≤ Std.Usize.max →
        Stores out (layout j) a q s u := by
  obtain ⟨ms,p,idx,b,f,sec,pos,sym,i,row,archive,mem,src,table,real,slot,
    bind,ty,sect,owner,add,nm,atRow,first,spelled,_,kind,addr,size⟩ :=
    external_origin ok file live named ext win
  have space := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨s,spelling,read,same⟩ := read_row space table slot
  obtain ⟨g,word,lookup',image⟩ := read_row fits (tables (readback ok file)) atRow
  have eq : spelling = word := by
    rw [Slice.eq_iff]
    exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h))
      (same.spelling.trans (spelled.trans image.spelling.symm))
  subst word
  obtain ⟨part,m,id,agree⟩ := image_agrees (implements file (supported ok)) (supported ok) a k live named
  have eq := part_unique ok m mem (id.trans owner)
  subst part
  rw [win] at agree
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,i,g,archive,mem,src,real,read,
    by rw [same.spelling,nm],owner,add,first,lookup',image.value.trans addr,image.size.trans size,?_⟩
  intro bindings u q storage match' args fixed mode small
  exact agree q s u (from_image same bind ty sect image kind addr size storage match') args fixed mode small

end LinkReference.Binding
