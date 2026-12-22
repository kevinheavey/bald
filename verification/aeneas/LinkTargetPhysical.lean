import LinkTargetRow
import LinkTargetReserved
import LinkTargetRefines
import LinkReferenceWeak
import LinkReferenceAbsolute

/-! Instantiate the generated resolver with physical input rows. A
missing weak use needs only unsuccessful table lookups. A winning
absolute definition needs no lookup or supplied value at all. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkReference.Extracted Relr.Elf

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def InMemory (r : Request) :=
  ∀ ms, r.members = .ok ms → ∀ b ∈ r.regular ++ ms, b.size ≤ Std.Usize.max

/-- The replacement resolver's local lookup consumes the raw section
field directly. Fresh assignment follows the auxiliary index table. -/
def Direct (r : Request) :=
  ∀ ms, r.members = .ok ms → ∀ b ∈ r.regular ++ ms,
    ∀ f, Objects.readInfoAs 8 1 b = .ok f → f.sections.size < 0xff00

/-- A declaration can request tentative storage using STT_COMMON
even when its raw section field is processor-specific. -/
theorem SameSymbol.externalKind {s : Sym} {spelling : Bytes} {sym : Objects.Symbol}
    (same : SameSymbol s spelling sym) (allowed : AllowedType sym 2) :
    (tag s).val ≤ 2 ∨ (tag s).val = 5 := by
  rw [same.header.2.1]
  exact allowed.imp_right And.left

theorem absent_source {s : Sym} {q : Query} {sym : Objects.Symbol} (same : SameSymbol s q.key sym)
    (weak : sym.binding = 2) (undef : sym.sect = 0) (ordinary : sym.kind ≤ 2)
    (valid : LinkReserved.ordinary sym.name) (empty : Empty q) (l : Layout) :
    Source q s l none := by
  have sid : s.shndx = 0#u32 := UScalar.eq_of_val_eq (same.sect.zero.mpr undef)
  have bind : bindOf s = 2#u8 := UScalar.eq_of_val_eq (same.header.1.trans weak)
  have kind : (tag s).val ≤ 2 := same.header.2.1.trans_le ordinary
  have sym : External s := by
    refine ⟨⟨by rw [sid]; decide,by rw [sid]; decide,?_⟩,by rw [bind]; decide,?_⟩
    all_goals intro h; rw [h] at kind; revert kind; decide
  exact .missing sym empty bind sid (allowed (by rwa [same.spelling]))

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat}

/-- No hypothesis on the spelling, binding, address, size or kind
of the Rust input. Even the name passed to all four table lookups
comes from the generated readers. -/
theorem missing_bytes (ok : prepare r = .ok j) (file : Implements j l out) (host : InMemory r)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (missing : lookup j.source.input k = none) :
    ∃ ms p idx b f sec pos s spelling, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Rela b f sec pos ∧
      Reads b f (number b (pos+12) 4) s spelling ∧
      k = key (spelling.val.map UScalar.val) ∧ a.addend = signed64 (number b (pos+16) 8) ∧
      ∃ part ∈ j.parts, part.block.id = a.owner ∧
        ∀ (bindings : Query) (u : Use), let q := { bindings with key := spelling }
          Empty q → 4 ≤ a.kind.form.width → u.operand = operand l part.size a → u.context.pie = false →
          (u.kind = .size32 → u.context.lld = false) → u.buffer.val.length + 8 ≤ Std.Usize.max →
          q.run s = Result.ok (.Ok zero) ∧ Stores out l a q s u := by
  obtain ⟨_,_,⟨ms,p,idx,b,f,sec,pos,sym,archive,mem,src,real,atPos,row,
    weak,undef,ordinary,valid,nm,add⟩,_⟩ := missing_weak ok file live named missing
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨s,spelling,read,same⟩ := read_row size real row
  obtain ⟨part,m,id,agree⟩ := image_agrees file (supported ok) a k live named
  rw [missing] at agree
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,src,atPos,read,
    by rwa [same.spelling],add,part,m,id,?_⟩
  intro bindings u q empty sizeOk args fixed mode small
  have source := absent_source (q := q) same weak undef ordinary valid empty l
  refine ⟨?_,agree q s u source sizeOk args fixed mode small⟩
  cases source with
  | missing sym empty bind sh ok => exact weak_zero sym empty bind sh ok

theorem absolute_symbol (ok : prepare r = .ok j) (file : Implements j l out) (host : InMemory r)
    {c : Absolute} (mem : c ∈ j.absolute) :
    ∃ (ms : List ByteArray) (idx : Nat) (b : ByteArray) (f : Objects.FileInfo) (i : Nat)
      (s : Sym) (spelling : Bytes), r.members = .ok ms ∧ (r.regular ++ ms)[idx]? = some b ∧
      Objects.readInfoAs 8 1 b = .ok f ∧ f.symbols[i]? = some c.symbol ∧ Reads b f i s spelling ∧
      SameSymbol s spelling c.symbol ∧
      ∀ q : Query, Source q s l (lookup j.source.input c.defn.key) ∧
        q.run s = Result.ok (.Ok {defined s s.value s.size with absolute := true}) := by
  obtain ⟨⟨ms,archive,idx,b,f,i,slot,raw,row,abs,_,_⟩,chosen,address,size⟩ :=
    absolute_target ok file mem
  obtain ⟨s,spelling,read,same⟩ := read_row
    (host ms archive _ (List.mem_iff_getElem?.mpr ⟨idx,slot⟩)) (tables raw) row
  refine ⟨ms,idx,b,f,i,s,spelling,archive,slot,raw,row,read,same,?_⟩
  intro q
  rw [chosen]
  have sh : s.shndx = 65521#u32 := UScalar.eq_of_val_eq (same.sect.absolute abs)
  exact ⟨.absolute _ sh (same.value.trans address.symm) (same.size.trans size.symm),absolute sh⟩

end LinkReference.Binding
