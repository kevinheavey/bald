import LinkReferenceDynamicTls

namespace LinkReference.Dynamic.Tls
open Relr.Elf Relr.Dynamic.Tls

variable {j : Job} {b : ByteArray}

theorem linked (ok : link j = .ok b) :
    (plan j).Present b ∧ ∃ c, audit j b = .ok c ∧
      provider b 1 (delta j) = .ok c.mod := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Relr.Dynamic.Dir.bound ok
    cases ok
    exact ⟨built made,c,read,c.decoded⟩
  · contradiction

/-- Read the module-relative value from the dynamic symbol table,
in the order independently checked by the provider's hash reader. -/
theorem exported (c : Certificate j b) {i : Nat} {s : Objects.Symbol}
    (row : j.exports[i]? = some s) (tls : s.kind = 6) (leaf : j.imports = []) :
    let m := (plan j).spots
    let label := ((j.pieces.find? (·.sec.index == s.sect)).map Piece.label).getD ""
    c.mod.defs[i]? = some ⟨s.name,s.info,0,index m label,
      addr m label - c.mod.segment.vaddr + s.value⟩ := by
  simp [c.published.2.1,expected,symbols,leaf,row,definition,tls,c.covered.1]

/-- The decoded template agrees with each input byte, even where
the file contains dynamic tags at the virtual location of .tbss. -/
theorem template_bytes (c : Certificate j b) {p : Piece} (hp : p ∈ j.pieces)
    {i : Nat} (hi : i < p.sec.size) :
    let base := addr (plan j).spots p.label
    let h := c.mod.segment
    (template b h)[base-h.vaddr+i]? =
      if p.sec.kind = 8 then some 0 else p.content[i]? := by
  obtain ⟨s,hs,pos,_,lo,top,span⟩ := c.covered.2 p hp
  dsimp only
  rw [← pos,template_exact _ _ _ (by omega)]
  split at span
  · rename_i zeroFill
    rw [ite_eq_left zeroFill,ite_eq_right (by omega)]
  · rename_i data
    obtain ⟨line,disk,body,len⟩ := span
    rw [ite_eq_right data,ite_eq_left (by omega)]
    have lt : i < p.content.length := by omega
    have cell : Cell.mk (0+i) 1 p.content[i] ∈ s.chunk.body := by
      rw [body]
      exact List.mem_map.mpr ⟨(i,p.content[i]),List.mk_mem_indexed_iff_getElem?.mpr
        (List.getElem?_eq_getElem lt),rfl⟩
    have byte := field c.present hs cell
    rw [List.getElem?_eq_getElem lt,← Nat.add_assoc,← line]
    simpa [number,Relr.Store.read,Relr.value] using byte

end LinkReference.Dynamic.Tls
