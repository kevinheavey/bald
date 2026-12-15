import DynPlaceLoad
import DynPltX86Image
import DynTlsLayout

/-! Derive the ranges used by the TLS and PLT proofs from section placement. -/
namespace Relr.Dynamic.Place

def loadBytes (l : Load) (align : Nat) :=
  serialize 4 false [1,l.flags] ++ serialize 8 false [l.f,l.v,l.p,l.bytes,l.mem,align]

theorem load_fields {page : Nat} {g : Group} {l : Load} (ok : Sound page g l)
    (word : l.flags < 2^32) (align : Nat) (fits : align < bound) :
    let bytes := loadBytes l align
    bytes.length = 56 ∧ readWords 4 false 2 (bytes.take 8) = [1,l.flags] ∧
    readWords 8 false 6 (bytes.drop 8) = [l.f,l.v,l.p,l.bytes,l.mem,align] := by
  obtain ⟨_,_,v,p,f,_⟩ := ok
  have limit : bound = 256^8 := by decide
  refine ⟨rfl,?_,?_⟩
  · exact readSerialized 4 false [1,l.flags] (by
      intro x hx; simp at hx; omega)
  · exact readSerialized 8 false [l.f,l.v,l.p,l.bytes,l.mem,align] (by
      intro x hx; simp at hx; omega)

def view (p : Input × Row) : TlsLayout.Mir.Section :=
  ⟨p.1.flags,p.2.v,p.2.lma,p.2.f,p.1.size,p.1.align,p.1.nobits,true⟩

def tlsView (g : Group) (l : Load) := (g.sections.zip l.rows).map view

open TlsLayout

theorem tls_map {page : Nat} {g : Group} {l : Load} (ok : Sound page g l)
    {s : TlsLayout.Mir.Section} (mem : s ∈ tlsView g l) (data : s.nobits = false) :
    s.offset+l.v = s.addr+l.f ∧ s.lma+l.v = l.p+s.addr := by
  obtain ⟨⟨x,r⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,vm,fm⟩ := ok.2.2.2.2.2.2 _ hit
  have clear : x.nobits = false := data
  have no : x.tb = false := by simp [Input.tb,Mir.tbss,clear]
  exact ⟨(fm clear).2.1,(vm no).2.1⟩

/-- No file correspondence is assumed. Recover it from the same LOAD's
mapped first initialized TLS row and every other initialized TLS row. -/
theorem tls_bytes {page : Nat} {g : Group} {l : Load} (ok : Sound page g l)
    {lld : Bool} {h : TlsLayout.Mir.Header}
    (layout : TlsLayout.Mir.layout lld (tlsView g l) = some h)
    (first : ∀ z ∈ (tlsView g l).filter (TlsLayout.Mir.chosen lld),
      z.addr = h.vaddr → z.nobits = false)
    {s : TlsLayout.Mir.Section} (mem : s ∈ tlsView g l) (yes : eligible lld s)
    (data : s.nobits = false) (file : ByteArray) (m : Store.File)
    (bias i : Nat) (hi : i < s.size) :
    let j := s.addr-h.vaddr+i
    s.lma = h.paddr + (s.addr-h.vaddr) ∧ j < h.filesz ∧
      (Tls.template file (segment h))[j]? = some (Elf.bytes file (s.offset+i)) ∧
      (Runtime.postTemplate m bias (segment h))[j]? = some (m (bias+s.addr+i)) := by
  obtain ⟨a,all,eq,_⟩ := envelope layout
  obtain ⟨pre,z,post,split,addr,lma,off,_⟩ := all.first
  have hz : z ∈ (tlsView g l).filter (TlsLayout.Mir.chosen lld) := by simp [split]
  have initial : z.addr = h.vaddr := by rw [eq]; exact addr
  have initialP : z.lma = h.paddr := by rw [eq]; exact lma
  have initialF : z.offset = h.offset := by rw [eq]; exact off
  have ref := tls_map ok (List.mem_filter.mp hz).1 (first z hz initial)
  have cur := tls_map ok mem data
  have low := (ranges layout mem yes).1
  exact ⟨by omega,initialized layout mem yes data (by omega) file m bias i hi⟩

structure Span (l : Load) (base bytes : Nat) : Prop where
  lower : l.v ≤ base
  upper : base + bytes ≤ l.v + l.mem

theorem section_span {page : Nat} {g : Group} {l : Load} {x : Input} {r : Row}
    (ok : Sound page g l) (mem : (x,r) ∈ g.sections.zip l.rows)
    (keep : x.removed = false) (code : x.nobits = false) : Span l r.v x.size := by
  have no : x.tb = false := by simp [Input.tb,Mir.tbss,code]
  have v := (ok.2.2.2.2.2.2 _ mem).2.1 no
  exact ⟨v.1,(v.2.2 keep).1⟩

/-- LOADs in a common 2 GiB image suffice for all the x86-64 PLT
signed displacements. Use LOAD order to exclude overlap. -/
theorem plt_layout {page : Nat} {cur : Cursor} {gs : List Group} {ls : List Load}
    (ok : loads page cur gs = some ls) {code data : Load}
    (hc : code ∈ ls) (hd : data ∈ ls) (ne : code ≠ data)
    {n : Nat} {v : PltX86.Bases} {ibt : Bool}
    (cover : Span code v.plt (16+16*n)) (bind : ibt → Span code v.bound (16*n))
    (slots : Span data v.got (24+8*n))
    (window : ∀ l ∈ ls, l.v + l.mem < cur.v + 2^31) :
    PltX86.Layout v n ibt := by
  obtain ⟨pair,len,sound,lo⟩ := loads_sound ok
  have member : code ∈ (gs.zip ls).map Prod.snd := by
    rw [List.map_snd_zip _ _ (by omega)]; exact hc
  obtain ⟨⟨g,l⟩,m,eq⟩ := List.mem_map.mp member
  change l = code at eq
  subst l
  have width : code.v + code.mem < bound := (sound (g,code) m).2.2.1
  have disj : Load.apart code data ∨ Load.apart data code := by
    exact List.Pairwise.forall_of_forall_of_flip
      (R := fun x y => x ≠ y → Load.apart x y ∨ Load.apart y x)
      (fun _ _ h => False.elim (h rfl))
      (pair.imp fun h _ => Or.inl h) (pair.imp fun h _ => Or.inr h) hc hd ne
  have lowC := (lo _ hc).1
  have lowD := (lo _ hd).1
  have hiC := window _ hc
  have hiD := window _ hd
  obtain ⟨baseC,endC⟩ := cover
  obtain ⟨baseD,endD⟩ := slots
  unfold Load.apart at disj
  unfold bound at width
  refine ⟨?_,?_,by omega,by omega⟩
  · unfold PltX86.reachable; omega
  · intro yes
    obtain ⟨b,e⟩ := bind yes
    unfold PltX86.reachable
    omega

end Relr.Dynamic.Place
