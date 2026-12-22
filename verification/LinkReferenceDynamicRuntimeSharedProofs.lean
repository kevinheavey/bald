import LinkReferenceDynamicRuntimeShared
import LinkReferenceDynamicRuntimeImportProofs

/-! Public TLS in an independently linked DSO can name a definition
in the DSO itself. Both references still use the winning module in
their own search scope, including any earlier interposing provider. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Dynamic.Runtime (Config Call Record)
open Relr.Dynamic.Tls (Module Binding lookup Block)
open TlsUse (Use)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}
  {cfg : Config} {keys : List Variable} {u : Use} {a : ImportSite}

def Run.scopeOf (t : Run s v keys cfg) := scope s v t.own t.delta t.preload t.modules

theorem site (c : Sites s v ref) (h : u ∈ x.imports) :
    ∃ a, (u,a) ∈ c.named ∧ Named s v ref u a := by
  rw [← c.allNamed] at h
  obtain ⟨⟨_,p⟩,hit,rfl⟩ := List.mem_map.mp h
  exact ⟨p,hit,c.valid _ hit⟩

theorem installed (t : Schedule s) (calls : List Call) (h : Named s v ref u a) :
    if a.access.relaxed then
      ref = false ∧ TlsCompare.Rewrite u (t.mem calls) a.access.pc ∧
      a.access.model u = .ie ∧ ((s.obj.dir.ts.lookup 30).getD 0).testBit 4 = true
    else TlsCompare.original u (t.mem calls) a.access.pc := by
  obtain ⟨caller,inside,pc,strict,op,_,_,_,_,flags,_⟩ := h
  have loaded := encoding t calls caller inside pc op
  split at loaded <;> rename_i relax <;> simp only [relax,↓reduceIte]
  · have ie : a.access.model u = .ie := by simp [TlsCompare.Access.model,relax]
    exact ⟨by cases ref <;> simp_all only,
      loaded,ie,flags ie⟩
  · exact loaded

theorem service (t : Schedule s) (calls : List Call) (bias : Nat)
    (h : Named s v ref u a) (gd : a.access.model u = .gd) :
    let z := a.access
    Imported s.obj z.helper TlsUse.service ∧
    follow (t.mem calls) bias (z.pc+8) (TlsUse.viaGot u.callKind) = bias+z.cell ∧
    (Record.mk z.cell 7 z.helper 0 true ∈ s.rows ∨ Record.mk z.cell 6 z.helper 0 false ∈ s.rows) := by
  obtain ⟨imp,ok⟩ := h.2.2.2.2.2.2.2.2.2.2 gd
  exact ⟨imp,branch t calls bias ok⟩

theorem delivered (t : Run s v keys cfg) (h : Named s v ref u a) {w : Binding}
    (win : lookup t.scopeOf u.slot.name = some w)
    (calls : List Call) (bias tp : Nat) (bs : List Block) :
    a.access.execute u (t.mem calls) bias bs tp cfg.descriptor =
      TlsUse.address (a.access.model u) bs tp cfg.descriptor w := by
  obtain ⟨_,_,_,_,_,code,target,⟨d,found,name,pos,_,_,info,vis,_⟩,rows,_⟩ := h
  have symbol : s.obj.raw[a.access.sym]? =
      some ⟨u.slot.name,0x16,0,d.shndx,d.value⟩ := by
    rw [← name,← info,← vis]
    exact found
  dsimp only [TlsCompare.Access.execute]
  rw [relative t.toSchedule calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) target,
    Nat.add_sub_cancel_left]
  exact TlsUse.Runtime.wordsAt t.compiled t.safe (initial s.obj) calls (by omega) symbol rows
    t.bound.2 win bs tp

theorem observe (t : Run s v keys cfg) (h : Named s v ref u a) {k : Variable}
    (name : k.name = u.slot.name) (win : k.Won t.scopeOf) :
    ObservedAt t.toSchedule t.scopeOf cfg a u k := by
  apply observeAt t.toSchedule h.1 win t.ordered.2.2.2.2.2.2.2.2.1
  rw [name]
  exact delivered t h

theorem sameNamed (p : Comparison x b) (h : u ∈ x.imports) :
    ∃ k ∈ p.keys, k.name = u.slot.name ∧
    ∃ l r, (u,l) ∈ p.first.named ∧ (u,r) ∈ p.second.named ∧
      ∀ {ca cb : Config} (ta : Run p.left p.block.value p.keys ca)
        (tb : Run p.right p.block.value p.keys cb),
        ObservedAt ta.toSchedule ta.scopeOf ca l u k ∧
        ObservedAt tb.toSchedule tb.scopeOf cb r u k := by
  have member : u.slot.name ∈ p.keys.map (·.name) := by
    rw [p.named,TlsUse.names,List.mem_eraseDups]
    exact List.mem_map_of_mem h
  obtain ⟨k,hk,name⟩ := List.mem_map.mp member
  obtain ⟨l,hl,vl⟩ := site p.first h
  obtain ⟨r,hr,vr⟩ := site p.second h
  refine ⟨k,hk,name,l,r,hl,hr,?_⟩
  intro ca cb ta tb
  exact ⟨observe ta vl name (ta.ordered.2.2.2.2.2.2.2.2.2 k hk),
    observe tb vr name (tb.ordered.2.2.2.2.2.2.2.2.2 k hk)⟩

end LinkReference.Dynamic.RuntimeCompare.Shared
