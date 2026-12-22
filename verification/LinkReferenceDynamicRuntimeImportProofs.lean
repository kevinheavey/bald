import LinkReferenceDynamicRuntimeLoad
import LinkReferenceDynamicRuntimeTlsProofs
import LinkReferenceDynamicTlsCompareProofs

/-! Follow the versioned GD branch and the concrete loaded bytes of
each TLS slot. The two loaders can assign distinct module numbers, TP
distances, load biases and descriptor resolvers to the same provider. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Dynamic.Runtime (Config Call Record)
open Relr.Dynamic.Tls (Module Binding lookup Block initialMemory)
open Relr.Store (File)
open TlsUse (Use)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}
  {c : Locals s v ref} {ms : List Module} {cfg : Config} {keys : List Variable}
  {u : Use} {a : ImportSite} {k : Variable}

theorem site (i : Imports c) (h : u ∈ x.imports) :
    ∃ a, (u,a) ∈ i.hits ∧ a.Valid s ref u := by
  rw [← i.allSites] at h
  obtain ⟨⟨_,a⟩,hit,rfl⟩ := List.mem_map.mp h
  exact ⟨a,hit,i.valid _ hit⟩

/-- Loading can change the slots and the call destinations. The bytes
that select the model and the operand keep their checked encoding. -/
theorem encoding (t : Schedule s) (calls : List Call)
    (caller : Caller s ref a.caller) (inside : Footprint a.caller.label u)
    (pc : a.access.pc = a.caller.pc u.field)
    (op : if a.access.relaxed then TlsCompare.Rewrite u (initial s.obj) a.access.pc
      else TlsCompare.original u (initial s.obj) a.access.pc) :
    if a.access.relaxed then TlsCompare.Rewrite u (t.mem calls) a.access.pc
    else TlsCompare.original u (t.mem calls) a.access.pc := by
  obtain ⟨bounds,pre,post,width⟩ := inside
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at bounds
  unfold Position.pc at pc
  have stable := caller.1.2.2.2.1.2.2.2.2
  split at op <;> rename_i relax <;> simp only [relax,↓reduceIte]
  · rcases op with ⟨gd,seq⟩ | ⟨desc,mov,nop⟩
    · simp [Use.start,Use.stop,gd] at bounds width
      exact .inl ⟨gd,(preserved t calls stable (by omega) (by omega)).trans seq⟩
    · simp [Use.start,Use.stop,desc] at bounds width
      exact .inr ⟨desc,(preserved t calls stable (by omega) (by omega)).trans mov,
        (preserved t calls stable (by omega) (by omega)).trans nop⟩
  · exact ⟨(preserved t calls stable (by omega) (by omega)).trans op.1,
      (preserved t calls stable (by omega) (by omega)).trans op.2⟩

theorem installed (t : Schedule s) (calls : List Call) (h : a.Valid s ref u) :
    if a.access.relaxed then TlsCompare.Rewrite u (t.mem calls) a.access.pc
    else TlsCompare.original u (t.mem calls) a.access.pc :=
  encoding t calls h.1 h.2.1 h.2.2.1 h.2.2.2.1.1

theorem service (t : Schedule s) (calls : List Call) (bias : Nat)
    (h : a.Valid s ref u) (gd : a.access.model u = .gd) :
    let z := a.access
    Imported s.obj z.helper TlsUse.service ∧
    follow (t.mem calls) bias (z.pc+8) (TlsUse.viaGot u.callKind) = bias+z.cell ∧
    (Record.mk z.cell 7 z.helper 0 true ∈ s.rows ∨ Record.mk z.cell 6 z.helper 0 false ∈ s.rows) := by
  obtain ⟨imp,ok⟩ := h.2.2.2.2.2 gd
  exact ⟨imp,branch t calls bias ok⟩

theorem delivered (t : Run s v keys ms cfg) (h : a.Valid s ref u)
    (hk : k ∈ keys) (name : k.name = u.slot.name) {w : Binding}
    (win : lookup ms k.name = some w) (calls : List Call) (bias tp : Nat) (bs : List Block) :
    a.access.execute u (t.mem calls) bias bs tp cfg.descriptor =
      TlsUse.address (a.access.model u) bs tp cfg.descriptor w := by
  obtain ⟨_,_,_,⟨_,_,target,pos,imp,_,rows,_⟩,code,_⟩ := h
  have found : lookup (scope s v ms) u.slot.name = some w := by
    rw [← name,t.regular k hk,win]
  dsimp only [TlsCompare.Access.execute]
  rw [relative t.toSchedule calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) target,
    Nat.add_sub_cancel_left]
  exact TlsUse.Runtime.wordsAt t.compiled t.safe (initial s.obj) calls pos imp rows t.bound.2 found bs tp

def Variable.init (k : Variable) := k.data ++ List.replicate (k.blockSize-k.data.length) 0

def ObservedAt (t : Schedule s) (ms : List Module) (cfg : Config)
    (a : ImportSite) (u : Use) (k : Variable) :=
  ∃ m ∈ ms, m.name = k.owner ∧ m.align = k.align ∧ (describe m k.name).toOption = some k ∧
    lookup ms k.name = some ⟨k.name,m.id,m.delta,k.offset⟩ ∧
    ∀ (calls : List Call) (bias tp : Nat) (bs : List Block),
      Relr.Dynamic.Tls.layout bs → m.block tp ∈ bs →
      let p := (m.block tp).base + k.offset
      Body x a.caller (t.mem calls) ∧
      a.access.execute u (t.mem calls) bias bs tp cfg.descriptor = some p ∧
      ∀ i, i < k.size → Libc.Isolated bs (m.block tp) (p+i) ∧
        ∀ f : File, k.init[k.offset+i]? = some (initialMemory f bs (p+i))

theorem observeAt (t : Schedule s) (h : Caller s ref a.caller) (won : k.Won ms)
    (sizes : ∀ m ∈ ms, m.segment.memsz < 2^64)
    (reach : ∀ {w : Binding}, lookup ms k.name = some w →
      ∀ (calls : List Call) (bias tp : Nat) (bs : List Block),
        a.access.execute u (t.mem calls) bias bs tp cfg.descriptor =
          TlsUse.address (a.access.model u) bs tp cfg.descriptor w) :
    ObservedAt t ms cfg a u k := by
  obtain ⟨m,hm,owner,desc,align,size,len,data,fit,positive,inside,win,_⟩ := won
  have small := sizes m hm
  refine ⟨m,hm,owner,align,desc,win,?_⟩
  intro calls bias tp bs ok live p
  have init : (m.block tp).init = k.init := by
    dsimp only [Module.block,Relr.Dynamic.Tls.template,Variable.init]
    rw [data,size,len]
  have n : (m.block tp).init.length = k.blockSize := by
    rw [init,Variable.init,List.length_append,List.length_replicate]
    omega
  have eq := reach win calls bias tp bs
  have addr := TlsCompare.placement (w := ⟨k.name,m.id,m.delta,k.offset⟩)
    ok live rfl rfl (v := k.offset) rfl (by omega) (by omega)
  refine ⟨body t calls h,eq.trans (addr _ _),?_⟩
  intro i lt
  have bound : k.offset+i < (m.block tp).init.length := by omega
  unfold p
  rw [Nat.add_assoc]
  refine ⟨Libc.isolated_at ok live bound,?_⟩
  intro f
  rw [← init,← Relr.Dynamic.Tls.initialized ok live f]
  simp [Relr.Store.read,bound]

abbrev Observed (t : Run s v keys ms cfg) := ObservedAt t.toSchedule ms cfg

theorem observe (t : Run s v keys ms cfg) (h : a.Valid s ref u)
    (hk : k ∈ keys) (name : k.name = u.slot.name) : Observed t a u k :=
  observeAt t.toSchedule h.1 (t.modules.2.2.2 k hk)
    (fun m hm => (t.modules.2.2.1 m hm).2.1) (delivered t h hk name)

theorem sameImport (p : Comparison x b) (h : u ∈ x.imports) :
    ∃ k ∈ p.keys, k.name = u.slot.name ∧
    ∃ l r, (u,l) ∈ p.firstImports.hits ∧ (u,r) ∈ p.secondImports.hits ∧
      ∀ {ca cb : Config} {ma mb : List Module}
        (ta : Run p.left p.block.value p.keys ma ca)
        (tb : Run p.right p.block.value p.keys mb cb),
        Observed ta l u k ∧ Observed tb r u k := by
  have member : u.slot.name ∈ p.keys.map (·.name) := by
    rw [p.named,TlsUse.names,List.mem_eraseDups]
    exact List.mem_map_of_mem h
  obtain ⟨k,hk,name⟩ := List.mem_map.mp member
  obtain ⟨l,hl,vl⟩ := site p.firstImports h
  obtain ⟨r,hr,vr⟩ := site p.secondImports h
  refine ⟨k,hk,name,l,r,hl,hr,?_⟩
  intro ca cb ma mb ta tb
  exact ⟨observe ta vl hk name,observe tb vr hk name⟩

end LinkReference.Dynamic.RuntimeCompare
