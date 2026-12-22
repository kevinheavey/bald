import LinkReferenceDynamicTlsCompare
import LinkReferenceDynamicTlsRuntimeProofs

/-! Equality of TLS observations across linker layouts. Follow each
image's relocated displacement and independently installed words, even
when one linker has relaxed a GD or TLSDESC access to IE. -/
namespace LinkReference.Dynamic.TlsCompare
open Relr.Elf (peek)
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Record Config Call word)
open Relr.Dynamic.PltX86 (rip displacement)
open Relr.Dynamic.Tls (Block Binding lookup dtpoff)
open TlsUse (Use viaGot)

variable {x : TlsUse.Image} {b : ByteArray} {s : Scan x b} {cfg : Config} {helper : Nat}
  {u : Use} {a : Access}

theorem caller (s : Scan x b) (member : u ∈ x.sites) :
    ∃ a, (u,a) ∈ s.hits ∧ Caller x s.obj s.rows u a.pc = true ∧ a.Installed s.obj s.rows u := by
  rw [← s.checked.1] at member
  obtain ⟨⟨v,a⟩,hit,rfl⟩ := List.mem_map.mp member
  exact ⟨a,hit,s.checked.2 _ hit⟩

theorem preserved (t : Run s cfg helper) (history : List Call)
    {p n q k : Nat} (code : Code s.obj s.rows p n) (start : p ≤ q) (stop : q+k ≤ p+n) :
    read (t.mem history) q k = read (initial s.obj) q k := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  apply Relr.Dynamic.Runtime.preserved
  intro c hc
  have pair := List.mem_map_of_mem (f := fun d : Relr.Dynamic.Runtime.Cell => (d.site,d.size)) hc
  rw [t.widths] at pair
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp pair
  have away := code.2.2.2.2 r hr
  simp only [Prod.mk.injEq] at eq
  omega

/-- The original function determines the location of each field.
Across the full extent of that function, every other byte in loaded
memory matches the input, including the code around relaxed uses. -/
theorem loadedBody (t : Run s cfg helper) (hit : (u,a) ∈ s.hits) :
    ∃ text ∈ x.job.pieces, text.label = ".text" ∧ ∃ f ∈ x.job.exports, covers f u ∧
      ∃ i d, s.obj.raw[i]? = some d ∧ d.name = f.name ∧ d.info = 0x12 ∧
        s.obj.size i = f.size ∧ a.pc = d.value + (u.field-f.value) ∧
        Code s.obj s.rows d.value f.size ∧
        ∀ history, Body x text f d.value (t.mem history) := by
  have loc := (s.checked.2 _ hit).1
  simp only [Caller,Option.any_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at loc
  obtain ⟨text,found,f,hf,⟨_,covered⟩,⟨i,d⟩,row,fields,same⟩ := loc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨name,kind⟩,_⟩,_⟩,_⟩,size⟩,_⟩,pc⟩,code⟩ := fields
  have label := List.find?_some found
  dsimp only at code same
  exact ⟨text,List.mem_of_find?_eq_some found,eq_of_beq label,f,hf,covered,
    i,d,List.mk_mem_indexed_iff_getElem?.mp row,name,kind,size,pc,code,by
      intro history j hj
      have lt := List.mem_range.mp hj
      have eq := preserved t history code (q := d.value+j) (k := 1) (by omega) (by omega)
      simp only [Relr.Store.read,List.range_one,List.map_singleton,Nat.add_zero,List.singleton_inj] at eq
      rw [eq]
      exact same j hj⟩

private theorem target (t : Run s cfg helper) (history : List Call)
    {p n q dst : Nat} (code : Code s.obj s.rows p n) (start : p ≤ q) (stop : q+4 ≤ p+n)
    (h : Target s.obj q dst) (bias : Nat) :
    rip (bias+(q+4)) (peek 4 (t.mem history) q) = bias+dst := by
  have read := congrArg Relr.value (preserved t history code start stop)
  rw [show peek 4 (t.mem history) q = peek 4 (initial s.obj) q from read,h.2]
  exact displacement h.1 bias

theorem delivered (t : Run s cfg helper) (installed : a.Installed s.obj s.rows u)
    {w : Binding} (winner : lookup x.modules u.slot.name = some w)
    (history : List Call) (bias : Nat) (bs : List Block) (tp : Nat) :
    a.execute u (t.mem history) bias bs tp cfg.descriptor =
      TlsUse.address (a.model u) bs tp cfg.descriptor w := by
  obtain ⟨_,code,disp,positive,imp,_,rows,_⟩ := installed
  dsimp only [Access.execute]
  rw [target t history code (Nat.le_refl _) (Nat.le_refl _) disp bias,Nat.add_sub_cancel_left]
  exact TlsUse.Runtime.wordsAt t.compiled t.safe (initial s.obj) history positive imp
    rows t.bound.2.2.2 winner bs tp

private theorem stored (t : Run s cfg helper) (history : List Call)
    {p i k : Nat} {plt : Bool} (member : Record.mk p k i 0 plt ∈ s.rows)
    (kind : k = 6 ∨ k = 7) :
    peek 8 (t.mem history) p = helper := by
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all t.compiled _ member
  have rule : TlsUse.Runtime.lower x.modules s.obj cfg 0 (other helper) ⟨p,k,i,0,plt⟩ =
      .ok ⟨p,.data (word helper)⟩ := by rcases kind with rfl | rfl <;> rfl
  rw [rule] at eq
  cases eq
  have out := Relr.Dynamic.Runtime.effect t.safe (initial s.obj) history _ hc
  change read (t.mem history) p (word helper).length = word helper at out
  rw [Relr.Dynamic.Runtime.width] at out
  exact TlsUse.Runtime.fetched out t.bound.2.1

def Access.called (a : Access) (u : Use) (m : File) (bias : Nat) :=
  let first := rip (bias+(a.pc+8+4)) (peek 4 m (a.pc+8)) - bias
  let jump := opcode m first
  if viaGot u.callKind then some (peek 8 m first)
  else if peek 2 m jump == 0x25ff then
    let slot := rip (bias+(jump+2+4)) (peek 4 m (jump+2)) - bias
    some (peek 8 m slot)
  else none

theorem resolver (t : Run s cfg helper) (installed : a.Installed s.obj s.rows u)
    (gd : a.model u = .gd) (history : List Call) (bias : Nat) :
    Service s.obj a.helper ∧ a.called u (t.mem history) bias = some helper := by
  obtain ⟨service,code,path⟩ := installed.2.2.2.2.2.2.2.2 gd
  refine ⟨service,?_⟩
  unfold Access.called
  split at path
  · rename_i indirect
    rw [target t history code (Nat.le_refl _) (Nat.le_refl _) path.1 bias,Nat.add_sub_cancel_left]
    simp only [indirect,ite_true,stored t history path.2 (Or.inl rfl)]
  · rename_i direct
    obtain ⟨disp,stub,jmp,slot,row⟩ := path
    let q := opcode (initial s.obj) a.stub
    have lo : a.stub ≤ q := begins _ _
    have kept : opcode (t.mem history) a.stub = q := by
      unfold q opcode
      rw [show peek 4 (t.mem history) a.stub = peek 4 (initial s.obj) a.stub from
        congrArg Relr.value (preserved t history stub (Nat.le_refl _) (by omega))]
    have ins : peek 2 (t.mem history) q = peek 2 (initial s.obj) q :=
      congrArg Relr.value (preserved t history stub lo (by omega))
    have hit : peek 8 (t.mem history) a.cell = helper := by
      rcases row with h|h
      · exact stored t history h (Or.inl rfl)
      · exact stored t history h (Or.inr rfl)
    simp only [target t history code (Nat.le_refl _) (Nat.le_refl _) disp bias,
      Nat.add_sub_cancel_left,direct,Bool.false_eq_true,↓reduceIte,
      kept,ins,show peek 2 (initial s.obj) q = 0x25ff from jmp,
      beq_self_eq_true,target t history stub (q := q+2) (by omega) (by omega) slot bias,hit]

theorem placement {w : Binding} {bs : List Block} {block : Block}
    (layout : Relr.Dynamic.Tls.layout bs) (live : block ∈ bs)
    (id : block.id = w.id) (delta : block.delta = w.delta)
    {v : Nat} (value : v = w.value) (small : v < 2^64) (inside : v < block.init.length)
    (model : TlsUse.Model) (resolver : Nat) :
    TlsUse.address model bs block.tp resolver w = some (block.base+v) := by
  have off : dtpoff v 0 = v := Nat.mod_eq_of_lt small
  obtain ⟨gd,ie,desc⟩ := Relr.Dynamic.Tls.addresses layout live resolver v 0 (by rwa [off])
  rw [off] at gd ie desc
  unfold TlsUse.address
  rw [← id,← delta,← value]
  cases model
  · simpa only [off,Relr.Dynamic.Tls.dtpmod] using gd
  · exact congrArg some ie
  · exact desc

/-- The re-linked reference and the independently read image select
the same provider and byte in every live thread. This includes a
GD-to-IE or TLSDESC-to-IE rewrite. The load biases, helper addresses,
descriptor entry points and call histories can all differ. -/
theorem equivalent (pair : Agreement x b) (hu : u ∈ x.sites) :
    ∃ l r, (u,l) ∈ pair.left.hits ∧ (u,r) ∈ pair.right.hits ∧
    ∃ w m d, lookup x.modules u.slot.name = some w ∧ m ∈ x.modules ∧ d ∈ m.defs ∧
      d.name = u.slot.name ∧ TlsUse.Dso.Provides m ∧
      ∀ {ca cb : Config} {ha hb : Nat} (ta : Run pair.left ca ha) (tb : Run pair.right cb hb)
        (fa fb : List Call) (ba bb tp : Nat) (bs : List Block),
        Relr.Dynamic.Tls.layout bs → m.block tp ∈ bs →
        let p := (m.block tp).base+d.value
        l.execute u (ta.mem fa) ba bs tp ca.descriptor = some p ∧
        r.execute u (tb.mem fb) bb bs tp cb.descriptor = some p ∧
        Libc.Isolated bs (m.block tp) p ∧
        ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p =
          if d.value < m.segment.filesz then Relr.Elf.bytes m.file (m.segment.offset+d.value) else 0 := by
  obtain ⟨l,hl,_,left⟩ := caller pair.left hu
  obtain ⟨r,hr,_,right⟩ := caller pair.right hu
  obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp (pair.resolved u hu)
  obtain ⟨m,hm,d,hd,name,id,delta,value⟩ := (Relr.Dynamic.Tls.selected found).2.2
  obtain ⟨reopened,fit,defs⟩ := pair.providers.2 m hm
  refine ⟨l,r,hl,hr,w,m,d,found,hm,hd,name,reopened,?_⟩
  intro ca cb ha hb ta tb fa fb ba bb tp bs layout live p
  have init := Relr.Dynamic.Tls.template_exact m.file m.segment d.value (defs d hd)
  change (m.block tp).init[d.value]? = _ at init
  have lt := (List.getElem?_eq_some_iff.mp init).choose
  have eq := placement layout live id delta value (Nat.lt_trans (defs d hd) fit) lt
  refine ⟨(delivered ta left found fa ba bs tp).trans (eq _ _),
    (delivered tb right found fb bb bs tp).trans (eq _ _),Libc.isolated_at layout live lt,?_⟩
  intro f
  rw [← Relr.Dynamic.Tls.initialized layout live f] at init
  obtain ⟨_,byte⟩ := List.getElem?_eq_some_iff.mp init
  rw [Relr.Store.read_at] at byte
  exact byte

end LinkReference.Dynamic.TlsCompare
