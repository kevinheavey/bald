import LinkReferenceDynamicTlsRuntime
import LinkReferenceDynamicLibcTlsProofs

/-! Follow the actual GD pair, IE word or descriptor through an arbitrary
binding history. The static placement need not be the one used for the
link-time witness. -/
namespace LinkReference.Dynamic.TlsUse.Runtime
open Relr.Elf (peek)
open Relr.Store (File read)
open Relr.Dynamic.Runtime (Record Config word)
open Relr.Dynamic.Tls (Block Binding lookup dtpmod dtpoff tpoff)

variable {x : TlsUse.Image} {b : ByteArray} {cfg : Config} {c : Certificate x b}

private theorem stored (t : Trace c cfg) (history : List Relr.Dynamic.Runtime.Call)
    {r : Record} (hr : r ∈ requests x) (kind : [16,17,18,36].contains r.kind)
    (named : r.index ≠ 0) {name : Name} {w : Binding} (imp : c.obj.raw[r.index]? = some ⟨name,0x16,0,0,0⟩)
    (winner : lookup x.modules name = some w) :
    let block : Block := ⟨0,w.id,w.delta,[]⟩
    let data := Relr.Dynamic.Runtime.Group.encoding cfg block r w.value
    read (t.mem history) r.offset data.length = data := by
  intro block data
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all t.compiled r hr
  have h : lower x c.obj cfg t.own t.other r = .ok ⟨r.offset,.data data⟩ := by
    simp only [lower,kind,Bool.not_true,Bool.false_eq_true,ite_false,beq_eq_false_iff_ne.mpr named,
      Bool.false_and,imp,winner]
    rfl
  rw [h] at eq
  cases eq
  exact Relr.Dynamic.Runtime.effect t.safe (initial c) history _ hc

theorem fetched {f : File} {p v : Nat} (eq : read f p 8 = word v) (lt : v < 2^64) :
    peek 8 f p = v := by
  rw [peek,eq,word,Nat.mod_eq_of_lt lt]
  exact Relr.octetsValue 8 v lt

private theorem descriptor {f : File} {p a d : Nat}
    (eq : read f p 16 = word a ++ word d) (ha : a < 2^64) (hd : d < 2^64) :
    (peek 8 f p,peek 8 f (p+8)) = (a,d) := by
  have pair (n m : Nat) : read f p (n+m) = read f p n ++ read f (p+n) m := by
    simp [Relr.Store.read,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
  obtain ⟨l,r⟩ := List.append_inj ((pair 8 8).symm.trans eq) (by simp)
  exact Prod.ext (fetched l ha) (fetched r hd)

/-- Read the installed words at the displacement destination. A descriptor
is one 16-byte relocation. A GD sequence uses two different records. -/
theorem delivered (t : Trace c cfg) (history : List Relr.Dynamic.Runtime.Call)
    {u : Use} (hu : u ∈ x.sites) {w : Binding} (winner : lookup x.modules u.slot.name = some w)
    (bs : List Block) (tp : Nat) :
    let p := target x.layout.spots x.sites u.slot (first x.job)
    readAddress u.slot.model (t.mem history) p bs tp cfg.descriptor =
      address u.slot.model bs tp cfg.descriptor w := by
  intro p
  obtain ⟨_,imp,_,rs,raw,rows⟩ := access c hu 0
  rw [c.relocated] at raw
  cases raw
  let z : Block := ⟨0,w.id,w.delta,[]⟩
  have wordAt {a k : Nat} (member : Record.mk a k (indexOf x.job.imports u.slot.name) 0 false ∈
      requests x) (kind : [16,17,18,36].contains k) :=
    stored t history member kind (by simp [indexOf]) imp winner
  have id : dtpmod z < 2^64 := Nat.mod_lt _ (by decide)
  have off : dtpoff w.value 0 < 2^64 := Nat.mod_lt _ (by decide)
  have delta : tpoff z w.value 0 < 2^64 := Nat.mod_lt _ (by decide)
  cases h : u.slot.model <;> rw [h] at rows <;> simp only [HasRows] at rows
  · have left := wordAt rows.1 (by decide)
    have right := wordAt rows.2 (by decide)
    change read (t.mem history) p (word (dtpmod z)).length = word (dtpmod z) at left
    change read (t.mem history) (p+8) (word (dtpoff w.value 0)).length = word (dtpoff w.value 0) at right
    rw [Relr.Dynamic.Runtime.width] at left right
    have lhs := fetched left id
    have rhs := fetched right off
    simp only [readAddress,address,lhs,rhs]
    simp only [z,dtpmod]
  · have data := wordAt rows (by decide)
    simp [Relr.Dynamic.Runtime.Group.encoding] at data
    have off := fetched data delta
    simp only [readAddress,address,p,off]
    simp only [tpoff]
  · have data := wordAt rows (by decide)
    simp [Relr.Dynamic.Runtime.Group.encoding] at data
    have words := descriptor data t.bound.2 delta
    simp only [readAddress,address,p,words]
    simp only [Relr.Dynamic.Tls.desc,tpoff]

open Relr.Dynamic.PltX86 (rip)

def execute (u : Use) (mem : File) (m : Map) (bias : Nat)
    (bs : List Block) (tp resolver : Nat) : Option Nat :=
  let field := field m u
  let slot := rip (bias+(field+4)) (peek 4 mem field)
  readAddress u.slot.model mem (slot-bias) bs tp resolver

/-- Read the PC displacement and the installed words from the very
same memory. All three forms reach the selected provider byte for
each thread, after any history of calls through lazy slots. -/
theorem initialized (t : Trace c cfg) {u : Use} (hu : u ∈ x.sites) :
    ∃ m ∈ x.modules, ∃ s ∈ m.defs, s.name = u.slot.name ∧
      (Relr.Dynamic.Tls.provider m.file m.id m.delta).toOption = some m ∧
      ∀ (history : List Relr.Dynamic.Runtime.Call) (bias tp : Nat) (bs : List Block),
        Relr.Dynamic.Tls.layout bs → m.block tp ∈ bs →
        let p := (m.block tp).base+s.value
        execute u (t.mem history) x.layout.spots bias bs tp cfg.descriptor = some p ∧
        Libc.Isolated bs (m.block tp) p ∧
        ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p =
          if s.value < m.segment.filesz then Relr.Elf.bytes m.file (m.segment.offset+s.value) else 0 := by
  obtain ⟨w,m,s,found,hm,hs,name,placed⟩ := providerAddress c hu
  obtain ⟨reopened,fit,defs⟩ := t.verified.2.1 m hm
  have inside := defs s hs
  refine ⟨m,hm,s,hs,name,reopened,?_⟩
  intro history bias tp bs layout live p
  have value := Relr.Dynamic.Tls.template_exact m.file m.segment s.value inside
  change (m.block tp).init[s.value]? = _ at value
  have lt := (List.getElem?_eq_some_iff.mp value).choose
  refine ⟨?_,Libc.isolated_at layout live lt,?_⟩
  · have code : peek 4 (t.mem history) (field x.layout.spots u) =
        Relr.Elf.number b (field x.layout.spots u) 4 :=
      congrArg Relr.value (unchanged c t.schedule history (t.verified.2.2 u hu))
    have off : dtpoff s.value 0 = s.value :=
      Nat.mod_eq_of_lt (Nat.lt_trans inside fit)
    have addr := placed bs tp cfg.descriptor layout live (by rw [off]; exact lt)
    rw [off] at addr
    dsimp only [execute]
    rw [code,(access c hu bias).1,Nat.add_sub_cancel_left]
    exact (delivered t history hu found bs tp).trans addr
  · intro f
    rw [← Relr.Dynamic.Tls.initialized layout live f] at value
    obtain ⟨_,byte⟩ := List.getElem?_eq_some_iff.mp value
    rw [Relr.Store.read_at] at byte
    exact byte

end LinkReference.Dynamic.TlsUse.Runtime
