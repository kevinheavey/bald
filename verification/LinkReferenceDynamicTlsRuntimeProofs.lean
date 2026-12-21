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

variable {ms : List Relr.Dynamic.Tls.Module} {o : Relr.Dynamic.Mixed.Image} {rs : List Record}
  {cs : List Relr.Dynamic.Runtime.Cell} {other : Record → Relr.Dynamic.Runtime.Action} {own : Nat}

private theorem stored (compiled : rs.mapM (lower ms o cfg own other) = .ok cs)
    (safe : Relr.Dynamic.Runtime.valid cs) (src : File) (history : List Relr.Dynamic.Runtime.Call)
    {r : Record} (hr : r ∈ rs) (kind : [16,17,18,36].contains r.kind)
    (named : r.index ≠ 0) {name : Name} {w : Binding} {sect value : Nat}
    (imp : o.raw[r.index]? = some ⟨name,0x16,0,sect,value⟩)
    (winner : lookup ms name = some w) :
    let block : Block := ⟨0,w.id,w.delta,[]⟩
    let data := Relr.Dynamic.Runtime.Group.encoding cfg block r w.value
    read (Relr.Dynamic.Runtime.loaded src cs history) r.offset data.length = data := by
  intro block data
  obtain ⟨cell,hc,eq⟩ := LinkObjects.read_all compiled r hr
  have h : lower ms o cfg own other r = .ok ⟨r.offset,.data data⟩ := by
    simp only [lower,kind,Bool.not_true,Bool.false_eq_true,ite_false,beq_eq_false_iff_ne.mpr named,
      Bool.false_and,imp,winner]
    rfl
  rw [h] at eq
  cases eq
  exact Relr.Dynamic.Runtime.effect safe src history _ hc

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
theorem wordsAt (compiled : rs.mapM (lower ms o cfg own other) = .ok cs)
    (safe : Relr.Dynamic.Runtime.valid cs) (src : File) (history : List Relr.Dynamic.Runtime.Call)
    {name : Name} {i p sect value : Nat} (positive : i ≠ 0)
    (imp : o.raw[i]? = some ⟨name,0x16,0,sect,value⟩)
    {model : Model} {plt : Bool} (rows : RowsAt model p i plt rs) (bound : cfg.descriptor < 2^64)
    {w : Binding} (winner : lookup ms name = some w) (bs : List Block) (tp : Nat) :
    readAddress model (Relr.Dynamic.Runtime.loaded src cs history) p bs tp cfg.descriptor =
      address model bs tp cfg.descriptor w := by
  let z : Block := ⟨0,w.id,w.delta,[]⟩
  have wordAt {a k : Nat} {jump : Bool} (member : Record.mk a k i 0 jump ∈ rs)
      (kind : [16,17,18,36].contains k) :=
    stored compiled safe src history member kind positive imp winner
  have id : dtpmod z < 2^64 := Nat.mod_lt _ (by decide)
  have off : dtpoff w.value 0 < 2^64 := Nat.mod_lt _ (by decide)
  have delta : tpoff z w.value 0 < 2^64 := Nat.mod_lt _ (by decide)
  cases model <;> simp only [RowsAt] at rows
  · have left := wordAt rows.1 (by decide)
    have right := wordAt rows.2 (by decide)
    change read (Relr.Dynamic.Runtime.loaded src cs history) p (word (dtpmod z)).length = word (dtpmod z) at left
    change read (Relr.Dynamic.Runtime.loaded src cs history) (p+8) (word (dtpoff w.value 0)).length = word (dtpoff w.value 0) at right
    rw [Relr.Dynamic.Runtime.width] at left right
    have lhs := fetched left id
    have rhs := fetched right off
    simp only [readAddress,address,lhs,rhs]
    simp only [z,dtpmod]
  · have data := wordAt rows (by decide)
    simp [Relr.Dynamic.Runtime.Group.encoding] at data
    have off := fetched data delta
    simp only [readAddress,address,off]
    simp only [tpoff]
  · have data := wordAt rows (by decide)
    simp [Relr.Dynamic.Runtime.Group.encoding] at data
    have words := descriptor data bound delta
    simp only [readAddress,address,words]
    simp only [Relr.Dynamic.Tls.desc,tpoff]

/-- Read the installed words at the displacement destination. A descriptor
is one 16-byte relocation. A GD sequence uses two different records. -/
theorem delivered (t : Trace c cfg) (history : List Relr.Dynamic.Runtime.Call)
    {u : Use} (hu : u ∈ x.sites) {w : Binding} (winner : lookup t.scope u.slot.name = some w)
    (bs : List Block) (tp : Nat) :
    let p := target x.layout.spots x.sites u.slot (first x.job)
    readAddress u.slot.model (t.mem history) p bs tp cfg.descriptor =
      address u.slot.model bs tp cfg.descriptor w := by
  intro p
  obtain ⟨_,⟨⟨name,info,vis,sect,value⟩,imp,id,kind,visibility,_⟩,rs,raw,rows⟩ := access c hu 0
  rw [c.relocated] at raw
  cases raw
  change name = u.slot.name at id
  change info = 0x16 at kind
  change vis = 0 at visibility
  subst name info vis
  exact wordsAt t.compiled t.safe (initial c) history (by simp [symbolIndex]) imp rows t.bound.2 winner bs tp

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
    ∃ m ∈ t.scope, ∃ s ∈ m.defs, s.name = u.slot.name ∧ Origin c t.own t.delta m ∧
      ∀ (history : List Relr.Dynamic.Runtime.Call) (bias tp : Nat) (bs : List Block),
        Relr.Dynamic.Tls.layout bs → m.block tp ∈ bs →
        let p := (m.block tp).base+s.value
        execute u (t.mem history) x.layout.spots bias bs tp cfg.descriptor = some p ∧
        Libc.Isolated bs (m.block tp) p ∧
        ∀ f : File, Relr.Dynamic.Tls.initialMemory f bs p =
          if s.value < m.segment.filesz then Relr.Elf.bytes m.file (m.segment.offset+s.value) else 0 := by
  obtain ⟨w,m,s,found,hm,hs,name,placed⟩ := providerAddress (u := u) (t.verified.2.2 u hu).2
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
      congrArg Relr.value (unchanged c t.schedule history (t.verified.2.2 u hu).1)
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
