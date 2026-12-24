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

variable {b : ByteArray} {cfg : Config}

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

theorem descriptor {f : File} {p a d : Nat}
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

open Relr.Dynamic.PltX86 (rip)

end LinkReference.Dynamic.TlsUse.Runtime
