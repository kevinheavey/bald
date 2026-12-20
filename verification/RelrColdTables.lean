import RelrColdUnpack

/-!
Recover the two updated dynamic table descriptors via the same parser
that admitted the initial ELF. Keys and entry-size values survive all
strategies. Addresses, extents and the relative count may change.
-/
namespace Relr.Elf.Cold

open FileHistory Store MappedHistory
open Metadata (Rows TableSpec)
open Dual.Rebuild (countKey)
open Restart (DirectoryFrame dynamicKeys)

variable {b c : ByteArray} {ts ys : Tags} {d : Dual.Layouts} {z : Directory.Region}
  {p : Dual.Plan} {idx : Option Nat} {e : Parsed}

private def DirectoryRows (b : ByteArray) (z : Directory.Region) (ts : Tags) :=
  Rows b 8 z.start z.rows ts

private theorem lookup (h : DirectoryRows b z ts) (k : Nat) :
    ts.lookup k = (z.locate (bytes b) k).map (fetch 8 false (bytes b)) := by
  cases hit : ts.lookup k with
  | none =>
    have absent : z.locate (bytes b) k = none := Metadata.Rows.missing h hit
    rw [absent]; rfl
  | some v =>
    obtain ⟨i,_,_,slot,_,value⟩ := Metadata.Rows.located h hit
    change z.locate (bytes b) k = some (z.start+i) at slot
    rw [slot]
    exact congrArg some value.symm

private theorem unit (h : DirectoryRows b z ts) (new : DirectoryRows c z ys)
    (frame : DirectoryFrame .rebuild z (bytes b) (bytes c))
    {ss : List Mapping.Segment} {a n k w slot : Nat} {t : Option Table}
    (valid : TableSpec b ss ts a n k w t) (hit : z.locate (bytes b) a = some slot)
    (key : ¬dynamicKeys .rebuild k) : ys.lookup k = some w := by
  cases t with
  | none =>
    have no := valid.1
    rw [lookup h,hit] at no
    cases no
  | some t =>
    have val : ts.lookup k = some w := valid.2.2.1
    rw [lookup h] at val
    rw [lookup new, frame.locate]
    cases found : z.locate (bytes b) k with
    | none => rw [found] at val; cases val
    | some o =>
      rw [found] at val
      change some (fetch 8 false (bytes c) o) = some w
      unfold fetch
      rw [frame.values k key o found]
      exact val

private def descriptor (b : ByteArray) (m : Map) :=
  let l := layout m
  let a := fetch 8 false (bytes b) l.addrTag
  Table.mk a (l.offset a) (fetch 8 false (bytes b) l.sizeTag)

private theorem entry (m : Map) (new : DirectoryRows c z ys) (size : m.size = c.size)
    {a n k w : Nat} (addr : z.locate (bytes c) a = some (layout m).addrTag)
    (len : z.locate (bytes c) n = some (layout m).sizeTag)
    (stride : ys.lookup k = some w) (visible : Visible 8 false m (Dual.disk (bytes c)))
    (multiple : (descriptor c m).size % w = 0) :
    table c m.segments ys a n k w = .ok (some (descriptor c m)) := by
  have mapped : Mapping.mapRange m.segments m.size (descriptor c m).address
    (descriptor c m).size = some (descriptor c m).offset := visible rfl
  rw [size] at mapped
  have aa : ys.lookup a = some (descriptor c m).address := by rw [lookup new,addr]; rfl
  have nn : ys.lookup n = some (descriptor c m).size := by rw [lookup new,len]; rfl
  rw [table,aa,nn,stride]
  simp [multiple,mapped,need,Except.bind,bind,pure,Except.pure]

private theorem payload_eq (b : ByteArray) (m : Map) :
    payload b (some (descriptor b m)) =
    (reopen 8 false (layout m) (Dual.disk (bytes b))).image.table := by
  simp only [payload,descriptor,reopen,Dual.disk,ite_true]

private theorem count_ok (new : DirectoryRows c d.region ys)
    (cnt : Dual.Rebuild.Counter d (bytes c) idx p.rela) :
    (ys.lookup countKey).getD 0 ≤ p.rela.length := by
  rw [lookup new,cnt.1]
  cases idx with
  | none => exact Nat.zero_le _
  | some o => exact Nat.le_of_eq (cnt.2 o rfl)

/-- The parser can open the final tables at their current addresses,
including a zero-length table. The dynamic count may be absent. -/
structure Tables (c : ByteArray) (ss : List Mapping.Segment) (ys : Tags)
    (p : Dual.Plan) (l r : Table) : Prop where
  left : table c ss ys 36 35 37 8 = .ok (some l)
  right : table c ss ys 7 8 9 24 = .ok (some r)
  bitmap : readWire 8 false (payload c (some l)) = History.canonical p.relr.sites
  residual : unpacked c 8 r = .ok (p.rela.map fun row => Mixed.Action.mk row.1 (some row.2))
  count : (ys.lookup countKey).getD 0 ≤ p.rela.length

theorem tables (s : Metadata.Sound b e ts) (wide : e.width = 8)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e)
    (old : Dual.Tags d (bytes b)) (ready : Dual.Ready d p (bytes c))
    (frame : DirectoryFrame .rebuild d.region (bytes b) (bytes c))
    (cnt : Dual.Rebuild.Counter d (bytes c) idx p.rela) (size : d.relr.size = c.size)
    (new : Rows c 8 e.dynamic.offset (e.dynamic.filesz / 16) ys) :
    ∃ l r, Tables c e.segments ys p l r := by
  have h : DirectoryRows b d.region ts := by
    rw [reg]
    have orig := s.rows
    rw [wide] at orig
    exact orig
  have opened : DirectoryRows c d.region ys := by rw [reg]; exact new
  have a := s.packed
  have n := s.other
  rw [wide] at a
  rw [wide,Metadata.otherSpec,ite_eq_right (by decide)] at n
  have l := unit h opened frame a old.left.1 (by simp [dynamicKeys,countKey])
  have r := unit h opened frame n old.addr (by simp [dynamicKeys,countKey])
  have x : payload c (some (descriptor c d.relr)) =
      (Decisions.render 8 false p.relr).image.table := by
    rw [payload_eq]
    exact congrArg (fun v : Refinement.State => v.image.table) ready.packed
  have y : payload c (some (descriptor c d.rela)) = Dual.encodeRela p.rela := by
    rw [payload_eq]; exact ready.explicit
  have ls := congrArg List.length x
  have rs := congrArg List.length y
  simp only [payload, read_length, Decisions.render, byteSize, Dual.rela_size] at ls rs
  rw [← seg]
  refine ⟨descriptor c d.relr,descriptor c d.rela,?_,?_,?_,
    unpacked_exact y ready.valid.bounded,count_ok opened cnt⟩
  · exact entry d.relr opened size ready.tags.left.1 ready.tags.left.2 l ready.left (by omega)
  · exact entry d.rela opened size ready.tags.addr ready.tags.size r ready.right (by omega)
  · rw [x]; exact Dual.rendered _ ready.valid.packed

end Relr.Elf.Cold
