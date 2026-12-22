import IndexedList
import DynRegionOverlay

/-! Replace the implicit ELF header sequence by PHDRS declarations.
Resolve name inheritance before computing segment extents. -/
namespace Relr.Dynamic.Region
open Headers

structure Decl where
  name : String
  kind : Nat
  flags : Nat
  fileHdr : Bool := false
  table : Bool := false
  addr : Option Nat := none
  deriving Repr, DecidableEq

structure Output where
  name : String
  tags : List String
  pos : Place.Row
  size : Nat
  align : Nat
  nobits : Bool := false
  noload : Bool := false
  alloc : Bool := true
  tls : Bool := false
  own : Bool := true
  unwind : Bool := false
  hasInput : Bool := true
  keepEmpty : Bool := false
  deriving Repr, DecidableEq

def named (ds : List Decl) (name : String) :=
  name == "NONE" || ds.any fun d => d.name == name

def known (ds : List Decl) (tags : List String) := tags.all (named ds)

theorem available (ds : List Decl) (tags : List String) :
    known ds tags ↔ ∀ name ∈ tags, name = "NONE" ∨ ∃ d ∈ ds, d.name = name := by
  simp [known,named]

def selected (lld : Bool) (ds : List Decl) (i : Nat) (d : Decl) (tags : List String) :=
  tags.contains d.name && (!lld || !(ds.take i).any (fun p => p.name == d.name))

theorem byName (lld : Bool) (ds : List Decl) (i : Nat) (d : Decl) (tags : List String) :
    selected lld ds i d tags ↔
      d.name ∈ tags ∧ (lld = true → ∀ x ∈ ds.take i, x.name ≠ d.name) := by
  cases lld <;> simp [selected,← Bool.not_eq_true]

def skip (o : Output) := !o.alloc && o.tags.isEmpty

def history (cur : List String) (o : Output) :=
  if o.tags.isEmpty || skip o then cur else o.tags

def tagged (initial : List String) : List Output → List (Output × List String)
  | [] => []
  | o::os => (o,history initial o) :: tagged (history initial o) os

theorem inherited (initial : List String) (pre post : List Output) (o : Output) :
    (tagged initial (pre ++ o::post))[pre.length]? =
      some (o,history (pre.foldl history initial) o) := by
  induction pre generalizing initial with
  | nil => simp [tagged]
  | cons p ps ih => simp [tagged,ih]

theorem history_none (h : List String) (o : Output) (t : o.tags = ["NONE"]) :
    history h o = ["NONE"] := by simp [history,skip,t]

def eligible (lld includeEmpty : Bool) (d : Decl) (o : Output) :=
  !(skip o) &&
  !(!lld && o.noload && o.tags.isEmpty) &&
  (o.size != 0 || (lld && includeEmpty && o.hasInput) || (!lld && o.keepEmpty)) &&
  (o.alloc || d.kind != 1) &&
  (d.kind != 3 || o.own || o.name == ".interp") &&
  (d.kind != 0x6474e550 || o.own || o.name == ".eh_frame_hdr") &&
  (!lld || d.kind != 0x70000001 || o.unwind || !o.tags.isEmpty)

theorem gnuNoLoad (o : Output) (d : Decl) (b : Bool)
    (h : o.noload) (empty : o.tags = []) : eligible false b d o = false := by
  simp [eligible,h,empty]

theorem interp (o : Output) (d : Decl) (lld b : Bool)
    (t : d.kind = 3) (orphan : o.own = false) (h : eligible lld b d o) :
    o.name = ".interp" := by
  apply Classical.byContradiction
  intro bad
  simp [eligible,t,orphan,bad] at h

def members (lld : Bool) (ds : List Decl) (i : Nat) (d : Decl)
    (initial : List String) (os : List Output) :=
  ((tagged initial os).filter fun e =>
    selected lld ds i d e.2 && eligible lld false d e.1).map Prod.fst

theorem membership (lld : Bool) (ds : List Decl) (i : Nat) (d : Decl)
    (initial : List String) (os : List Output) (o : Output) :
    o ∈ members lld ds i d initial os ↔
      ∃ t, (o,t) ∈ tagged initial os ∧
      (d.name ∈ t ∧ (lld = true → ∀ x ∈ ds.take i, x.name ≠ d.name)) ∧ eligible lld false d o := by
  simp [members,byName]

theorem carries (initial : List String) (pre post : List Output) (o : Output)
    (ds : List Decl) (i : Nat) (d : Decl) (lld : Bool)
    (k : selected lld ds i d (history (pre.foldl history initial) o))
    (allow : eligible lld false d o) :
    o ∈ members lld ds i d initial (pre ++ o::post) := by
  exact (membership ..).mpr ⟨_,List.mem_iff_getElem?.mpr ⟨_,inherited ..⟩,(byName ..).mp k,allow⟩

def physicalEnd (a : Nat) : List Output → Nat
  | [] => a
  | o::os =>
    let n := if o.tls && o.nobits then a else max a o.pos.lma + o.size
    physicalEnd n os

theorem monotone (a : Nat) (os : List Output) : a ≤ physicalEnd a os := by
  induction os generalizing a with
  | nil => exact Nat.le_refl _
  | cons o os ih =>
    rw [physicalEnd]
    refine Nat.le_trans ?_ (ih _)
    split <;> omega

theorem physicalMember (a : Nat) (os : List Output) (x : Output) (h : x ∈ os)
    (live : (x.tls && x.nobits) = false) :
    x.pos.lma + x.size ≤ physicalEnd a os := by
  induction os generalizing a with
  | nil => contradiction
  | cons o os ih =>
    rw [physicalEnd]
    rcases List.mem_cons.mp h with same | tail
    · subst o
      rw [live]
      dsimp
      exact Nat.le_trans (by omega) (monotone _ _)
    · exact ih _ tail

structure Header where
  kind : Nat
  flags : Nat
  f : Nat
  v : Nat
  p : Nat
  bytes : Nat
  mem : Nat
  align : Nat
  deriving Repr, DecidableEq

def delta (o : Output) := (o.pos.lma + 2^64 - o.pos.v) % 2^64

def minField (f : Output → Nat) (os : List Output) :=
  ((os.map f).foldl min high)

def segment (lld : Bool) (page word : Nat) (d : Decl) (os : List Output) : Header :=
  let v := minField (·.pos.v) os
  let p := minField (·.pos.lma) os
  let backed := os.filter (!·.nobits)
  let load := d.kind == 1
  let av := peak (os.map (·.align))
  let first := if lld && !load then (os.head?.map (·.pos.f)).getD 0
    else if backed.isEmpty then v % (if load then max page av else page)
    else if load && !lld then minField (fun o => o.pos.f - (o.pos.lma-p)) backed
    else minField (·.pos.f) backed
  let last := if lld && !load then
      (os.getLast?.map (fun o => o.pos.f + if o.nobits then 0 else o.size)).getD 0
    else peak (backed.map fun o => o.pos.f + o.size)
  let rewind := if d.fileHdr then first else if d.table then first - 64 else 0
  let same := os.all (fun x => some (delta x) == os.head?.map delta)
  let top := peak (os.map fun o =>
      if (lld || o.alloc) && (!(o.tls && o.nobits) || d.kind == 7) then o.pos.v+o.size else 0)
  let mem := if load && (!lld || !same) then physicalEnd 0 os - p else top - v
  ⟨d.kind,d.flags,first-rewind,v-rewind,d.addr.getD (p-rewind),last-(first-rewind),
    mem+rewind,if load then max page av else if !lld && av == 0 then word else av⟩

def tableHeader (base count : Nat) (d : Decl) : Header :=
  ⟨d.kind,d.flags,64,base+64,base+64,56*count,56*count,8⟩

def bundles (lld : Bool) (initial : List String) (ds : List Decl) (os : List Output) :=
  ds.indexed.map (fun (i,d) => (d,members lld ds i d initial os))

/-- Resolve PT_PHDR after the writer has placed every LOAD, including
a load reserved exclusively for the file and program headers. -/
def withTable (count : Nat) (bundle : List (Decl × List Output)) (hs : List Header) :=
  let base := (hs.find? (fun h => h.kind == 1 && h.f == 0)).map (·.v)
  bundle.zipWith (fun e h => if e.1.kind == 6 && e.1.table && e.2.isEmpty then
    tableHeader (base.getD 0) count e.1 else h) hs

def headers (lld : Bool) (initial : List String) (ds : List Decl) (os : List Output) : List Header :=
  let bundle := bundles lld initial ds os
  withTable ds.length bundle (bundle.map fun e => segment lld 4096 8 e.1 e.2)

theorem count_headers (lld : Bool) (initial : List String) (ds : List Decl) (os : List Output) :
    (headers lld initial ds os).length = ds.length := by simp [headers,withTable,bundles]

theorem tableRoom (lld : Bool) (initial : List String) (ds : List Decl)
    (os : List Output) (i : Nat) (h : i < ds.length) :
    offset false i + 56 ≤ reserve false (headers lld initial ds os).length := by
  rw [count_headers]
  exact (slot false h).2.2

theorem tableMapped (base count : Nat) (d : Decl) :
    let h := tableHeader base count d
    h.f + h.bytes = reserve false count ∧ h.v + h.mem = base + reserve false count := by
  simp [tableHeader,reserve,ehdr,phdr,Nat.mul_comm,Nat.add_assoc]

end Relr.Dynamic.Region
