import LinkReferenceDynamicRuntimeSharedProofs

/-! Decode the module-only tuples from each DSO's own code and
relocation stream. The module number and bias can differ. Both the
private GD addend and every separate DTPOFF32 are checked against
the original variable, including a byte in a zero-filled suffix. -/
namespace LinkReference.Dynamic.RuntimeCompare.Shared
open Relr.Elf
open Relr.Dynamic.Runtime (Config Call Record word)
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Tls (Block gd dtpoff dtpmod initialMemory)
open Relr.Store (File)
open TlsCompare (initial)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {v : Template} {ref : Bool}
  {keys : List Variable} {cfg : Config} {u : TlsLocal.Access} {p : Position}

theorem privateSite (c : Sites s v ref) (live : u ∈ x.privateSites) :
    ∃ p, (u,p) ∈ c.locals ∧ Local s v ref u p := by
  rw [← c.allPrivate] at live
  obtain ⟨⟨_,p⟩,h,rfl⟩ := List.mem_map.mp live
  exact ⟨p,h,c.hidden _ h⟩

theorem paired (c : Comparison x b) (live : u ∈ x.privateSites) :
    ∃ l r, Private c.left c.block.value true u l ∧
      (Private c.right c.block.value false u r ∨
       (u.lookup = true ∧ u.gd = true ∧ Static c.right c.block.value false (gdAccess u) r)) := by
  obtain ⟨l,_,a⟩ := privateSite c.first live
  obtain ⟨r,_,b⟩ := privateSite c.second live
  refine ⟨l,r,?_,?_⟩
  · unfold Local at a
    split at a
    · cases a.1
    · exact a
  · unfold Local at b
    split at b
    · exact Or.inr b.2
    · exact Or.inl b

def tuple (m : File) (bias : Nat) (p : Position) (u : TlsLocal.Access) :=
  let q := p.pc u.field
  rip (bias+(q+4)) (peek 4 m q)-bias

theorem lookupWords (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (h : Private s v ref u p) (use : u.lookup = true) :
    let m := t.mem calls
    let q := tuple m bias p u
    let call := p.pc u.callField
    let got := TlsUse.viaGot u.callKind
    let i := s.obj.raw.findIdx (·.name == TlsUse.resolverName)
    peek 8 m q = t.own ∧ peek 8 m (q+8) = (if u.gd then offset x u else 0) ∧
    Imported s.obj i TlsUse.service ∧ follow m bias call got = bias+cell s.obj call got ∧
    (Record.mk (cell s.obj call got) 7 i 0 true ∈ s.rows ∨
     Record.mk (cell s.obj call got) 6 i 0 false ∈ s.rows) := by
  simp only [Private,use,↓reduceIte] at h
  obtain ⟨_,_,code,_,target,row,stable,addend,helper,ok⟩ := h
  dsimp only [tuple]
  rw [relative t.toSchedule calls bias code.2.2.2.2 (Nat.le_refl _) (Nat.le_refl _) target,
    Nat.add_sub_cancel_left]
  refine ⟨?_,(congrArg Relr.value (preserved t.toSchedule calls stable.2.2
    (Nat.le_refl _) (Nat.le_refl _))).trans addend,helper,branch t.toSchedule calls bias ok⟩
  obtain ⟨c,hc,eq⟩ := LinkObjects.read_all t.compiled _ row
  change Except.ok (ε := String) (Relr.Dynamic.Runtime.Cell.mk (lookupSlot s.obj p u)
    (.data (word t.own))) = .ok c at eq
  cases eq
  have stored := Relr.Dynamic.Runtime.effect t.safe (initial s.obj) calls _ hc
  change Relr.Store.read (t.mem calls) (lookupSlot s.obj p u) (word t.own).length = word t.own at stored
  rw [Relr.Dynamic.Runtime.width] at stored
  exact TlsUse.Runtime.fetched stored t.ordered.2.1

theorem templateByte {i n : Nat} (correct : v.Correct x)
    (h : i < v.size ∧ (if i < v.filesz then v.data[i]? else some 0) = some n) :
    v.init[i]? = some n := by
  have len := correct.2.2.1
  obtain ⟨bound,value⟩ := h
  unfold Template.init
  split at value <;> rename_i lt
  · rw [List.getElem?_append_left (by omega)]
    exact value
  · rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_eq_getElem (by simp only [List.length_replicate]; omega),
      List.getElem_replicate]
    exact value

theorem privateByte (correct : v.Correct x) (h : Inside x v u) :
    v.init[offset x u]? = some u.initial :=
  templateByte correct h

def readGD (m : File) (bias : Nat) (p : Position) (u : TlsLocal.Access)
    (bs : List Block) (tp : Nat) :=
  let q := tuple m bias p u
  gd bs tp (peek 8 m q) (peek 8 m (q+8))

def Matches (x : Subject) (u : TlsLocal.Access) (bs : List Block) (w : Block) (value : Option Nat) :=
  let addr := w.base + offset x u
  value = some addr ∧ Libc.Isolated bs w addr ∧ ∀ f : File, initialMemory f bs addr = u.initial

theorem initialized (correct : v.Correct x) (inside : Inside x v u)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs) (init : w.init = v.init)
    {result : Option Nat} (hit : result = some (w.base+offset x u)) :
    Matches x u bs w result := by
  have byte := privateByte correct inside
  rw [← init] at byte
  have lt := (List.getElem?_eq_some_iff.mp byte).1
  refine ⟨hit,Libc.isolated_at ok live lt,?_⟩
  intro f
  rw [← Relr.Dynamic.Tls.initialized ok live f] at byte
  obtain ⟨_,val⟩ := List.getElem?_eq_some_iff.mp byte
  rw [Relr.Store.read_at] at val
  exact val

theorem privateGD (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (correct : v.Correct x) (image : v.Installed s.obj s.rows)
    (h : Private s v ref u p) (use : u.lookup = true) (general : u.gd = true)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (own : t.own = w.id) (init : w.init = Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj)) :
    Matches x u bs w (readGD (t.mem calls) bias p u bs w.tp) := by
  obtain ⟨num,second,_⟩ := lookupWords t calls bias h use
  simp only [Private,use,general,↓reduceIte] at h
  have inside := h.2.2.2.1.2.2
  have len := inside.1
  have eq := init.trans (imageBytes (s := s) image (by omega)).1
  apply initialized correct inside ok live eq
  have small : v.size < 2^64 := Nat.lt_of_le_of_lt t.ordered.2.2.1 t.ordered.2.2.2.1
  have lt : offset x u < w.init.length := (List.getElem?_eq_some_iff.mp
    (show w.init[offset x u]? = some u.initial by rw [eq]; exact privateByte correct inside)).1
  have off : dtpoff (offset x u) 0 = offset x u := Nat.mod_eq_of_lt (by omega)
  have mod : dtpmod w = t.own := by
    rw [dtpmod,← own,Nat.mod_eq_of_lt t.ordered.2.1]
  have reach := (Relr.Dynamic.Tls.addresses ok live 0 (offset x u) 0 (by rwa [off])).1
  rw [off,mod] at reach
  rw [readGD,num,second,ite_eq_left general]
  exact reach

theorem privateLD (t : Run s v keys cfg) (calls : List Call) (bias : Nat)
    (correct : v.Correct x) (image : v.Installed s.obj s.rows)
    {ld : TlsLocal.Access} {q : Position}
    (base : Private s v ref ld q) (use : ld.lookup = true) (localBase : ld.gd = false)
    (h : Private s v ref u p) (field : u.lookup = false)
    {bs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout bs) (live : w ∈ bs)
    (own : t.own = w.id) (init : w.init = Relr.Dynamic.Tls.template b (TlsLocal.segment s.obj)) :
    Matches x u bs w ((readGD (t.mem calls) bias q ld bs w.tp).map
      (· + peek 4 (t.mem calls) (p.pc u.field))) := by
  obtain ⟨num,second,_⟩ := lookupWords t calls bias base use
  simp only [Private,field,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,code,off,_,inside⟩ := h
  have len := inside.1
  have eq := init.trans (imageBytes (s := s) image (by omega)).1
  apply initialized correct inside ok live eq
  have lt : offset x u < w.init.length := (List.getElem?_eq_some_iff.mp
    (show w.init[offset x u]? = some u.initial by rw [eq]; exact privateByte correct inside)).1
  have mod : dtpmod w = t.own := by
    rw [dtpmod,← own,Nat.mod_eq_of_lt t.ordered.2.1]
  have reach := (Relr.Dynamic.Tls.addresses ok live 0 0 0 (by change 0 < w.init.length; omega)).1
  have addend : peek 4 (t.mem calls) (p.pc u.field) = offset x u :=
    (congrArg Relr.value (preserved t.toSchedule calls code.2.2.2.2
      (Nat.le_refl _) (Nat.le_refl _))).trans off
  rw [mod,show dtpoff 0 0 = 0 from rfl,Nat.add_zero] at reach
  simp only [readGD,num,second,localBase,Bool.false_eq_true,↓reduceIte,reach,Option.map_some,addend]

end LinkReference.Dynamic.RuntimeCompare.Shared
