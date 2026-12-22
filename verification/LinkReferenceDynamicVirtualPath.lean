import LinkReferenceDynamicTlsRtti

/-! A complete object supplies the vptr of each virtual edge. The
handler and RTTI pointers come from the loaded ELF image. The thrown
object and its vtables are read at absolute addresses, allowing an
object created by a different library. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Elf Relr.Store

namespace Rtti

def checkedAddress (addr : Int) : Option Nat :=
  if 0 ≤ addr ∧ addr.toNat < 2^64 then some addr.toNat else none

def indirect (obj off vptr : Nat) (word : Nat → Nat) :=
  if off ≤ vptr then checkedAddress (obj+LinkLayout.signed64 (word (vptr-off))) else none

def advance (mem : File) (obj : Nat) (virt : Bool) (off : Nat) : Option Nat :=
  if virt then indirect obj off (peek 8 mem obj) (peek 8 mem) else checkedAddress (obj+Int.ofNat off)

def walk (m mem : File) (bias target : Nat) :
    List (Entry × Nat) → Nat → Nat → Option Nat
  | [], src, obj => if src == target then some obj else none
  | (d,i)::rest, src, obj => do
    guard (src == (bias+d.address) % 2^64)
    let (virt,off) ← decode m d i
    let next ← advance mem obj virt off
    walk m mem bias target rest (peek 8 m (d.slot i)) next

inductive Subobject (mem : File) (a : Base) (obj : Nat) : Nat → Prop
  | direct (fixed : a.isVirtual = false) (fits : obj+a.offset < 2^64) :
      Subobject mem a obj (obj+a.offset)
  | indirect {vptr raw : Nat} (virt : a.isVirtual = true)
      (addressPoint : peek 8 mem obj = vptr) (fits : a.offset ≤ vptr)
      (cell : peek 8 mem (vptr-a.offset) = raw)
      (bounds : 0 ≤ obj+LinkLayout.signed64 raw ∧ (obj+LinkLayout.signed64 raw).toNat < 2^64) :
      Subobject mem a obj (obj+LinkLayout.signed64 raw).toNat

theorem inBounds {addr : Int} (h : 0 ≤ addr ∧ addr.toNat < 2^64) :
    checkedAddress addr = some addr.toNat := by simp only [checkedAddress,h,and_self,↓reduceIte]

theorem Subobject.advanceAt {mem a obj out} (h : Subobject mem a obj out) :
    advance mem obj a.isVirtual a.offset = some out := by
  cases h with
  | direct fixed fits =>
    simp only [advance,fixed,Bool.false_eq_true,↓reduceIte,Int.ofNat_eq_natCast,← Int.natCast_add]
    exact inBounds ⟨Int.natCast_nonneg _,fits⟩
  | indirect virt point fits cell bounds =>
    simp only [advance,virt,point,Rtti.indirect,fits,cell,↓reduceIte]
    exact inBounds bounds

inductive ObjectPath (ds : List Entry) (mem : File) :
    Entry → Nat → List (Entry × Nat) → Entry → Nat → Prop
  | here {d obj} (live : d ∈ ds) : ObjectPath ds mem d obj [] d obj
  | step {d e z : Entry} {a : Base} {i obj mid out : Nat} {rest}
      (live : d ∈ ds) (edge : (i,a) ∈ d.parents.indexed) (name : a.name = e.name)
      (visible : a.isPublic = true) (sub : Subobject mem a obj mid) (next : ObjectPath ds mem e mid rest z out) :
      ObjectPath ds mem d obj ((d,i)::rest) z out

variable {ds : List Entry} {ps : Pointers} {m mem : File} {bias : Nat} {d z : Entry}
  {obj out : Nat} {hops : List (Entry × Nat)}

theorem ObjectPath.live (path : ObjectPath ds mem d obj hops z out) : d ∈ ds ∧ z ∈ ds := by
  induction path with
  | here h => exact ⟨h,h⟩
  | step h _ _ _ _ _ ih => exact ⟨h,ih.2⟩

/-- A conversion path crossing a protected or private edge fails,
even if another public path reaches that very same virtual base.
This is a statement about one path, independent of handler search. -/
theorem Loaded.inaccessible (g : Loaded ds ps m bias) {a : Base} {i : Nat}
    (live : d ∈ ds) (edge : (i,a) ∈ d.parents.indexed) (hidden : a.isPublic = false)
    (uses : (d,i) ∈ hops) (mem : File) (target src obj : Nat) :
    walk m mem bias target hops src obj = none := by
  induction hops generalizing src obj with
  | nil => simp at uses
  | cons h rest ih =>
    obtain ⟨e,k⟩ := h
    rcases List.mem_cons.mp uses with same | later
    · cases same
      simp [walk,g.access live edge,hidden]
    · simp [walk,ih later]

theorem Loaded.objectPath (g : Loaded ds ps m bias) (path : ObjectPath ds mem d obj hops z out) :
    walk m mem bias ((bias+z.address) % 2^64) hops ((bias+d.address) % 2^64) obj = some out := by
  induction path with
  | here => simp [walk]
  | @step d e z a i obj mid out rest live edge name visible sub next ih =>
    obtain ⟨base,member,target,ptr⟩ := ((g.bases d live).2 _ edge).1
    have same := g.address member next.live.1 (target.trans name)
    have word := g.relative ptr
    rw [same] at word
    simp [walk,guard,word,g.access live edge,visible,sub.advanceAt,ih]

end Rtti

namespace Libc

/-- Follow a handler through any mix of public virtual and fixed
bases at every load bias and in any valid relocation order. -/
theorem virtualHandler {x : Image} {b : ByteArray} (c : Certificate x b)
    (bias : Nat) {scope} (ok : applies scope c.obj.mem c.obj.rs)
    {schedule} (pm : List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower))
    {exc : Exceptions.Expected} (has : exc ∈ x.exceptions)
    {r : Exceptions.Placed} (member : r ∈ exc.records)
    {t : Exceptions.TypeEntry} (typed : t ∈ r.types) (user : Cxx.imported t.name = false)
    {mem d obj hops z out} (path : Rtti.ObjectPath x.classes mem d obj hops z out)
    (matchName : z.name = t.name) :
    let m := relocate scope c.obj.mem c.obj.rs bias schedule
    Rtti.walk m mem bias (peek 8 m t.slot) hops ((bias+d.address) % 2^64) obj = some out := by
  obtain ⟨_,handler,member,name,word⟩ := classHandler c has member typed user bias ok pm
  have g := loaded c bias ok pm
  have same := g.address member path.live.2 (name.trans matchName.symm)
  rw [same] at word
  dsimp only
  rw [word]
  exact g.objectPath path

end Libc
namespace TlsStartup
open Relr.Dynamic.Runtime (Call Config)
open TlsUse.Runtime (Trace)

theorem virtualHandler {x : Image} {b : ByteArray} {c : Certificate x b} {cfg : Config}
    (t : Trace c.tls cfg) (h : List Call) {bias : Nat} (abi : Rebased t bias)
    {e : Exceptions.Expected} (has : e ∈ x.exceptions) {r : Exceptions.Placed}
    (member : r ∈ e.records) {a : Exceptions.TypeEntry} (typed : a ∈ r.types)
    (user : Cxx.imported a.name = false) {mem d obj hops z out}
    (path : Rtti.ObjectPath x.classes mem d obj hops z out) (matchName : z.name = a.name) :
    let m := t.mem h
    let site := Relr.Dynamic.PltX86.rip (bias+r.typeField a) (peek 4 m (r.typeField a))
    Rtti.walk m mem bias (peek 8 m (site-bias)) hops ((bias+d.address) % 2^64) obj = some out := by
  obtain ⟨field,target⟩ := handler t h has member typed bias
  simp only [user,Bool.false_eq_true,ite_false] at target
  obtain ⟨base,member,name,ptr,atSlot⟩ := target
  have g := loaded t h abi
  have same := g.address member path.live.2 (name.trans matchName.symm)
  have addr := atSlot (abi _ _ ptr)
  rw [same] at addr
  dsimp only
  rw [field,Nat.add_sub_cancel_left,addr]
  exact g.objectPath path

end TlsStartup
end LinkReference.Dynamic
