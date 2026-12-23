import SystemLinkResolver
import LinkReferenceDynamicCopyStorage

/-! Library variables that a program holds a copy of. Every module finds the copy under each of the
variable's names, and it starts with what the library's own data has after relocation. -/
namespace SystemLink
open Std Relr.Dynamic Relr.Dynamic.Runtime
open LinkReference.Dynamic (Resolver.Records Extended.Group Extended.Context)
open LinkReference.Dynamic.Copies (Reservation object eligible)

/-- The names that the inputs of the link define. A library's variable of this name is not copied. -/
def Image.regular (x : Image) : List (List Nat) :=
  x.plan.link.source.globals.toList.filterMap fun g => match g.owner with
    | .regular .. => some (letters g.name)
    | _ => none

/-- Row `i` publishes copy `n` under the name of the library's definition `a`. -/
def Image.Alias (x : Image) (root : Mixed.Image) (libs : List Mixed.Image) (n i : Nat) (a : Runtime.Entry) : Prop :=
  x.tables.rows[i]!.source = .copy n ∧ a.size ≤ x.plan.copies[n]!.size ∧
    ∃ d ∈ (atIndex root i).toList, d.sym.name = a.sym.name ∧ d.sym.versionName = a.sym.versionName ∧ d.raw.info = a.raw.info ∧
      d.size = a.size ∧ d.sym.addr = root.src.bias+x.copyAddr n ∧
      search false ((Runtime.entries libs).map Runtime.Entry.sym) d.sym = some a.sym ∧
      search false ((Runtime.entries (root::libs)).map Runtime.Entry.sym) a.sym = some d.sym

instance (x root libs n i a) : Decidable (Image.Alias x root libs n i a) := by unfold Image.Alias; infer_instance

/-- A definition of the variable at `src` in this library, which comes before all others of its name. -/
def Image.Origin (x : Image) (libs : List Mixed.Image) (owner : List Nat) (src : Nat) (a : Runtime.Entry) : Prop :=
  a.sym.owner = owner ∧ a.sym.addr = src ∧ eligible x.regular (Runtime.entries libs) a a = true

instance (x libs owner src a) : Decidable (Image.Origin x libs owner src a) := by unfold Image.Origin; infer_instance

/-- A copy has no contents in the file, unless it becomes read-only after startup. The loader can write to it. -/
def Room (root : Mixed.Image) (readonly : Bool) (p n : Nat) : Prop :=
  Reservation root p n ∨ readonly = true ∧ ∃ s ∈ root.dir.ss.indexed, s.2.kind = 1 ∧ s.2.vaddr ≤ p ∧
    p+n ≤ s.2.vaddr+s.2.memsz ∧ LinkReference.Dynamic.Protection.flags root.src.bytes s.1 = 6

instance (root readonly p n) : Decidable (Room root readonly p n) := by unfold Room; infer_instance

/-- The storage of copy `n`, and where its contents come from. -/
def Image.CopyAt (x : Image) (root : Mixed.Image) (libs : List Mixed.Image) (cells : List Runtime.Cell) (n : Nat) : Prop :=
  let c := x.plan.copies[n]!
  Room root c.readonly (x.copyAddr n) c.size ∧ 0 < c.size ∧ x.copyAddr n % c.align = 0 ∧
    ∃ lib ∈ libs, let src := lib.src.bias+c.value
      lib.dir.soname = letters x.plan.link.source.libraries[c.library]!.soname ∧
      Runtime.Cell.mk (root.src.bias+x.copyAddr n) (.copy src c.size c.size) ∈ cells ∧
      (∃ r ∈ Runtime.spans libs, r.1 = lib.dir.soname ∧ r.2.1 ≤ src ∧ src+c.size ≤ r.2.2) ∧
      (∃ r ∈ Resolver.Records root, r.offset = x.copyAddr n ∧ r.kind = 5 ∧ x.tables.rows[r.index]!.source = .copy n ∧ r.index < x.tables.rows.size) ∧
      (∀ a ∈ Runtime.entries libs, x.Origin libs lib.dir.soname src a → ∃ i ∈ List.range x.tables.rows.size, x.Alias root libs n i a) ∧
      ∀ i ∈ List.range x.tables.rows.size, x.tables.rows[i]!.source = .copy n →
        ∃ a ∈ Runtime.entries libs, x.Origin libs lib.dir.soname src a ∧ x.Alias root libs n i a

instance (x root libs cells n) : Decidable (Image.CopyAt x root libs cells n) := by unfold Image.CopyAt; infer_instance

def Copied (x : Image) (root : Mixed.Image) (libs : List Mixed.Image) (cells : List Runtime.Cell) : Prop :=
  ∀ n ∈ List.range x.plan.copies.size, x.CopyAt root libs cells n

instance (x root libs cells) : Decidable (Copied x root libs cells) := by unfold Copied; infer_instance

namespace Copied
variable {x : Image} {root : Mixed.Image} {libraries : List Relr.Dynamic.Source} {main : Option Nat} {answer : Ifunc.Returns}
  {g : Extended.Group (x.object root.dir.soname libraries) main root answer} {n m : Nat}

/-- After any first calls, the copy has the relocated bytes of the library's variable. -/
theorem loaded (c : Copied x root g.libs g.batches.flatten) (inside : n < x.plan.copies.size) :
    let memory := mapped (root::g.libs)
    let size := x.plan.copies[n]!.size
    ∃ lib ∈ g.libs, lib.dir.soname = letters x.plan.link.source.libraries[x.plan.copies[n]!.library]!.soname ∧
      ∀ calls, Relr.Store.read (Runtime.loaded memory g.batches.flatten calls) (root.src.bias+x.copyAddr n) size =
        Relr.Store.read (relocated memory g.batches.flatten) (lib.src.bias+x.plan.copies[n]!.value) size := by
  obtain ⟨_,_,_,lib,mem,name,cell,_⟩ := c n (List.mem_range.mpr inside)
  refine ⟨lib,mem,name,fun calls => ?_⟩
  have effect := Runtime.effect g.safe (mapped (root::g.libs)) calls _ cell
  simpa only [Runtime.Cell.size,content,Nat.min_self] using effect

/-- A pointer in the variable to the library, or to the variable itself, survives copying. -/
theorem pointer (c : Copied x root g.libs g.batches.flatten) (inside : n < x.plan.copies.size) :
    ∃ lib ∈ g.libs, lib.dir.soname = letters x.plan.link.source.libraries[x.plan.copies[n]!.library]!.soname ∧
      ∀ offset value, offset+8 ≤ x.plan.copies[n]!.size →
        Runtime.Cell.mk (lib.src.bias+x.plan.copies[n]!.value+offset) (.data (word value)) ∈ g.batches.flatten →
        ∀ calls, Relr.Store.read (Runtime.loaded (mapped (root::g.libs)) g.batches.flatten calls)
          (root.src.bias+x.copyAddr n+offset) 8 = word value := by
  obtain ⟨_,_,_,lib,mem,name,cell,_⟩ := c n (List.mem_range.mpr inside)
  exact ⟨lib,mem,name,fun off v fits h calls =>
    Runtime.copied g.safe _ calls _ _ _ _ cell _ v off h rfl (by simpa)⟩

/-- All names of the variable in its library lead to the copy, from every module, and the copy's own
lookup leads to the library. Each byte that such a name covers came from the library. -/
theorem aliases (c : Copied x root g.libs g.batches.flatten) (inside : n < x.plan.copies.size) :
    let scope := Runtime.entries (root::g.libs)
    let memory := mapped (root::g.libs)
    ∃ lib ∈ g.libs, lib.dir.soname = letters x.plan.link.source.libraries[x.plan.copies[n]!.library]!.soname ∧
      ∀ a ∈ Runtime.entries g.libs, x.Origin g.libs lib.dir.soname (lib.src.bias+x.plan.copies[n]!.value) a →
        ∃ i d, atIndex root i = some d ∧ d.sym.name = a.sym.name ∧ d.sym.versionName = a.sym.versionName ∧ d.raw.info = a.raw.info ∧
          d.size = a.size ∧ d.sym.addr = root.src.bias+x.copyAddr n ∧
          Selected ((Runtime.entries g.libs).map Runtime.Entry.sym) d.sym a.sym ∧ Selected (scope.map Runtime.Entry.sym) a.sym d.sym ∧
          ∀ calls k, k < a.size → Runtime.loaded memory g.batches.flatten calls (d.sym.addr+k) =
            relocated memory g.batches.flatten (a.sym.addr+k) := by
  obtain ⟨_,_,_,lib,mem,name,cell,_,_,all,_⟩ := c n (List.mem_range.mpr inside)
  refine ⟨lib,mem,name,fun a ha origin => ?_⟩
  obtain ⟨i,_,_,fits,d,hd,nm,ver,info,len,at_,src,back⟩ := all a ha origin
  refine ⟨i,d,by simpa using hd,nm,ver,info,len,at_,(selected_iff ..).mp src,(selected_iff ..).mp back,fun calls k hk => ?_⟩
  have effect := Runtime.effect g.safe (mapped (root::g.libs)) calls _ cell
  simp only [Runtime.Cell.size,content,Nat.min_self] at effect
  have bound := Nat.lt_of_lt_of_le hk fits
  rw [at_,origin.2.1,← Relr.Store.read_at (Runtime.loaded _ _ _) _ x.plan.copies[n]!.size k (by simpa using bound),
    ← Relr.Store.read_at (relocated _ _) _ x.plan.copies[n]!.size k (by simpa using bound)]
  simp only [effect]

/-- Two copies share storage exactly if they are of the same variable of the same library. -/
theorem same_storage (c : Copied x root g.libs g.batches.flatten) (one : n < x.plan.copies.size) (two : m < x.plan.copies.size) :
    ∃ a ∈ g.libs, ∃ b ∈ g.libs, a.dir.soname = letters x.plan.link.source.libraries[x.plan.copies[n]!.library]!.soname ∧
      b.dir.soname = letters x.plan.link.source.libraries[x.plan.copies[m]!.library]!.soname ∧
      (x.copyAddr n = x.copyAddr m ↔ a.dir.soname = b.dir.soname ∧ a.src.bias+x.plan.copies[n]!.value = b.src.bias+x.plan.copies[m]!.value) := by
  obtain ⟨_,pos,_,a,ha,na,ca,⟨r,hr,ra,lo,hi⟩,⟨q,_,_,_,src,lt⟩,_,rows⟩ := c n (List.mem_range.mpr one)
  obtain ⟨_,pos',_,b,hb,nb,cb,⟨s,hs,sb,l,h⟩,_,all,_⟩ := c m (List.mem_range.mpr two)
  refine ⟨a,ha,b,hb,na,nb,fun eq => ?_,fun ⟨same,addr⟩ => ?_⟩
  · have cell := uniqueCell (of_decide_eq_true ((Bool.and_eq_true _ _).mp g.safe).1) ca cb (by simp [eq])
    have addr : a.src.bias+x.plan.copies[n]!.value = b.src.bias+x.plan.copies[m]!.value := by
      simp only [Runtime.Cell.mk.injEq,Runtime.Action.copy.injEq] at cell
      exact cell.2.1
    have separate := g.separate
    simp only [Runtime.separate,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at separate
    have part : ∀ {t}, t ∈ Runtime.spans g.libs → t ∈ Runtime.spans ([] ++ root::g.libs) := fun ht => by
      simp only [List.nil_append,Runtime.spans,List.flatMap_cons]
      exact List.mem_append_right _ ht
    have pair := (separate r (part hr)).2 s (part hs)
    have owner : r.1 = s.1 := by
      change (r.1 = s.1 ∨ r.2.2 ≤ s.2.1) ∨ s.2.2 ≤ r.2.1 at pair
      rcases pair with (e|gap)|gap
      · exact e
      · omega
      · omega
    exact ⟨ra.symm.trans (owner.trans sb),addr⟩
  · obtain ⟨e,he,origin,_,_,d,_,_,_,_,_,p,_,back⟩ := rows q.index (List.mem_range.mpr lt) src
    obtain ⟨_,_,_,_,d',_,_,_,_,_,p',_,back'⟩ := all e he (by rw [← same,← addr]; exact origin)
    have eq := congrArg Relr.Dynamic.Symbol.addr (Option.some.inj (back.symm.trans back'))
    omega

/-- Different variables do not overlap. -/
theorem disjoint (c : Copied x root g.libs g.batches.flatten) (one : n < x.plan.copies.size) (two : m < x.plan.copies.size)
    (other : x.copyAddr n ≠ x.copyAddr m) :
    x.copyAddr n+x.plan.copies[n]!.size ≤ x.copyAddr m ∨ x.copyAddr m+x.plan.copies[m]!.size ≤ x.copyAddr n := by
  obtain ⟨_,_,_,_,_,_,ca,_⟩ := c n (List.mem_range.mpr one)
  obtain ⟨_,_,_,_,_,_,cb,_⟩ := c m (List.mem_range.mpr two)
  have safe := g.safe
  simp only [Runtime.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at safe
  have gap := (safe.2 _ ca _ cb).resolve_left (by simp only; omega)
  simp only [Runtime.Cell.size,Nat.min_self] at gap
  omega

end Copied

/-- The link's own references to the variable are to the copy. -/
theorem Image.symbol_copied {x : Image} {k : Key} {l i n : Nat} (from_ : x.plan.place k = .shared l i) (dynamic : x.plan.dynamic k = true)
    (at_ : x.plan.copyAt[(l,x.plan.link.source.libraries[l]!.symbols[i]!.value)]? = some n)
    (data : x.resolverAt[k]? = none ∧ x.plan.canonical.contains k = false) : x.symbol k = x.copyAddr n := by
  simp [Image.symbol,data.1,data.2,dynamic,from_,at_]

/-- A planned program, read again as `root`, with its libraries and copies. -/
structure WithCopies (x : Image) (b : ByteArray) (libraries : List Relr.Dynamic.Source) (main : Option Nat) (root : Mixed.Image) where
  sound : Sound x b
  decoded : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<main>")⟩ = .ok root
  group : Extended.Group (x.object root.dir.soname libraries) main root LinkReference.Dynamic.Resolver.Execution.initial
  copied : Copied x root group.libs group.batches.flatten

def withCopies (x : Image) (b : ByteArray) (libraries : List Relr.Dynamic.Source) (libc : Bool) :
    Result (Σ root, WithCopies x b libraries (if libc then some 0 else none) root) := do
  let sound ← x.audit b
  match read : Mixed.image ⟨b,0,some (LinkReference.Dynamic.ascii "<main>")⟩ with
  | .error e => throw e
  | .ok root =>
    let g ← LinkReference.Dynamic.Extended.group (x.object root.dir.soname libraries) _ root _
    let copied ← CoreLink.need _ "unexpected copy of library data"
    return ⟨root,sound.down,read,g,copied.down⟩

end SystemLink
