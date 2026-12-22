import LinkReferenceDynamicProgram
import LinkReferenceDynamicCompareScopeProofs
import LinkReferenceDynamicAgreement
import LinkReferenceDynamicZeroProofs

/-! The two outputs may use different slots for a call and may give
a selected definition different addresses. Relate the dispatch or
memory read at the exact site reached by each input, in both layouts. -/
namespace LinkReference.Dynamic.Publication.Program
open Relr.Dynamic Relr.Elf Compare

variable {j k : Job} {b d : ByteArray} {libs : List InputFile} {o : Dso}
  {g : Group k d} {u : Use} {r : Relr.Dynamic.Request} {i : Nat}

theorem loaderFlags (a : Certificate j b libs) :
    j.output.loader.Matches a.left.main.dir j.startup.isSome ∧
    j.output.loader.Matches a.right.main.dir j.startup.isSome :=
  ⟨a.lean.options.2.1,a.native.options.2.1⟩

theorem routed (a : Publication j o) (row : (uses j)[i]? = some u) :
    ∃ r, a.rows[i]? = some r ∧ route j o (fetch o o.mem) u = .ok r :=
  (Dir.mapped a.decoded).2 i u row

theorem origin (a : Publication j o) (site : r ∈ o.rs) :
    ∃ (i : Nat) (u : Use), (uses j)[i]? = some u ∧ a.rows[i]? = some r ∧
      route j o (fetch o o.mem) u = .ok r := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_eraseDups.mp (a.covered.mem_iff.mpr site))
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have size := (Dir.mapped a.decoded).1
  have n : i < (uses j).length := by omega
  obtain ⟨q,hq,h⟩ := routed a (List.getElem?_eq_getElem n)
  rw [hi] at hq
  cases hq
  exact ⟨i,_,List.getElem?_eq_getElem n,hi,h⟩

def Path (j : Job) (g : Group k d) (u : Use) (r : Relr.Dynamic.Request) :=
  r ∈ g.main.rs ∧ ∀ history,
    let code := fetch g.main (g.after g.main history).mem
    fieldAddress j g.main code u = .ok r.site ∧ Follows j g.main code u r

theorem path (ok : route j g.main (fetch g.main g.main.mem) u = .ok r) :
    Path j g u r := by
  unfold route at ok
  obtain ⟨p,addr,ok⟩ := Dir.bound ok
  split at ok <;> try contradiction
  rename_i w found
  split at ok <;> try contradiction
  rename_i follows
  cases ok
  refine ⟨List.mem_of_find?_eq_some found,fun h => ?_⟩
  have same := List.find?_some found
  have pos : r.site = p := eq_of_beq same
  rw [fetchAfter g h]
  exact ⟨pos.symm ▸ addr,follows⟩

def Delivered (j : Job) (g : Group k d) (u : Use) (r : Relr.Dynamic.Request)
    (result : Option Scope.Outcome) :=
  Path j g u r ∧ (
    (∃ n x, u.sym = some n ∧ 0 < n ∧ Row j g.main n (ordinal j g.main n) ∧
      r.expr.ref = g.main.symbols[ordinal j g.main n]? ∧
      result = some x ∧ Scope.Binds g g.main r x) ∨
    (result = none ∧ ∃ name off base size,
      u.localTarget = some (name,off) ∧ off < size ∧
      ∀ h, start j g.main (fetch g.main (g.after g.main h).mem) name = some (base,size) ∧
        peek 8 (g.after g.main h).mem r.site = (g.main.src.bias + (base+off)) % 2^64))

theorem delivered (a : Publication j g.main) (ready : g.objects.all (bindNow g.objects))
    (ok : route j g.main (fetch g.main g.main.mem) u = .ok r) :
    Delivered j g u r (observation g r) := by
  have p := path (g := g) ok
  refine ⟨p,?_⟩
  have f := (p.2 []).2.2
  rw [fetchAfter g []] at f
  split at f
  · rename_i n sym _
    obtain ⟨nz,hi,eq,yes⟩ := f
    obtain ⟨s,ref⟩ := Option.isSome_iff_exists.mp yes
    exact .inl ⟨n,_,sym,Nat.pos_of_ne_zero nz,published a.table hi,eq,
      by simp [observation,ref],Scope.bound ready (rootInScope g) p.1 ref⟩
  · rename_i name off _ target
    obtain ⟨⟨base,size⟩,hit,lt,add⟩ := f
    have addr : start j g.main (fetch g.main g.main.mem) name = some (base,size) := by
      simpa using hit
    right
    obtain ⟨site,e⟩ := r
    cases e <;> try contradiction
    all_goals
      have same := Option.some.inj add
      refine ⟨rfl,name,off,base,size,target,lt,fun h => ?_⟩
      rw [fetchAfter g h]
      have live := (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 h).1
      exact ⟨addr,by rw [← same]; exact live.rows _ p.1⟩
  · contradiction

theorem joint (a : Certificate j b libs) (row : (uses j)[i]? = some u) :
    ∃ r s x, a.lean.rows[i]? = some r ∧ a.native.rows[i]? = some s ∧
      Delivered j a.left u r x ∧ Delivered j a.right u s x := by
  obtain ⟨r,hr,l⟩ := routed a.lean row
  obtain ⟨s,hs,m⟩ := routed a.native row
  have eq := congrArg (fun xs => xs[i]?) a.calls
  simp only [observations,List.getElem?_map,hr,hs,Option.map_some,Option.some.injEq] at eq
  exact ⟨r,s,_,hr,hs,delivered a.lean a.ready.1 l,eq.symm ▸ delivered a.native a.ready.2 m⟩

/-- Include every plain byte in the comparison, whether it occurs in
a function, an initialized object, alignment padding or a zero tail. -/
def SourceByte (p : Piece) (i : Nat) :=
  if p.label = ".bss" then some 0 else p.content[i]?

theorem literal (a : Publication j g.main) {p : Piece} (hp : p ∈ pieces j)
    (lt : i < p.sec.size) (plain : relocated j p.label i = false) :
    ∃ base, ∀ h, start j g.main (fetch g.main (g.after g.main h).mem) p.label =
        some (base,p.sec.size) ∧
      SourceByte p i = some ((g.after g.main h).mem (base+i)) := by
  obtain ⟨⟨base,n⟩,pos,eq,body⟩ := a.mapped.2.2.2.1 p hp
  change n = p.sec.size at eq
  subst n
  refine ⟨base,fun h => ?_⟩
  rw [fetchAfter g h]
  refine ⟨by simpa using pos,?_⟩
  unfold SourceByte
  split at body
  · rename_i bss
    rw [ite_eq_left bss,(zeroAfter g body h lt).2.2]
  · rename_i file
    obtain ⟨away,read⟩ := body.2 i (List.mem_range.mpr lt) plain
    have live := (((Lazy.group_sound g).2.2 _ (rootInScope g)).2.2.2.2 h).1
    rw [ite_eq_right file,live.outside _ away]
    exact read

theorem sameByte (a : Certificate j b libs) {p : Piece} (hp : p ∈ pieces j)
    (lt : i < p.sec.size) (plain : relocated j p.label i = false) :
    ∃ x y, start j a.left.main (fetch a.left.main a.left.main.mem) p.label = some (x,p.sec.size) ∧
      start j a.right.main (fetch a.right.main a.right.main.mem) p.label = some (y,p.sec.size) ∧
      ∀ hs ks, (a.left.after a.left.main hs).mem (x+i) =
        (a.right.after a.right.main ks).mem (y+i) := by
  obtain ⟨x,l⟩ := literal (g := a.left) a.lean hp lt plain
  obtain ⟨y,r⟩ := literal (g := a.right) a.native hp lt plain
  refine ⟨x,y,?_,?_,fun hs ks => Option.some.inj ((l hs).2.symm.trans (r ks).2)⟩
  · simpa only [fetchAfter] using (l []).1
  · simpa only [fetchAfter] using (r []).1

theorem protectedPages (a : Publication j g.main) (yes : j.output.relro) :
    ∃ p n, Protection j g.main p n ∧ ∀ hs,
      Relr.Store.read (g.after g.main hs).mem p n =
        Relr.Store.read (g.after g.main []).mem p n := by
  have h := a.pages
  rw [Protects,ite_eq_left yes] at h
  obtain ⟨s,inside,kind,_,valid⟩ := h
  exact ⟨_,_,valid,Lazy.relro_stable g _ (rootInScope g) inside kind⟩

theorem placement (a : Publication j g.main) {e : Export} (exported : e ∈ j.exports) :
    ∃ p ∈ pieces j, e.sect = p.sec.index ∧ ∃ base,
      Compare.address g.main e = .ok base ∧
      ∀ hs, start j g.main (fetch g.main (g.after g.main hs).mem) p.label =
        some (base,p.sec.size) := by
  obtain ⟨p,hp,sect,⟨base,n⟩,ha,addr⟩ := a.mapped.2.2.2.2.1 _ exported
  obtain ⟨t,pos,eq,_⟩ := a.mapped.2.2.2.1 _ hp
  simp only [Option.mem_toList] at ha pos
  rw [ha] at pos
  cases pos
  refine ⟨p,hp,sect.symm,base,?_,fun hs => ?_⟩
  · cases x : Compare.address g.main e <;> simp [x,Except.toOption] at addr
    exact congrArg Except.ok addr
  · rw [fetchAfter g hs,ha]
    exact congrArg (fun m => some (base,m)) eq

end LinkReference.Dynamic.Publication.Program
