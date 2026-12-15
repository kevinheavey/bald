import DynSelectImage
import DynFlowInput

/-! Direct strong, regular demands preceding the shared objects.
No intervening definitions, archives, forced inputs or weak demands. -/
namespace Relr.Dynamic.Select
open Elf Flow.Input

def reference (b : ByteArray) (data syms names : Section) (lld : Bool) (r : Rel) :
    Except String Query := do
  let p := syms.off + r.sym*24
  need (r.sym > 0 && (r.sym+1)*24 ≤ syms.size && r.kind == 1 && r.addend == 0 &&
    r.offset+8 ≤ data.size) "expected in-range R_X86_64_64 reference"
  need (number b (p+4) 1 == 16 && number b (p+5) 1 == 0 && number b (p+6) 2 == 0 &&
    number b (p+8) 8 == 0) "expected default-visible global undefined symbol"
  let name ← Dir.nameAt b names.table (number b p 4)
  need (!name.isEmpty) "empty symbol name"
  return ⟨name,lld,true,0,none⟩

def queries (b : ByteArray) (lld : Bool) : Except String (List Query) := do
  let ss ← sections b true
  let data ← find ss ".data" 1
  let rela ← find ss ".rela.data" 4
  let syms ← find ss ".symtab" 2
  let names ← find ss ".strtab" 3
  need (rela.info == data.idx && rela.link == syms.idx && syms.link == names.idx &&
    rela.stride == 24 && syms.stride == 24 && rela.size%24 == 0 && syms.size%24 == 0)
    "invalid ET_REL links"
  ((List.range (rela.size/24)).map (relAt b rela)).mapM (reference b data syms names lld)

private theorem passed {t : Bool} {err : String} {x : Unit} (h : need t err = .ok x) : t := by
  cases t
  · cases h
  · rfl

theorem source (b : ByteArray) (data syms names : Section) (lld : Bool) (r : Rel) (q : Query)
    (h : reference b data syms names lld r = .ok q) :
    let p := syms.off + r.sym*24
    r.kind = 1 ∧ r.offset+8 ≤ data.size ∧ (r.sym+1)*24 ≤ syms.size ∧
    number b (p+4) 1 = 16 ∧ number b (p+6) 2 = 0 ∧
    Dir.StringAt b names.table (number b p 4) q.name ∧
    q.lld = lld ∧ q.strong ∧ q.original = none := by
  unfold reference at h
  obtain ⟨_,hr,h⟩ := Dir.bound h
  obtain ⟨_,hs,h⟩ := Dir.bound h
  obtain ⟨_,hn,h⟩ := Dir.bound h
  obtain ⟨_,_,h⟩ := Dir.bound h
  cases h
  have a := passed hr
  have c := passed hs
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a c
  exact ⟨a.1.1.2,a.2,a.1.1.1.2,c.1.1.1,c.1.2,Dir.name_sound hn,rfl,rfl,rfl⟩

def mark (ds : List Library) (qs : List Query) (asNeeded : Bool) (x : Library) : Library :=
  { x with used := !asNeeded || qs.any (fun q => (resolve ds q).any fun hit => hit.1.id == x.id) }

def direct (ds : List Library) (qs : List Query) (asNeeded : Bool) :=
  retained (ds.map (mark ds qs asNeeded))

theorem needed (ds : List Library) (qs : List Query) (x : Library) :
    (mark ds qs true x).used ↔
    ∃ q ∈ qs, ∃ d s, d.id = x.id ∧ definition d q.name = some s ∧
      ∃ pre post, ds = pre ++ d :: post ∧ ∀ y ∈ pre, definition y q.name = none := by
  simp only [mark, Bool.not_true, Bool.false_or,List.any_eq_true]
  constructor
  · rintro ⟨q,hq,h⟩
    cases e : resolve ds q with
    | none => simp [e] at h
    | some pair =>
      obtain ⟨d,s⟩ := pair
      exact ⟨q,hq,d,s,by simpa [e] using h,(winner ds q d s).mp e⟩
  · rintro ⟨q,hq,d,s,eq,h⟩
    exact ⟨q,hq,by simp [(winner ds q d s).mpr h,eq]⟩

theorem keep_winner {pre post : List Library} {d : Library} {q : Query} {s : Export}
    (qs : List Query) (mode : Bool) (mem : q ∈ qs)
    (distinct : ∀ x ∈ pre, x.soname ≠ d.soname)
    (hit : resolve (pre ++ d::post) q = some (d,s)) :
    (direct (pre ++ d::post) qs mode).find? (fun x => x.soname == d.soname) =
      some { d with used := true } := by
  let ds := pre ++ d::post
  have used : (mark ds qs mode d).used := by
    have h : qs.any (fun k => (resolve ds k).any (fun pair => pair.1.id == d.id)) :=
      List.any_eq_true.mpr ⟨q,mem,by simp [ds,hit]⟩
    simp [mark,h]
  have miss : (pre.map (mark ds qs mode)).find? (fun x => x.used && x.soname == d.soname) =
      none := by
    apply List.find?_eq_none.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [mark,distinct a ha]
  unfold direct
  rw [first]
  change ((pre ++ d::post).map (mark ds qs mode)).find? _ = _
  rw [List.map_append,List.find?_append,miss,List.map_cons]
  have eq : mark ds qs mode d = { d with used := true } := by
    unfold mark at used ⊢
    dsimp only at used
    rw [used]
  simp [eq]

end Relr.Dynamic.Select
