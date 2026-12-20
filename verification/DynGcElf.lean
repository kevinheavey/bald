import DynGc
import DynFlowInput

/-! Physical GC inputs and the bridge to the production two-stage certificate. -/
namespace Relr.Dynamic.Gc
open Elf Flow.Input

def node (file sec : Nat) := file * 2^32 + sec

theorem node_eq {f i g j : Nat} (hi : i < 2^32) (hj : j < 2^32) :
    node f i = node g j ↔ f = g ∧ i = j := by unfold node; omega

structure Sym where
  name : NameBytes
  bind : Nat
  visibility : Nat
  shndx : Nat
  deriving Repr, DecidableEq

def symAt (b : ByteArray) (syms strs : Section) (i : Nat) : Except String Sym := do
  let p := syms.off + i*24
  let name ← Dir.nameAt b strs.table (number b p 4)
  return ⟨name,number b (p+4) 1 / 16,number b (p+5) 1 % 4,number b (p+6) 2⟩

theorem symFields {b : ByteArray} {syms strs : Section} {i : Nat} {s : Sym}
    (ok : symAt b syms strs i = .ok s) :
    let p := syms.off + i*24
    Dir.StringAt b strs.table (number b p 4) s.name ∧
    s.bind = number b (p+4) 1 / 16 ∧ s.visibility = number b (p+5) 1 % 4 ∧
    s.shndx = number b (p+6) 2 := by
  unfold symAt at ok
  obtain ⟨_,hn,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨Dir.name_sound hn,rfl,rfl,rfl⟩

structure UnitFile where
  id : Nat
  b : ByteArray
  headers : List Section
  symbols : List Sym

def readUnit (b : ByteArray) (id : Nat) (input : Bool) : Except String UnitFile := do
  let ss ← sections b input
  let sym ← find ss ".symtab" 2
  let names ← find ss ".strtab" 3
  need (sym.stride == 24 && sym.size%24 == 0 && names.idx == sym.link &&
    (ss.all fun s => s.kind != 4 || (s.stride == 24 && s.size%24 == 0 &&
      (!input || (s.info < ss.length && s.link == sym.idx))))) "invalid symbol/relocation layout"
  let rows ← (List.range (sym.size/24)).mapM (symAt b sym names)
  return ⟨id,b,ss,rows⟩

def flags (o : UnitFile) (s : Section) :=
  number o.b (number o.b 40 8 + s.idx*64 + 8) 8

def allocated (o : UnitFile) (s : Section) := (flags o s).testBit 1

def source (o : UnitFile) (s : Section) := allocated o s || (flags o s).testBit 7 ||
  (s.kind == 7 && !(flags o s).testBit 9)

def one (n : NameBytes) (p : String) :=
  n == string p || (string (p ++ ".")).isPrefixOf n

def members (o : UnitFile) (s : Section) :=
  (List.range (s.size/4-1)).map fun i => number o.b (s.off+4+i*4) 4

def companion (o : UnitFile) (s : Section) :=
  o.headers.any fun g => g.kind == 17 && (members o g).contains s.idx &&
    (members o g).any fun i => o.headers[i]?.any (allocated o)

def eligible (o : UnitFile) (s : Section) :=
  if allocated o s then !one s.name ".eh_frame" && s.name != string ".sframe"
  else companion o s

def pin (lld : Bool) (o : UnitFile) (s : Section) :=
  let n := s.name
  let f := flags o s
  source o s && !(f.testBit 31) &&
    (!lld || allocated o s || (s.kind == 7 && n == string ".note.stapsdt")) &&
    (f.testBit 21 || (!f.testBit 7 && n == string "__patchable_function_entries") ||
    (s.kind == 7 && !f.testBit 9 && !f.testBit 7) ||
    (lld && [14,15,16].contains s.kind) ||
    [".init",".fini",".jcr"].any (fun m => n == string m) || one n ".init_array" ||
    (!lld && (one n ".fini_array" || n == string ".preinit_array")) ||
    [".ctors",".dtors"].any (fun m => if lld then (string m).isPrefixOf n else one n m))

structure Def where
  sym : Sym
  target : Nat
  deriving Repr, DecidableEq

def defs (os : List UnitFile) : List Def :=
  os.flatMap fun o => o.symbols.filterMap fun s =>
    if s.bind != 0 && s.shndx != 0 && s.shndx < o.headers.length then
      some ⟨s,node o.id s.shndx⟩ else none

def lookup (ds : List Def) (n : NameBytes) :=
  (ds.find? (fun d => d.sym.name == n && d.sym.bind != 2)).orElse fun _ =>
    ds.find? (fun d => d.sym.name == n)

theorem preferred {ds : List Def} {n : NameBytes} {d : Def}
    (hit : lookup ds n = some d)
    (strong : ∃ a ∈ ds, a.sym.name = n ∧ a.sym.bind ≠ 2) :
    d.sym.name = n ∧ d.sym.bind ≠ 2 ∧ ∃ pre post, ds = pre ++ d::post ∧
      ∀ x ∈ pre, x.sym.name = n → x.sym.bind = 2 := by
  unfold lookup at hit
  cases h : ds.find? (fun d => d.sym.name == n && d.sym.bind != 2) with
  | none =>
    obtain ⟨a,ha,e,w⟩ := strong
    exact False.elim (List.find?_eq_none.mp h a ha (by simp [e,w]))
  | some a =>
    simp [h,Option.orElse] at hit
    subst d
    obtain ⟨f,pre,post,e,p⟩ := List.find?_eq_some_iff_append.mp h
    simp at f p
    exact ⟨f.1,f.2,pre,post,e,fun x hx eq => (p x hx).resolve_left (not_not_intro eq)⟩

def resolve (ds : List Def) (o : UnitFile) (i : Nat) : Option Nat := do
  let sym ← o.symbols[i]?
  if sym.bind == 0 then
    if sym.shndx != 0 && sym.shndx < o.headers.length then
      return node o.id sym.shndx
    else none
  else (lookup ds sym.name).map Def.target

def ordinary (o : UnitFile) (s : Section) :=
  source o s && !one s.name ".eh_frame" && s.name != string ".sframe"

/-- DWARF32 records in an .eh_frame section. Each id field is relative to the
CIE except for a CIE's own zero identifier. -/
def frames (o : UnitFile) (s : Section) : Nat → Nat → List (Nat × Nat × Nat)
  | 0,_ => []
  | fuel+1,p =>
    let size := number o.b (s.off+p) 4
    let last := p+4+size
    if p+4 ≤ s.size && 4 ≤ size && size < 0xffffffff && last ≤ s.size then
      (p,last,number o.b (s.off+p+4) 4) :: frames o s fuel last
    else []

def frameEdges (ds : List Def) (o : UnitFile) (r : Section) : List (Nat × Nat) :=
  if r.kind != 4 then [] else
  match o.headers[r.info]? with
  | none => []
  | some s =>
    if !one s.name ".eh_frame" then [] else
    let fs := frames o s (s.size/8+1) 0
    let rs := ((List.range (r.size/24)).map (relAt o.b r)).mergeSort (fun a b => a.offset ≤ b.offset)
    let between := fun (lo hi : Nat) => rs.filter fun e => lo ≤ e.offset && e.offset < hi
    fs.flatMap fun (lo,hi,id) =>
      if id == 0 then [] else
      match between lo hi with
      | [] => []
      | pc::rest =>
        match resolve ds o pc.sym with
        | none => []
        | some func =>
          let cie := fs.find? fun (p,_,tag) => tag == 0 && p + id == lo+4
          let more := cie.toList.flatMap fun (p,q,_) => between p q
          (rest ++ more).filterMap fun e => (resolve ds o e.sym).map fun dst => (func,dst)

def relocations (ds : List Def) (o : UnitFile) (r : Section) : List (Nat × Nat) :=
  if r.kind != 4 then [] else
  match o.headers[r.info]? with
  | none => []
  | some s =>
    if !ordinary o s then [] else
    (List.range (r.size/24)).filterMap fun i =>
      let e := relAt o.b r i
      if !allocated o s && e.kind == 0 then none else
      (resolve ds o e.sym).map fun t => (node o.id s.idx,t)

theorem physicalEdge {ds : List Def} {o : UnitFile} {r : Section} {x y : Nat}
    (h : (x,y) ∈ relocations ds o r) :
    r.kind = 4 ∧ ∃ s i, o.headers[r.info]? = some s ∧ ordinary o s ∧ x = node o.id s.idx ∧
      i < r.size/24 ∧ resolve ds o (number o.b (r.off+i*24+12) 4) = some y := by
  unfold relocations at h
  split at h
  · contradiction
  rename_i kind
  simp at kind
  cases hr : o.headers[r.info]? with
  | none => simp [hr] at h
  | some s =>
    by_cases hs : ordinary o s
    · simp only [hr,hs,Bool.not_true,Bool.false_eq_true,ite_false,List.mem_filterMap,
        List.mem_range] at h
      obtain ⟨i,hi,k⟩ := h
      split at k
      · contradiction
      · simp at k
        exact ⟨kind,s,i,rfl,hs,k.2.symm,hi,k.1⟩
    · simp [hr,hs] at h

def ring (o : UnitFile) (s : Section) : List (Nat × Nat) :=
  if s.kind != 17 then [] else
  let members := (members o s).map (node o.id)
  members.zip (members.drop 1 ++ members.take 1)

def links (o : UnitFile) : List (Nat × Nat) :=
  o.headers.filterMap fun s =>
    if (flags o s).testBit 7 && s.link > 0 && s.link < o.headers.length then
      some (node o.id s.link,node o.id s.idx) else none

def entries (os : List UnitFile) (p : UnitFile → Section → Bool) : List Nat :=
  os.flatMap fun o => o.headers.filterMap fun s => if p o s then some (node o.id s.idx) else none

structure Policy where
  lld : Bool
  exports : Bool
  named : List NameBytes
  markers : Bool

def markerEdges (os : List UnitFile) (p : Policy) (o : UnitFile) (r : Section) :
    List (Nat × Nat) :=
  if !p.markers || r.kind != 4 then [] else
  match o.headers[r.info]? with
  | none => []
  | some s =>
    if !ordinary o s then [] else
    (List.range (r.size/24)).flatMap fun i =>
      let rel := relAt o.b r i
      match o.symbols[rel.sym]? with
      | none => []
      | some sym =>
        if sym.bind == 0 || sym.shndx != 0 || (lookup (defs os) sym.name).isSome then [] else
        let hits := entries os fun obj sectionRow =>
          allocated obj sectionRow && !(flags obj sectionRow).testBit 7 &&
          ["__start_","__stop_"].any (fun key => sym.name == string key ++ sectionRow.name)
        hits.map fun y => (node o.id s.idx,y)


def requested (ds : List Def) (p : Policy) :=
  p.named.filterMap fun n => (lookup ds n).map Def.target

def publicDefs (ds : List Def) (p : Policy) :=
  ds.filterMap fun d => if p.exports && [0,3].contains d.sym.visibility &&
    lookup ds d.sym.name == some d then some d.target else none

def derive (os : List UnitFile) (p : Policy) : Graph :=
  let ds := defs os
  ⟨entries os (pin p.lld) ++ requested ds p ++ publicDefs ds p,
    os.flatMap fun o => (o.headers.flatMap (relocations ds o)) ++ (o.headers.flatMap (ring o)) ++
      links o ++ (o.headers.flatMap (frameEdges ds o)) ++ (o.headers.flatMap (markerEdges os p o))⟩

theorem namedRoot {os : List UnitFile} {p : Policy} {n : NameBytes}
    (h : n ∈ p.named) {d : Def} (found : lookup (defs os) n = some d) :
    Reach (derive os p) d.target := by
  apply Reach.root
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨n,h,by simp [found]⟩

theorem exported {os : List UnitFile} {p : Policy} (exports : p.exports) {d : Def}
    (hd : d ∈ defs os) (vis : d.sym.visibility = 0 ∨ d.sym.visibility = 3)
    (found : lookup (defs os) d.sym.name = some d) : Reach (derive os p) d.target := by
  apply Reach.root
  apply List.mem_append_right
  exact List.mem_filterMap.mpr ⟨d,hd,by simp [exports,found,vis]⟩

def matchesInput (os : List UnitFile) (p : Policy) (s : Snapshot) :=
  let g := derive os p
  same s.nodes (entries os fun _ _ => true) &&
  same s.eligible (entries os eligible) && s.prior.isEmpty &&
  same s.links (os.flatMap links) &&
  same (s.early.roots ++ s.late.roots) g.roots &&
  same (s.early.edges ++ s.late.edges) g.edges &&
  same s.late.edges g.edges

theorem agrees {os : List UnitFile} {p : Policy} {s : Snapshot}
    (ok : matchesInput os p s) (x : Nat) :
    Reach (combined s) x ↔ Reach (derive os p) x := by
  simp only [matchesInput,Bool.and_eq_true,same_iff] at ok
  obtain ⟨⟨⟨_,roots⟩,edges⟩,final⟩ := ok
  have early : ∀ y ∈ mark s.early, Reach (derive os p) y := by
    intro y hy
    exact least ⟨fun _ h => .root ((roots _).mp (List.mem_append_left _ h)),
      fun _ _ r h => .edge r ((edges _).mp (List.mem_append_left _ h))⟩ ((fixed _).2 _ |>.mp hy)
  constructor
  · apply least
    refine ⟨?_,fun _ _ r h => .edge r ((final _).mp h)⟩
    intro y hy
    rcases List.mem_append.mp hy with a|b
    · exact early y a
    · exact .root ((roots _).mp (List.mem_append_right _ b))
  · apply least
    refine ⟨?_,fun _ _ r h => .edge r ((final _).mpr h)⟩
    intro y hy
    rcases List.mem_append.mp ((roots _).mpr hy) with a|b
    · exact .root (List.mem_append_left _ ((fixed _).2 _ |>.mpr (.root a)))
    · exact .root (List.mem_append_right _ b)

def deadGraph (os : List UnitFile) (p : Policy) : Graph :=
  let live := mark (derive os p)
  ⟨(entries os eligible).filter (fun x => !live.contains x),os.flatMap links⟩

theorem masks {os : List UnitFile} {p : Policy} {s : Snapshot}
    (cert : accept s) (ok : matchesInput os p s) (x : Nat) :
    (x ∈ s.live ↔ Reach (derive os p) x) ∧
    (x ∈ s.swept ↔ x ∈ entries os eligible ∧ ¬ Reach (derive os p) x) ∧
    (x ∈ s.discarded ↔ Reach (deadGraph os p) x) := by
  have c := certificate cert
  have alive := fun x => (c.alive x).trans (agrees ok x)
  have agree := agrees ok
  simp only [matchesInput,Bool.and_eq_true,same_iff,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,el⟩,prior⟩,lk⟩,_⟩,_⟩,_⟩ := ok
  have sw : ∀ y, y ∈ sweep s ↔ y ∈ entries os eligible ∧ ¬ Reach (derive os p) y := by
    intro y; simp [sweep,prior,el,alive]
  have dead : ∀ y, y ∈ sweep s ↔ y ∈ (deadGraph os p).roots := by
    intro y
    simp [deadGraph,sw,(fixed _).2]
  refine ⟨alive x,?_,?_⟩
  · exact (c.swept x).trans (by simp [prior,el,agree])
  · rw [c.dropped]
    constructor
    · exact least ⟨fun _ e => .root ((dead _).mp e),fun _ _ h e => .edge h ((lk _).mp e)⟩
    · exact least ⟨fun _ e => .root ((dead _).mpr e),fun _ _ h e => .edge h ((lk _).mpr e)⟩

def inFile (output : UnitFile) (n : NameBytes) :=
  output.symbols.any fun s => s.name == n && s.shndx > 0 && s.shndx < output.headers.length

def checkedDefs (os : List UnitFile) :=
  let ds := defs os
  let candidates := entries os eligible
  ds.filter fun d => lookup ds d.sym.name == some d && candidates.contains d.target

def publish (os : List UnitFile) (output : UnitFile) (s : Snapshot) :=
  (checkedDefs os).all fun d => inFile output d.sym.name == !(s.discarded.contains d.target)

theorem publication {os : List UnitFile} {p : Policy} {s : Snapshot} {output : UnitFile}
    (cert : accept s) (ok : matchesInput os p s) (pub : publish os output s)
    {d : Def} (h : d ∈ checkedDefs os) :
    (∃ sym ∈ output.symbols, sym.name = d.sym.name ∧ 0 < sym.shndx ∧
      sym.shndx < output.headers.length) ↔ ¬ Reach (deadGraph os p) d.target := by
  have test := eq_of_beq (List.all_eq_true.mp pub d h)
  have eq := congrArg (· = true) test
  simpa [inFile,and_assoc,(masks cert ok _).2.2] using Iff.of_eq eq

/-- A fresh discovery can be emitted only once, after an immediate predecessor
or as a root. Read the observed order from last event to first. -/
def justified (g : Graph) : List Nat → Bool
  | [] => true
  | x::xs => !xs.contains x && (g.roots.contains x ||
      g.edges.any (fun e => e.2 == x && xs.contains e.1)) && justified g xs

theorem causal {g : Graph} {xs : List Nat} (ok : justified g xs) : History g xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    simp [justified,List.any_eq_true] at ok
    obtain ⟨⟨h,r⟩,rest⟩ := ok
    apply History.discover (ih rest) h
    rcases r with root | ⟨a,b,mem,rfl,src⟩
    · exact .inl root
    · exact .inr ⟨a,src,mem⟩

def validate (os : List UnitFile) (p : Policy) (output : UnitFile) (s : Snapshot) :=
  accept s && matchesInput os p s && justified (derive os p) s.transitions.reverse &&
    publish os output s

theorem verified {os : List UnitFile} {p : Policy} {s : Snapshot} {output : UnitFile}
    (ok : validate os p output s) :
    History (derive os p) s.transitions.reverse ∧
    (∀ x, x ∈ s.transitions ↔ Reach (derive os p) x) ∧
    (∀ x, x ∈ s.discarded ↔ Reach (deadGraph os p) x) ∧
    ∀ d ∈ checkedDefs os,
      (∃ sym ∈ output.symbols, sym.name = d.sym.name ∧ 0 < sym.shndx ∧
        sym.shndx < output.headers.length) ↔ ¬ Reach (deadGraph os p) d.target := by
  simp only [validate,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨cert,graph⟩,events⟩,pub⟩ := ok
  exact ⟨causal events,fun x => ((certificate cert).marked x).trans (agrees graph x),
    fun x => (masks cert graph x).2.2,fun _ hd => publication cert graph pub hd⟩

private theorem sourceRows {α β : Type} {f : α → Except String β}
    {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys)
    {y : β} (m : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at h; cases h; contradiction
  | cons a as ih =>
    rw [List.mapM_cons] at h
    obtain ⟨u,hu,h⟩ := Dir.bound h
    obtain ⟨us,hus,h⟩ := Dir.bound h
    cases h
    rcases List.mem_cons.mp m with h|h
    · subst u; exact ⟨a,by simp,hu⟩
    · obtain ⟨z,hz,hf⟩ := ih hus h
      exact ⟨z,List.mem_cons_of_mem _ hz,hf⟩

def Physical (b : ByteArray) (o : UnitFile) (s : Sym) :=
  o.b = b ∧ ∃ syms strs i, find o.headers ".symtab" 2 = .ok syms ∧
    find o.headers ".strtab" 3 = .ok strs ∧ i < syms.size/24 ∧
    let pos := syms.off + i*24
    Dir.StringAt b strs.table (number b pos 4) s.name ∧
      s.bind = number b (pos+4) 1 / 16 ∧ s.visibility = number b (pos+5) 1 % 4 ∧
      s.shndx = number b (pos+6) 2

theorem provenance {b : ByteArray} {file : Nat} {input : Bool} {o : UnitFile}
    (read : readUnit b file input = .ok o) {s : Sym} (h : s ∈ o.symbols) : Physical b o s := by
  unfold readUnit at read
  obtain ⟨ss,_,read⟩ := Dir.bound read
  obtain ⟨syms,hs,read⟩ := Dir.bound read
  obtain ⟨names,hn,read⟩ := Dir.bound read
  obtain ⟨_,_,read⟩ := Dir.bound read
  obtain ⟨_,rows,read⟩ := Dir.bound read
  cases read
  obtain ⟨i,hi,hit⟩ := sourceRows rows h
  exact ⟨rfl,syms,names,i,hs,hn,List.mem_range.mp hi,symFields hit⟩

theorem physicalOutput {os : List UnitFile} {p : Policy} {s : Snapshot} {output : UnitFile}
    {disk : ByteArray} (read : readUnit disk 0 false = .ok output)
    (ok : validate os p output s) {d : Def} (hd : d ∈ checkedDefs os) :
    (∃ sym ∈ output.symbols, sym.name = d.sym.name ∧ 0 < sym.shndx ∧
      sym.shndx < output.headers.length ∧ Physical disk output sym) ↔
    ¬ Reach (deadGraph os p) d.target := by
  rw [← (verified ok).2.2.2 d hd]
  constructor
  · rintro ⟨sym,m,n,k,bound,_⟩; exact ⟨sym,m,n,k,bound⟩
  · rintro ⟨sym,m,n,k,bound⟩; exact ⟨sym,m,n,k,bound,provenance read m⟩

end Relr.Dynamic.Gc
