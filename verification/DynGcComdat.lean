import IndexedList
import DynGcElf

/-! GRP_COMDAT selection before GC. The input sequence is the selected
load order. UnitFile.id retains the original physical file index. -/
namespace Relr.Dynamic.Gc.Comdat
open Elf Flow.Input

structure Claim where
  key : NameBytes
  group : Nat
  parts : List Nat
  deriving Repr, DecidableEq

def claim (o : UnitFile) (s : Section) : Option Claim := do
  guard (s.kind == 17 && s.size ≥ 8 && s.size%4 == 0 && (number o.b s.off 4).testBit 0)
  let sym ← o.symbols[s.info]?
  guard (!sym.name.isEmpty)
  return ⟨sym.name,node o.id s.idx,(members o s).map (node o.id)⟩

def claims (os : List UnitFile) := os.flatMap fun o => o.headers.filterMap (claim o)

theorem extracted {os : List UnitFile} {c : Claim} (h : c ∈ claims os) :
    ∃ o ∈ os, ∃ s ∈ o.headers, s.kind = 17 ∧ (number o.b s.off 4).testBit 0 ∧
      ∃ sym, o.symbols[s.info]? = some sym ∧ sym.name = c.key ∧ c.group = node o.id s.idx ∧
        c.parts = (members o s).map (node o.id) := by
  obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp h
  obtain ⟨s,hs,h⟩ := List.mem_filterMap.mp h
  unfold claim at h
  simp [guard] at h
  split at h
  · rename_i e
    cases k : o.symbols[s.info]? with
    | none => simp [k] at h
    | some sym =>
      simp [k] at h
      split at h
      · contradiction
      · cases h
        exact ⟨o,ho,s,hs,e.1.1.1,by simpa using e.2,sym,k,rfl,rfl,rfl⟩
  · contradiction

def lost (seen : List NameBytes) : List Claim → List Nat
  | [] => []
  | c::cs => (if seen.contains c.key then c.parts else []) ++ lost (c.key::seen) cs

theorem duplicate (seen : List NameBytes) (cs : List Claim) (x : Nat) :
    x ∈ lost seen cs ↔ ∃ pre c post, cs = pre ++ c::post ∧ x ∈ c.parts ∧
      (c.key ∈ seen ∨ ∃ prior ∈ pre, prior.key = c.key) := by
  induction cs generalizing seen with
  | nil => simp [lost]
  | cons y ys ih =>
    rw [lost,List.mem_append,ih]
    constructor
    · rintro (h|⟨pre,c,post,e,m,prior⟩)
      · split at h
        · rename_i hkey
          exact ⟨[],y,ys,rfl,h,.inl (by simpa using hkey)⟩
        · contradiction
      · refine ⟨y::pre,c,post,by simp [e],m,?_⟩
        rcases prior with r | ⟨a,ha,hk⟩
        · rcases List.mem_cons.mp r with eq | hs
          · exact .inr ⟨y,by simp,eq.symm⟩
          · exact .inl hs
        · exact .inr ⟨a,List.mem_cons_of_mem _ ha,hk⟩
    · rintro ⟨pre,c,post,e,m,prior⟩
      cases pre with
      | nil =>
        simp at e prior
        obtain ⟨rfl,rfl⟩ := e
        exact .inl (by simpa [prior] using m)
      | cons a pre =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,eq⟩ := e
        refine .inr ⟨pre,c,post,eq,m,?_⟩
        rcases prior with p|⟨w,hw,k⟩
        · exact .inl (List.mem_cons_of_mem _ p)
        · rcases List.mem_cons.mp hw with rfl|hw
          · exact .inl (List.mem_cons.mpr (.inl k.symm))
          · exact .inr ⟨w,hw,k⟩

/-- One transfer in drop_link_order_dependents. This pass runs in input
section order. The final GC sweep performs full dependency closure. -/
def inheritLoss (xs : List Nat) (edge : Nat × Nat) :=
  if xs.contains edge.1 then edge.2::xs else xs

def prior (os : List UnitFile) := (os.flatMap links).foldl inheritLoss (lost [] (claims os))

theorem preserved (es : List (Nat × Nat)) (xs : List Nat) :
    xs ⊆ es.foldl inheritLoss xs := by
  induction es generalizing xs with
  | nil => exact fun _ m => m
  | cons e _ ih =>
    intro x hx
    apply ih
    unfold inheritLoss
    split
    · exact List.mem_cons_of_mem _ hx
    · exact hx

theorem masked {os : List UnitFile} {pre post : List Claim} {c : Claim} {x : Nat}
    (e : claims os = pre ++ c::post) (hx : x ∈ c.parts)
    (earlier : ∃ a ∈ pre, a.key = c.key) : x ∈ prior os :=
  preserved _ _ ((duplicate ..).mpr ⟨pre,c,post,e,hx,.inr earlier⟩)

def survivors (os : List UnitFile) :=
  let absent := prior os
  (defs os).filter fun d => !absent.contains d.target

theorem redirects {os : List UnitFile} {o : UnitFile} {i : Nat} {s : Sym}
    (atSym : o.symbols[i]? = some s) (global : s.bind ≠ 0)
    {y : Nat} (hit : resolve (survivors os) o i = some y) :
    y ∉ prior os ∧ ∃ d ∈ defs os, lookup (survivors os) s.name = some d ∧ d.target = y := by
  simp [resolve,atSym,global] at hit
  obtain ⟨d,h,rfl⟩ := hit
  have inList : d ∈ survivors os := by
    unfold lookup at h
    cases e : (survivors os).find? (fun d => d.sym.name == s.name && d.sym.bind != 2) with
    | none =>
      rw [e] at h
      exact List.mem_of_find?_eq_some (show (survivors os).find? (fun d => d.sym.name == s.name) = some d from h)
    | some a =>
      simp [e,Option.orElse] at h
      subst d
      exact List.mem_of_find?_eq_some e
  have parts : d ∈ defs os ∧ d.target ∉ prior os := by simpa [survivors] using inList
  exact ⟨parts.2,d,parts.1,h,rfl⟩

def graph (os : List UnitFile) (p : Policy) : Graph :=
  let ds := survivors os
  let bad := prior os
  let pins := (entries os (pin p.lld)).filter fun x => !bad.contains x
  ⟨pins ++ requested ds p ++ publicDefs ds p,
    os.flatMap fun o => (o.headers.flatMap (relocations ds o)) ++ (o.headers.flatMap (ring o)) ++
      links o ++ (o.headers.flatMap (frameEdges ds o)) ++ (o.headers.flatMap (markerEdges os p o))⟩

def dead (os : List UnitFile) (p : Policy) : Graph :=
  let live := mark (graph os p)
  ⟨prior os ++ (entries os eligible).filter (fun x => !live.contains x),os.flatMap links⟩

def names (os : List UnitFile) :=
  let candidates := entries os eligible
  (defs os).filterMap fun d => if candidates.contains d.target then some d.sym.name else none

def expected (os : List UnitFile) (p : Policy) (n : NameBytes) :=
  (lookup (survivors os) n).any fun d => !(mark (dead os p)).contains d.target

def conforms (os : List UnitFile) (p : Policy) (before : List Nat)
    (s : Snapshot) (out : UnitFile) :=
  let g := graph os p
  accept s && same (prior os) before && same s.prior before &&
    same s.nodes (entries os fun _ _ => true) &&
    same s.eligible (entries os eligible) && same s.links (os.flatMap links) &&
    same (s.early.roots ++ s.late.roots) g.roots &&
    same (s.early.edges ++ s.late.edges) g.edges && same s.late.edges g.edges &&
    justified g s.transitions.reverse && same s.live (mark g) &&
    same s.discarded (mark (dead os p)) &&
    (names os).all (fun n => inFile out n == expected os p n)

theorem verified {os : List UnitFile} {p : Policy} {before : List Nat}
    {s : Snapshot} {out : UnitFile} (ok : conforms os p before s out) :
    Exact s ∧ (∀ x, x ∈ before ↔ x ∈ prior os) ∧
    (∀ x, x ∈ s.prior ↔ x ∈ prior os) ∧ History (graph os p) s.transitions.reverse ∧
    (∀ x, x ∈ s.live ↔ Reach (graph os p) x) ∧
    (∀ x, x ∈ s.discarded ↔ Reach (dead os p) x) ∧
    (∀ n ∈ names os, inFile out n ↔
      ∃ d, lookup (survivors os) n = some d ∧ ¬ Reach (dead os p) d.target) := by
  simp only [conforms,Bool.and_eq_true,same_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,steps⟩,l⟩,d⟩,pub⟩ := ok
  refine ⟨certificate base,fun x => (b x).symm,fun x => (c x).trans (b x).symm,
    causal steps,fun x => (l x).trans ((fixed _).2 _),fun x => (d x).trans ((fixed _).2 _),?_⟩
  intro n hn
  rw [eq_of_beq (pub n hn)]
  unfold expected
  cases lookup (survivors os) n <;> simp [(fixed _).2]

theorem noResurrection {os : List UnitFile} {p : Policy} {before : List Nat}
    {s : Snapshot} {out : UnitFile} (ok : conforms os p before s out) {x : Nat}
    (loss : x ∈ prior os) : x ∈ s.discarded := by
  exact ((verified ok).2.2.2.2.2.1 x).mpr (.root (List.mem_append_left _ loss))

/-- Resolve a named static output symbol to its st_value and backed offset. -/
def location (out : UnitFile) (n : NameBytes) : Option (Nat × Nat) := do
  let (i,s) ← out.symbols.indexed.find? fun x => x.2.name == n && x.2.shndx > 0
  let table ← (find out.headers ".symtab" 2).toOption
  let sh ← out.headers[s.shndx]?
  let addr := number out.b (table.off + i*24 + 8) 8
  guard (sh.kind != 8 && sh.addr ≤ addr && addr+8 ≤ sh.addr+sh.size)
  return (addr,sh.off + (addr-sh.addr))

def pointsTo (out : UnitFile) (fromName toName : NameBytes) : Bool :=
  match location out fromName, location out toName with
  | some (_,off),some (addr,_) => number out.b off 8 == addr
  | _,_ => false

theorem pointer {out : UnitFile} {fromName toName : NameBytes}
    (h : pointsTo out fromName toName) :
    ∃ start off addr dst, location out fromName = some (start,off) ∧
      location out toName = some (addr,dst) ∧ number out.b off 8 = addr := by
  unfold pointsTo at h
  split at h
  · rename_i a b c d x y
    exact ⟨a,b,c,d,x,y,eq_of_beq h⟩
  · contradiction


/-- Restricting each shard to its original relative order suffices. The
route is an arbitrary function of a group's signature, with no injectivity
requirement, so distinct signatures can share a shard. -/
def partition (route : NameBytes → Nat) (sh : Nat) (seen : List NameBytes) (cs : List Claim) :=
  lost (seen.filter (fun n => route n == sh)) (cs.filter (fun c => route c.key == sh))

private theorem part_cons (route : NameBytes → Nat) (sh : Nat) (seen : List NameBytes)
    (c : Claim) (cs : List Claim) (x : Nat) :
    x ∈ partition route sh seen (c::cs) ↔
    (route c.key = sh ∧ c.key ∈ seen ∧ x ∈ c.parts) ∨ x ∈ partition route sh (c.key::seen) cs := by
  by_cases h : route c.key = sh
  · by_cases e : c.key ∈ seen <;> simp [partition,h,lost,e]
  · simp [partition,h]

theorem sharded (route : NameBytes → Nat) (seen : List NameBytes) (cs : List Claim) (x : Nat) :
    x ∈ lost seen cs ↔ ∃ sh, x ∈ partition route sh seen cs := by
  induction cs generalizing seen with
  | nil => simp [lost,partition]
  | cons c cs ih =>
    rw [lost,List.mem_append,ih]
    constructor
    · rintro (first|⟨sh,later⟩)
      · split at first
        · rename_i yes
          exact ⟨_,(part_cons ..).mpr (.inl ⟨rfl,by simpa using yes,first⟩)⟩
        · contradiction
      · exact ⟨sh,(part_cons ..).mpr (.inr later)⟩
    · rintro ⟨sh,h⟩
      rcases (part_cons ..).mp h with ⟨_,hit,m⟩|later
      · exact .inl (by simpa [hit] using m)
      · exact .inr ⟨sh,later⟩

end Relr.Dynamic.Gc.Comdat
