import DriverMappedHeaders
import DriverJoinedLoads

/-! The headers, stepped and pages fields of DriverOwesJoin.Layout for
ordinary static ELF64 placement with PT_PHDR and GNU_STACK. -/
namespace DriverHeaderLoads
open Relr Relr.Elf Relr.Mapping Relr.Dynamic.Place LinkReference
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverLoadPages (Ordinary cost)

def groups (flags : Nat) (xs : List Dynamic.Place.Input) (gs : List Group) : List Group :=
  Dynamic.Headers.first false {lld := true, stack := true} gs flags xs :: gs

def program (l : Load) : Program :=
  ⟨DriverLoadPages.segment l,l.flags,4096,l.p⟩

def stack (exec : Bool) : Program :=
  .linear ⟨0x6474e551,0,0,0,0⟩ (if exec then 7 else 6) 16

def phdr (base n : Nat) : Program :=
  .linear ⟨6,64,base+64,56*n,56*n⟩ 4 8

/-- A single correspondence for the whole table, in writer order. -/
def table (base : Nat) (exec : Bool) (ls : List Load) : List Program :=
  phdr base (ls.length+2) :: (ls.map program ++ [stack exec])

structure Image (b : ByteArray) (base : Nat) (exec : Bool) (ls : List Load) : Prop where
  magic : number b 0 8 % 2^56 = 0x00010102464c457f
  machine : number b 18 2 = 62
  fixed : number b 16 2 = 2
  start : number b 32 8 = 64
  stride : number b 54 2 = 56
  sections : DriverOpenStatic.SectionsFit b
  size : b.size ≤ limit
  rows : LinkReference.loads b = table base exec ls
  shortTable : 56 * (ls.length+2) ≤ 65536
  disk : ∀ l ∈ ls, l.bytes ≠ 0 → l.f + l.bytes ≤ b.size
  flags : ∀ l ∈ ls, l.flags = 4 ∨ l.flags = 5 ∨ l.flags = 6

variable {b : ByteArray} {base flags : Nat} {exec : Bool} {l : Load} {ls : List Load}
  {xs : List Dynamic.Place.Input} {gs : List Group}

private theorem kinds {r : Program} (m : r ∈ table base exec ls) :
    r.segment.kind = 6 ∨ r.segment.kind = 1 ∨ r.segment.kind = 0x6474e551 := by
  rw [table,List.mem_cons,List.mem_append,List.mem_singleton] at m
  rcases m with rfl | m | rfl
  · exact .inl rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem Image.placement (h : Image b base exec (l::ls))
    (run : Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (l::ls)) :
    DriverMappedHeaders.Placement b l base ((l::ls).length+2) := by
  have len : gs.length = ls.length := Nat.succ.inj (loads_sound run).2.1
  have place : one 4096 ⟨base,0⟩ (Dynamic.Headers.first false
      {lld := true, stack := true} gs flags xs) = some l := by
    simp only [groups,Dynamic.Place.loads,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.cons.injEq] at run
    obtain ⟨_,placed,_,_,rfl,_⟩ := run
    exact placed
  refine ⟨⟨4096,flags,xs,?_⟩,?_,?_,h.start⟩
  · have count : Dynamic.Headers.count {lld := true, stack := true} (gs.length+1) =
        (l::ls).length+2 := by
      change 2 + (gs.length+1) = ls.length+1+2
      omega
    unfold Dynamic.Headers.first at place
    rwa [count] at place
  · rw [segments,h.rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · simp [h.rows,table,Nat.add_assoc]

/-- The reader's pairwise separation and extent tests follow from the
walk. Only actual file backing for nonempty ranges is needed from disk. -/
theorem Image.reader (h : Image b base exec (l::ls))
    (run : Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (l::ls)) :
    DriverOpenStatic.Headers b := by
  obtain ⟨apart,len,sound,_⟩ := loads_sound run
  refine ⟨⟨h.magic,h.machine,?_,h.sections,?_,?_,?_⟩,h.size⟩
  · obtain ⟨_,off,fit,n⟩ := (h.placement run).extent
    have disk := h.disk l List.mem_cons_self (by omega)
    have := h.shortTable
    apply decide_eq_true
    rw [h.start,n]
    exact ⟨by omega,h.stride,Nat.le_refl _,by omega,by omega,this⟩
  · rw [h.rows]
    intro r m
    have := kinds m
    omega
  · intro r mem kind
    rw [h.rows,table,List.mem_cons,List.mem_append,List.mem_singleton] at mem
    rcases mem with rfl | mem | rfl
    · simp [phdr] at kind
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      have mapped : ((groups flags xs gs).zip (l::ls)).map Prod.snd = l::ls :=
        List.map_snd_zip (Nat.le_of_eq len.symm)
      have hit := m
      rw [← mapped] at hit
      obtain ⟨⟨g,y⟩,pair,rfl⟩ := List.mem_map.mp hit
      obtain ⟨_,sz,top,_,file,_⟩ := sound _ pair
      change y.v + y.mem < 2^64 at top
      change y.f + y.bytes < 2^64 at file
      refine ⟨sz,show y.v + y.mem ≤ 2^64-1 by omega,?_⟩
      by_cases z : y.bytes = 0
      · exact .inr ⟨z,show y.f < 2^64 by omega⟩
      · exact .inl (h.disk y m z)
    · simp [stack] at kind
  · rw [h.rows,table,List.pairwise_cons,List.pairwise_append,List.pairwise_map]
    refine ⟨fun _ _ bad => by simp [phdr] at bad,apart.imp ?_,by simp,?_⟩
    · intro x y sep _ _
      exact ⟨sep.1,.inl (.inl sep.2)⟩
    · intro _ _ r mem _ bad
      rw [List.mem_singleton] at mem
      subst r
      simp [stack] at bad

def access (r : Program) : Header := (r.segment,r.flags,r.align)

private theorem ordered (ls : List Load) :
    ((ls.map program).map access).filter (·.1.kind == 1) =
      ls.map (DriverJoinedLoads.header (fun _ => 4096)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.filter_cons_of_pos (by rfl),ih]
    rfl

/-- Only the headers projection of LayoutImage is used by Written. -/
theorem Image.written {i : LayoutImage} (h : Image b base exec ls)
    (read : DriverOpenStatic.Headers b) (rows : i.headers = (table base exec ls).map access) :
    DriverJoinedLoads.Written b i ls (fun _ => 4096) ∧
      ∀ r ∈ i.headers, r.1.kind ≠ 7 ∧ r.1.kind ≠ 0x6474e552 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [DriverMappedHeaders.access read,h.rows,rows]
    rfl
  · rw [LayoutImage.loads,rows,table,List.map_cons,List.map_append,
      List.filter_cons_of_neg (by simp [access,phdr]),List.filter_append,ordered]
    simp [access,stack]
  · rw [rows]
    intro r m
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    have := kinds mem
    change x.segment.kind ≠ 7 ∧ x.segment.kind ≠ 0x6474e552
    omega

theorem Image.mapped (h : Image b base exec (l::ls))
    (run : Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (l::ls))
    {c : Case} (mode : c.options.execStack = exec) {a : Nat}
    (ok : File.open b (some (a,a)) = .ok c.file) : c.headers = true := by
  have place := h.placement run
  refine DriverMappedHeaders.headers (h.reader run) place h.fixed ok ?_ ?_
  · rw [h.rows]
    exact ⟨stack exec,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),rfl⟩
  · intro r mem
    rw [h.rows,table,List.mem_cons,List.mem_append,List.mem_singleton] at mem
    rcases mem with rfl | mem | rfl
    · obtain ⟨v,off,fit,_⟩ := place.extent
      refine .inr (.inr ⟨_,place.written,rfl,?_,?_,?_⟩)
      · simp [DriverMappedHeaders.firstLoad,off]
      · change 64 < l.f + l.bytes
        omega
      · simp [phdr,DriverMappedHeaders.firstLoad,v,off]
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
      exact .inl ⟨rfl,h.flags x m⟩
    · exact .inr (.inl ⟨rfl,by rw [mode]; rfl⟩)

/-- The same startup interval, selection, places and file for all three
layout checks. Use the File.open equation supplied by Owes. -/
theorem ofOpen {p : Selection} {w : Places} {f : File} {a : Nat}
    (startup : w.startup = some (a,a))
    (h : Image b base p.options.execStack (l::ls))
    (run : Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (l::ls))
    (tail : Ordinary false gs)
    (small : base + ((groups flags xs gs).map cost).sum ≤ 2^47) :
    File.open b w.startup = .ok f →
      (Case.mk p w f).headers = true ∧ (Case.mk p w f).stepped = true ∧
      (Case.mk p w f).pages = true := by
  rw [startup]
  have read := h.reader run
  intro ok
  let i : LayoutImage := ⟨#[],(table base p.options.execStack (l::ls)).map access,b.size,0⟩
  obtain ⟨written,plain⟩ := h.written (i := i) read rfl
  exact ⟨h.mapped run (c := Case.mk p w f) rfl ok,
    DriverJoinedLoads.ofOpen (gs := groups flags xs gs) ⟨rfl,tail⟩ run small ok h.fixed written plain p w⟩

/-- The same hypotheses also supply the open itself. -/
theorem opened (p : Selection) (w : Places) {a : Nat}
    (startup : w.startup = some (a,a))
    (h : Image b base p.options.execStack (l::ls))
    (run : Dynamic.Place.loads 4096 ⟨base,0⟩ (groups flags xs gs) = some (l::ls))
    (tail : Ordinary false gs)
    (small : base + ((groups flags xs gs).map cost).sum ≤ 2^47) :
    ∃ f, File.open b w.startup = .ok f ∧ f.bytes = b ∧
      (Case.mk p w f).headers = true ∧ (Case.mk p w f).stepped = true ∧
      (Case.mk p w f).pages = true := by
  obtain ⟨f,ok,bytes,_⟩ := (h.reader run).opened a
  rw [← startup] at ok
  exact ⟨f,ok,bytes,ofOpen startup h run tail small ok⟩

#print axioms kinds
#print axioms ofOpen
#print axioms Image.placement
#print axioms Image.reader
#print axioms ordered
#print axioms Image.written
#print axioms Image.mapped
#print axioms opened
end DriverHeaderLoads
