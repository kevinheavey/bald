import DriverLoadAlign
import DriverOpenStaticRead
import DynHeaders

/-! Fixed ELF64 executables with LOADs, an optional PT_PHDR and GNU_STACK.
The placement walk reserves the table. The writer may identify its containing
LOAD independently, even when PT_PHDR precedes every LOAD in the file. -/
namespace DriverMappedHeaders
open Relr Relr.Elf Relr.Mapping LinkReference SystemLink.Meaning
open Relr.Dynamic.Place

variable {b : ByteArray} {l : Load} {base n : Nat}

/-- Keep flags and alignment when passing from the static reader to the
system reader. Physical addresses do not occur in the access checks. -/
theorem access (h : DriverOpenStatic.Headers b) :
    DriverLoadAlign.rows b = (LinkReference.loads b).map fun p => (p.segment,p.flags,p.align) := by
  have stride := (of_decide_eq_true h.bounded).2.1
  have usual : Format.number {} = number := rfl
  simp only [DriverLoadAlign.rows,SystemLink.Machine.format,Format.programs,Format.header,Format.address,
    usual,LinkReference.loads,List.map_map,Nat.reduceAdd]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,readProgram,stride,Nat.mul_comm i 56]
  simp only [Format.readProgram,Format.program,usual,header]
  rfl

def firstLoad (l : Load) : Segment := ⟨1,l.f,l.v,l.bytes,l.mem⟩

structure Placement (b : ByteArray) (l : Load) (base n : Nat) : Prop where
  placed : ∃ page flags inputs, one page ⟨base,0⟩
    ⟨.headers (Dynamic.Headers.reserve false n),flags,inputs⟩ = some l
  written : firstLoad l ∈ segments b
  count : (LinkReference.loads b).length = n
  start : number b 32 8 = 64

open Relr.Dynamic.Headers in
/-- Obtain the reservation and its count from a complete placement run
and correspondence of the emitted kinds, without a separate phnum bound. -/
theorem Placement.ofLayout {page flags : Nat} {xs : List Input} {gs : List Group}
    {ls : List Load} {features : Features}
    (run : Relr.Dynamic.Place.loads page ⟨base,0⟩
      (first false features gs flags xs :: gs) = some (l :: ls))
    (mode : policy features)
    (kinds : (LinkReference.loads b).map (·.segment.kind) = ordered features (ls.length+1))
    (written : firstLoad l ∈ segments b) (start : number b 32 8 = 64) :
    Placement b l base (Relr.Dynamic.Headers.count features (gs.length+1)) := by
  have len : gs.length = ls.length := Nat.succ.inj (loads_sound run).2.1
  refine ⟨⟨page,flags,xs,?_⟩,written,?_,start⟩
  · simp only [Relr.Dynamic.Place.loads,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,List.cons.injEq] at run
    obtain ⟨_,placed,_,_,rfl,_⟩ := run
    exact placed
  · have size := congrArg List.length kinds
    rwa [List.length_map,counted _ _ mode,← len] at size

theorem Placement.extent (p : Placement b l base n) :
    l.v = base ∧ l.f = 0 ∧ 64 + 56*n ≤ l.bytes ∧ number b 56 2 = n := by
  obtain ⟨_,_,_,ok⟩ := p.placed
  obtain ⟨v,f,fit,_⟩ := Dynamic.Headers.seeded ok
  change 64 + n*56 ≤ l.bytes at fit
  rw [Nat.mul_comm n] at fit
  exact ⟨v,f,fit,by simpa [LinkReference.loads] using p.count⟩

/-- Agreement at just the first table byte suffices. Even a second LOAD
sharing a file page cannot own that byte. -/
theorem Placement.address (p : Placement b l base n) (h : DriverOpenStatic.Headers b)
    {s : Segment} (mem : s ∈ segments b) (load : s.kind = 1)
    (lo : s.offset ≤ 64) (hi : 64 < s.offset+s.filesz) :
    s.vaddr + (64-s.offset) = base+64 := by
  obtain ⟨v,f,fit,count⟩ := p.extent
  have pos := (of_decide_eq_true h.bounded).2.2.2.2.1
  have row := List.all_eq_true.mp h.layout _ p.written
  simp only [firstLoad,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at row
  have both := of_decide_eq_true (List.all_eq_true.mp row.2 _ mem)
  rcases both with bad | eq | sep
  · exact (bad load).elim
  · rw [← eq]
    simp [v,f]
  · have disjoint := sep.2
    unfold SeparateFiles at disjoint
    dsimp only at disjoint
    omega

theorem Placement.near (p : Placement b l base n) (h : DriverOpenStatic.Headers b)
    {c : Case} (segs : c.view.segments = segments b) :
    c.near (base+64) (56*n) = some 64 := by
  obtain ⟨v,f,fit,count⟩ := p.extent
  have pos := (of_decide_eq_true h.bounded).2.2.2.2.1
  have mem : firstLoad l ∈ c.view.segments := segs.symm ▸ p.written
  refine (certified_iff c.file.read.layout).mpr ⟨_,mem,rfl,?_,?_,?_,?_⟩
  all_goals simp only [firstLoad,translate,v,f] <;> omega

/-- Writer forms for the ordinary static slice. For PT_PHDR only the
first byte must be located by the writer. Full coverage follows below. -/
def Row (b : ByteArray) (n : Nat) (exec : Bool) (r : Program) : Prop :=
  (r.segment.kind = 1 ∧ (r.flags = 4 ∨ r.flags = 5 ∨ r.flags = 6)) ∨
  (r.segment.kind = 0x6474e551 ∧ r.flags = if exec then 7 else 6) ∨
  ∃ s ∈ segments b, s.kind = 1 ∧ s.offset ≤ 64 ∧ 64 < s.offset+s.filesz ∧
    r.segment = ⟨6,64,s.vaddr+(64-s.offset),56*n,56*n⟩

theorem headers (h : DriverOpenStatic.Headers b) (p : Placement b l base n)
    (kind : number b 16 2 = 2) {c : Case} {a : Nat}
    (ok : File.open b (some (a,a)) = .ok c.file)
    (stack : ∃ r ∈ LinkReference.loads b, r.segment.kind = 0x6474e551)
    (rows : ∀ r ∈ LinkReference.loads b, Row b n c.options.execStack r) :
    c.headers = true := by
  obtain ⟨f,opened,bytes,_,segs,_⟩ := h.opened a
  rw [ok] at opened
  cases opened
  have seen : c.view.access = _ := (DriverLoadAlign.opened ok).1.trans (access h)
  have ty : c.view.kind = 2 := (DriverLoadAlign.opened ok).2.trans kind
  have table := p.near h (c := c) segs
  obtain ⟨_,off,fit,count⟩ := p.extent
  have same : c.bytes = b := bytes
  have ss : c.view.segments = segments b := segs
  unfold Case.headers
  rw [same,ss,seen,p.start,count,ty]
  simp only [Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨⟨.inr ?_,.inr ?_⟩,.inl (.inl (.inr rfl))⟩,List.all_eq_true.mpr ?_⟩
  · refine List.any_eq_true.mpr ⟨_,p.written,?_⟩
    simp [firstLoad,off,fit]
  · obtain ⟨r,mem,k⟩ := stack
    exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨r,mem,rfl⟩,by simp [k]⟩
  · intro x mx
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp mx
    rcases rows r mem with ⟨k,flags⟩ | ⟨k,flags⟩ | ⟨s,ms,load,lo,hi,eq⟩
    · rcases flags with f|f|f <;> simp [k,f]
    · cases e : c.options.execStack <;> simp [k,flags,e]
    · rw [p.address h ms load lo hi] at eq
      simp [eq,table]

#print axioms access
#print axioms Placement.ofLayout
#print axioms Placement.extent
#print axioms Placement.address
#print axioms Placement.near
#print axioms headers
end DriverMappedHeaders
