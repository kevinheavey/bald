import DriverOpenStatic
import DriverImageOpenBytes

/-! Supply the opening facts for the stripped caller from its last job.
The projected LOADs are Addresses.loads (including the corrected offsets
of empty LOADs), not the reference linker's selection of segments. -/
namespace DriverImageOpen
open LinkReference Relr.Elf DriverReadPages LinkRoutes DriverWriters

structure Placement where
  entry : Nat
  finish : Nat
  loads : List LinkReference.Program

/-- The relevant parts of LayoutStage.Sited and Alone, before any bytes
are written. In particular a zero-file LOAD may start beyond EOF. -/
structure Sited (a : Placement) : Prop where
  room : ∀ p ∈ a.loads, p.segment.filesz ≤ p.segment.memsz
  low : ∀ p ∈ a.loads, p.segment.vaddr + p.segment.memsz < 2^47
  extent : ∀ p ∈ a.loads, p.segment.filesz ≠ 0 →
    p.segment.offset + p.segment.filesz ≤ a.finish
  order : a.loads.Pairwise NextLoad

/-- push_loads visits the native segments once in order. Other producers
may emit rows on either side, including spare PT_NULL slots. -/
def loadRow (p : LinkReference.Program) : SystemLink.Segment :=
  ⟨1,p.flags,p.segment.offset,p.segment.vaddr,p.segment.filesz,p.segment.memsz,p.align,p.physical⟩

def Other (xs : List SystemLink.Segment) : Prop := ∀ s ∈ xs, s.kind ≠ 1 ∧ s.kind ≠ 2

def Pushed (a : Placement) (h : Front) : Prop :=
  (∀ p ∈ a.loads, p.segment.kind = 1) ∧
  ∃ pre post, Other pre ∧ Other post ∧ h.rows = pre ++ a.loads.map loadRow ++ post

theorem Pushed.table {a : Placement} {h : Front} (push : Pushed a h) :
    (∀ s ∈ h.rows, s.kind ≠ 2) ∧
    ((h.rows.map Front.project).filter (·.segment.kind == 1)) = a.loads := by
  obtain ⟨loads,pre,post,left,right,eq⟩ := push
  have skip (xs) (other : Other xs) :
      ((xs.map Front.project).filter (·.segment.kind == 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p m
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp m
    simpa [Front.project] using (other s mem).1
  have same : (a.loads.map loadRow).map Front.project = a.loads := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id a.loads]
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply,Front.project,loadRow,_root_.id_eq,← loads p hp]
  rw [eq]
  constructor
  · intro s m
    rcases List.mem_append.mp m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact (left s m).2
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      exact Nat.ne_of_lt (by decide : 1 < 2)
    exact (right s m).2
  · rw [List.map_append,List.map_append,List.filter_append,List.filter_append,
      skip pre left,skip post right,List.nil_append,List.append_nil,same]
    exact List.filter_eq_self.mpr fun p hp => by simp [loads p hp]

/-- Producer-side obligations only. Neither a final buffer nor a reader
appears in this interface. -/
structure Produced (a : Placement) (h : Front) (n : Nat) : Prop where
  fixed : h.pie = false
  arch : h.machine = 62
  entry : h.entry = a.entry
  width : a.entry < 256^8
  few : 0 < h.rows.length ∧ h.rows.length ≤ 1170
  fits : ∀ s ∈ h.rows, Fits s
  pushed : Pushed a h
  reserved : 64 + 56*h.rows.length ≤ a.finish
  split : a.finish ≤ h.shoff
  ordinary : 0 < h.shnum ∧ h.shnum < 0xff00
  directory : h.shoff + 64*h.shnum = n
  mapped : n ≤ Relr.Mapping.limit

structure Readback (a : Placement) (b : ByteArray) : Prop where
  headers : DriverOpenStatic.Headers b
  kind : number b 16 2 = 2
  entry : number b 24 8 = a.entry
  loaded : (LinkReference.loads b).filter (·.segment.kind == 1) = a.loads

variable {a : Placement} {h : Front} {n : Nat}

theorem readback (sites : Sited a) (prod : Produced a h n)
    (old : ByteArray) (len : old.size = n) :
    Readback a (write old (emit 0 h.front)) := by
  let b := write old (emit 0 h.front)
  have size : b.size = n := (DriverOpenStatic.write_size _ _).trans len
  have room := prod.reserved
  have split := prod.split
  have endPos := prod.directory
  have mapped := prod.mapped
  obtain ⟨positive,few⟩ := prod.few
  obtain ⟨nonzero,short⟩ := prod.ordinary
  obtain ⟨rest,eq⟩ := h.installed old (by omega)
  have off : h.shoff < 256^8 := by unfold Relr.Mapping.limit at mapped; omega
  obtain ⟨magic,kind,machine,entry,place,count⟩ :=
    Front.elf eq prod.fixed prod.arch off short (prod.entry.symm ▸ prod.width)
  obtain ⟨start,stride,many,rows⟩ := Front.table eq (by omega) prod.fits
  have loaded : (LinkReference.loads b).filter (·.segment.kind == 1) = a.loads := by
    rw [rows,prod.pushed.table.2]
  refine ⟨⟨⟨magic,machine,?_,?_,?_,?_,?_⟩,by rw [size]; exact mapped⟩,kind,
    entry.trans prod.entry,loaded⟩
  · unfold Stripped.bounded
    rw [decide_eq_true_eq,stride,start,many,size]
    omega
  · right
    rw [place,count,ite_eq_right (Nat.ne_of_gt nonzero),endPos,size]; exact Nat.le_refl _
  · rw [rows]
    intro p hp
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp hp
    exact prod.pushed.table.1 s m
  · intro p hp load
    have m : p ∈ a.loads := by
      rw [← loaded]
      exact List.mem_filter.mpr ⟨hp,by simp [load]⟩
    refine ⟨sites.room p m,Nat.le_trans (Nat.le_of_lt (sites.low p m)) (by decide),?_⟩
    by_cases zero : p.segment.filesz = 0
    · right
      rw [rows] at hp
      obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hp
      exact ⟨zero,(prod.fits s mem).2.2.1⟩
    · left
      exact Nat.le_trans (sites.extent p m zero) (by rw [size]; omega)
  · have order := sites.order
    rw [← loaded] at order
    apply (List.pairwise_filter.mp order).imp
    intro p q next lp lq
    exact Follows.disjoint (b := b) (.inl (next (by simp [lp]) (by simp [lq]))) lp lq

#print axioms readback
end DriverImageOpen
