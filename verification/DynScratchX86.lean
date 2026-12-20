import DynScratchCopy

namespace Relr.Dynamic.Scratch.Plan
open Store PltX86

variable (p : Plan)

def classic (count : Nat) := Mir.capacities 16 16 count 24 false

def bases : Bases := ⟨p.pos p.code,p.pos p.code,p.pos p.got,p.pos p.rel⟩

def distinct := p.got ≠ p.code ∧ p.rel ≠ p.got ∧ p.rel ≠ p.code

theorem order (n : Nat) (types : p.needs = classic n) (sep : p.distinct) :
    p.bases.plt + 16 + 16*n ≤ p.bases.got ∧
    p.bases.got + 24 + 8*n ≤ p.bases.rel ∧ p.bases.rel + 24*n ≤ p.total := by
  have h := p.room
  rw [types] at h
  simp [classic,Mir.capacities] at h
  simp [bases,pos,total,next,sep.1,sep.2.1,sep.2.2,Mir.reuse]
  omega

def writes (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat) :=
  program v p.bases dynamic false mark syms

private theorem cases_of (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat)
    (a : Write) (h : a ∈ p.writes v dynamic mark syms) :
    (a = ⟨p.bases.got,octets 8 dynamic⟩ ∧ a.bytes.length = 8) ∨
    (a = ⟨p.bases.plt,PltX86.Mir.header v false⟩ ∧ a.bytes.length = 16) ∨
    ∃ i < syms.length,
      (a = ⟨p.bases.plt+16+16*i,PltX86.Mir.entry v i false⟩ ∧ a.bytes.length = 16) ∨
      (a = ⟨p.bases.got+24+8*i,octets 8 (PltX86.Mir.cold v i false)⟩ ∧ a.bytes.length = 8) ∨
      (a = ⟨p.bases.rel+24*i,serialize 8 false (PltX86.Mir.fields v i (syms[i]?.getD 0) mark false)⟩ ∧
        a.bytes.length = 24) := by
  simp only [writes,program,List.mem_cons] at h
  rcases h with rfl|rfl|h
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  obtain ⟨⟨i,s⟩,mem,store⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  simp [List.indexed, List.getElem?_indexedFrom, Nat.zero_add] at hj
  obtain ⟨hj,rfl⟩ := hj
  have hi : j < syms.length := by by_cases k : j < syms.length; exact k; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
  refine .inr (.inr ⟨j,hi,?_⟩)
  simp [stores,entryPC,slot] at store
  rcases store with rfl|rfl|rfl
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · refine .inr (.inr ⟨?_,?_⟩)
    · simp [hj]
    · simp [byteSize,(row v _ s false mark).1]

set_option maxHeartbeats 1500000 in
theorem safe_writes (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat)
    (types : p.needs = classic syms.length) (sep : p.distinct) :
    safe p.total p.bases.got (p.writes v dynamic mark syms) := by
  have bounds := p.order _ types sep
  apply List.all_eq_true.mpr
  intro a ha
  have shape := p.cases_of v dynamic mark syms a ha
  refine (Bool.and_eq_true _ _).mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    rcases shape with ⟨rfl,h⟩|⟨rfl,h⟩|⟨i,hi,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> rw [h] <;> dsimp <;> omega
  · intro b hb
    have other := p.cases_of v dynamic mark syms b hb
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
    rcases shape with ⟨rfl,h⟩|⟨rfl,h⟩|⟨i,hi,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩ <;>
      rcases other with ⟨rfl,g⟩|⟨rfl,g⟩|⟨j,hj,⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩⟩ <;>
      simp only [h,g]
    all_goals first | omega | exact .inr trivial | by_cases eq : i = j
    all_goals first | omega | subst j; exact .inr rfl


def execute (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat) (limit size : Nat)
    (f : File) := p.run limit size f (fun scratch => some (queue scratch (p.writes v dynamic mark syms)))

theorem success (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat) (limit size : Nat)
    (f : File) (valid : p.valid limit size) :
    p.execute v dynamic mark syms limit size f =
      (p.restore f (queue (p.seed f) (p.writes v dynamic mark syms)),true) := by
  unfold execute run
  cases h : p.live with
  | nil => simp [Mir.skip,restore,p.same,h,copy,queue]
  | cons => simp [Mir.skip,Mir.resume,valid]

theorem zeros (n : Nat) (f : File) (types : p.needs = classic n)
    (required : p.got ∈ p.live →
      24 ≤ (p.sec p.got).size ∧ read f (p.disk p.got+8) 16 = List.replicate 16 0) :
    read (p.seed f) (p.bases.got+8) 16 = List.replicate 16 0 := by
  by_cases g : p.got ∈ p.live
  · have h := required g
    exact (slice (p.copied p.disk p.pos f (fun _ => 0) p.scratch_separate g) 8 16 h.1).trans h.2
  · have sz := p.room.2.1
    rw [types] at sz
    simp [classic,Mir.capacities] at sz
    unfold seed copy
    rw [read_frame]
    · rfl
    · intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have ne : i ≠ p.got := fun e => g (e ▸ hi)
      have ord := p.disjoint ((p.included i).mp hi).1 (Or.inr (Or.inl rfl)) ne
      have len := p.backed hi
      simp only [move,read_length,bases]
      omega

theorem classic_image (v : Bases) (dynamic : Nat) (mark : Bool) (syms : List Nat) (limit size : Nat)
    (f : File) (valid : p.valid limit size) (types : p.needs = classic syms.length)
    (distinct : p.distinct) (sep : p.separate p.disk)
    (code : p.code ∈ p.live → 16+16*syms.length ≤ (p.sec p.code).size)
    (got : p.got ∈ p.live → 24+8*syms.length ≤ (p.sec p.got).size ∧
      read f (p.disk p.got+8) 16 = List.replicate 16 0)
    (rel : p.rel ∈ p.live → 24*syms.length ≤ (p.sec p.rel).size)
    (i sym : Nat) (index : syms[i]? = some sym) :
    let out := (p.execute v dynamic mark syms limit size f).1
    let b := emitted v i sym dynamic false mark
    (p.code ∈ p.live → read out (p.disk p.code) 16 = b.headerBytes ∧
      read out (p.disk p.code+(16+16*i)) 16 = b.entryBytes) ∧
    (p.got ∈ p.live → read out (p.disk p.got) 24 = b.initial ∧
      read out (p.disk p.got+(24+8*i)) 8 = b.lazyWord) ∧
    (p.rel ∈ p.live → read out (p.disk p.rel+24*i) 24 = b.rela) := by
  have hi : i < syms.length := by
    by_cases h : i < syms.length
    · exact h
    rw [List.getElem?_eq_none (by omega)] at index
    cases index
  have z := p.zeros _ f types (fun g => ⟨by have := (got g).1; omega,(got g).2⟩)
  have admin := emission (v := v) (symbols := syms) (p.safe_writes v dynamic mark syms types distinct) z
  have eq := physical admin.2.1 index
  simp only [atFile,emitted,Bundle.mk.injEq,entryPC,slot,Bool.false_eq_true,ite_false] at eq
  rw [p.success v dynamic mark syms limit size f valid]
  refine ⟨fun hc => ⟨?_,?_⟩,fun hg => ⟨?_,?_⟩,fun hr => ?_⟩
  · exact (p.restored _ _ sep hc 0 16 (by have := code hc; omega)).trans eq.1
  · rw [p.restored _ _ sep hc _ 16 (by have := code hc; omega)]
    simpa only [bases,Nat.add_assoc,writes] using! eq.2.1
  · exact (p.restored _ _ sep hg 0 24 (by have := (got hg).1; omega)).trans eq.2.2.2.2.2
  · rw [p.restored _ _ sep hg _ 8 (by have := (got hg).1; omega)]
    simpa only [bases,Nat.add_assoc,writes] using! eq.2.2.2.1
  · exact (p.restored _ _ sep hr _ 24 (by have := rel hr; omega)).trans eq.2.2.2.2.1

end Relr.Dynamic.Scratch.Plan
