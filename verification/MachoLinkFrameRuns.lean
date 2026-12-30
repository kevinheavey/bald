import MachoLinkFrameMoved
import MachoLinkFrameReads

/-! All unwind records of an object together: what the Lean linker takes from each, and what the unwinder reads where the linker put those that it kept. -/
namespace MachoLink.Frames
open CoreLink

/-- The CIE from `p` to `next`, as the Lean linker takes it from the object. -/
structure Cie (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (p next : Nat) (c : Common) : Prop where
  plain : fixups.contains (p+4) = false
  mark : field (f.sections[k]!).data (p+4) 4 = .ok 0
  contents : Runtime.Frames.common (f.sections[k]!).data ⟨0,0,(f.sections[k]!).data.size⟩ (p+8) next = .ok c.contents
  person : match c.personality with
    | none => c.contents.personality = none ∧ ∀ q ∈ (f.sections[k]!).fixups, ¬ (p ≤ q.offset ∧ q.offset < next)
    | some i => c.contents.personality.isSome = true ∧ ∃ q ∈ (f.sections[k]!).fixups, p ≤ q.offset ∧ q.offset < next ∧ q.target = .symbol i ∧ q.kind.code = (if f.arch == .x64 then 4 else 7) ∧
        ∀ q' ∈ (f.sections[k]!).fixups, p ≤ q'.offset ∧ q'.offset < next → q' = q

theorem common_told {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {p next : Nat} (plain : fixups.contains (p+4) = false)
    (mark : field (f.sections[k]!).data (p+4) 4 = .ok 0) (run : x.common f k p next = .ok y) :
    ∃ c, y.commons = x.commons.insert p c ∧ y.records = x.records ∧ Cie f k fixups p next c := by
  unfold State.common at run
  obtain ⟨contents,read,run⟩ := bind_ok.mp run
  have inside : ∀ {l : List Fixup}, ((f.sections[k]!).fixups.filter fun q => decide (p ≤ q.offset) && decide (q.offset < next)).toList = l →
      ∀ q, q ∈ l ↔ q ∈ (f.sections[k]!).fixups ∧ p ≤ q.offset ∧ q.offset < next := fun h q => by
    rw [← h,Array.mem_toList_iff,Array.mem_filter]; simp
  simp only [State.name] at run
  split at run
  · next none_ bare =>
    cases run
    exact ⟨_,rfl,rfl,plain,mark,read,bare,fun q mem h => by have := (inside none_ q).mpr ⟨mem,h⟩; cases this⟩
  · next q v one some_ =>
    obtain ⟨_,code,run⟩ := bind_ok.mp run
    split at run
    · next i target =>
      cases run
      have all := inside one
      have here := (all q).mp List.mem_cons_self
      exact ⟨_,rfl,rfl,plain,mark,read,by rw [some_]; rfl,q,here.1,here.2.1,here.2.2,target,eq_of_beq (require_ok.mp code),
        fun q' mem h => List.mem_singleton.mp ((all q').mpr ⟨mem,h⟩)⟩
    · cases run
  · cases run

/-- The record at `p` is that of a function. -/
def OfFunction (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (p : Nat) : Prop := fixups.contains (p+4) = true ∨ field (f.sections[k]!).data (p+4) 4 ≠ .ok 0

theorem Cie.no_function {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {p next : Nat} {c : Common} (cie : Cie f k fixups p next c) : ¬ OfFunction f k fixups p := by
  rintro (h | h)
  · rw [cie.plain] at h; cases h
  · exact h cie.mark

/-- What the Lean linker knows of the record from `p` to `next` at the end. -/
def Known (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (y : State) (p next : Nat) : Prop :=
  (∃ c, y.commons[p]? = some c ∧ Cie f k fixups p next c) ∨ ∃ (back : Int) (c : Common) (r : FrameRecord), OfFunction f k fixups p ∧
    distance f f.sections[k]! fixups (p+4) 4 = .ok back ∧ 0 ≤ (p+4 : Int)-back ∧ ((p+4 : Int)-back).toNat < p ∧ y.commons[((p+4 : Int)-back).toNat]? = some c ∧ r ∈ y.records ∧ Told f k fixups y.symbols c p next r

theorem Tail.later {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {c : Runtime.Frames.Common} {next after rest : Nat} {lsda : Option Nat}
    (h : Tail f k fixups x.symbols c next after lsda rest) (before : x.Before y) : Tail f k fixups y.symbols c next after lsda rest := by
  rcases h with h | ⟨a,n,q,b,d,h | ⟨e,w,g,h | ⟨base,i,j,l⟩⟩⟩
  · exact .inl h
  · exact .inr ⟨a,n,q,b,d,.inl h⟩
  · exact .inr ⟨a,n,q,b,d,.inr ⟨e,w,g,.inl h⟩⟩
  · exact .inr ⟨a,n,q,b,d,.inr ⟨e,w,g,.inr ⟨base,i,j,l.later before⟩⟩⟩

theorem Told.later {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {c : Common} {p next : Nat} {r : FrameRecord} (h : Told f k fixups x.symbols c p next r)
    (before : x.Before y) : Told f k fixups y.symbols c p next r := by
  obtain ⟨w,rest,a,b,c,d,e,g⟩ := h.body
  exact ⟨h.here,h.base,w,rest,a,b.later before,c,d,e.later before,g⟩

/-- What stays when more records are read, from `p` on. -/
structure Later (p : Nat) (x y : State) : Prop where
  symbols : x.Before y
  commons : ∀ (i : Nat) c, i < p → x.commons[i]? = some c → y.commons[i]? = some c
  records : ∀ r ∈ x.records, r ∈ y.records

theorem Known.later {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {x y : State} {p next q : Nat} (h : Known f k fixups x p next) (l : Later q x y) (lt : p < q) :
    Known f k fixups y p next := by
  rcases h with ⟨c,a,b⟩ | ⟨back,c,r,a,b,d,e,g,mem,told⟩
  · exact .inl ⟨c,l.commons _ _ lt a,b⟩
  · exact .inr ⟨back,c,r,a,b,d,e,l.commons _ _ (by omega) g,l.records r mem,told.later l.symbols⟩

/-- **The Lean linker knows each record**, and has no others. -/
theorem records_known {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {p : Nat} {x y : State} {ps : List (Nat × Nat)} (run : Records f k fixups p x ps y)
    (keys : ∀ (i : Nat) c, x.commons[i]? = some c → i < p) :
    Later p x y ∧ (∀ e ∈ ps, p ≤ e.1 ∧ e.1+8 < e.2 ∧ e.2 ≤ (f.sections[k]!).data.size ∧ field (f.sections[k]!).data e.1 4 = .ok (e.2-e.1-4) ∧ e.2-e.1-4 < 0xfffffff0 ∧ Known f k fixups y e.1 e.2) ∧
      (∀ r ∈ y.records, r ∈ x.records ∨ ∃ e ∈ ps, r.start = e.1 ∧ OfFunction f k fixups e.1) ∧ ∀ (i : Nat) c, y.commons[i]? = some c → x.commons[i]? = some c ∨ ∃ e ∈ ps, e.1 = i ∧ Cie f k fixups i e.2 c := by
  induction run with
  | done => exact ⟨⟨.refl _,fun _ _ _ h => h,fun _ h => h⟩,fun _ h => (nomatch h),fun _ h => .inl h,fun _ _ h => .inl h⟩
  | stop => exact ⟨⟨.refl _,fun _ _ _ h => h,fun _ h => h⟩,fun _ h => (nomatch h),fun _ h => .inl h,fun _ _ h => .inl h⟩
  | skip _ _ ih =>
    obtain ⟨l,all,only,cies⟩ := ih fun i c h => by have := keys i c h; omega
    exact ⟨⟨l.symbols,fun i c lt => l.commons i c (by omega),l.records⟩,fun e mem => ⟨by have := (all e mem).1; omega,(all e mem).2⟩,only,cies⟩
  | @next p n x y z ps size long short fits one rest ih =>
    unfold State.one at one
    simp only [size] at one
    obtain ⟨_,same,one⟩ := bind_ok.mp one
    cases same
    obtain ⟨m,mark,one⟩ := bind_ok.mp one
    have step : Later p x y ∧ (∀ (i : Nat) c, y.commons[i]? = some c → i < p+4+n) ∧ Known f k fixups y p (p+4+n) ∧ (∀ r ∈ y.records, r ∈ x.records ∨ r.start = p ∧ OfFunction f k fixups p) ∧
        ∀ (i : Nat) c, y.commons[i]? = some c → x.commons[i]? = some c ∨ i = p ∧ Cie f k fixups p (p+4+n) c := by
      split at one
      · next test =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at test
        obtain ⟨plain,rfl⟩ := test
        obtain ⟨c,commons,records,cie⟩ := common_told plain mark one
        refine ⟨⟨State.common_before one,fun i c' lt h => ?_,fun r h => by rw [records]; exact h⟩,fun i c' h => ?_,.inl ⟨c,?_,cie⟩,fun r h => .inl (by rwa [records] at h),fun i c' h => ?_⟩
        · rw [commons,Std.HashMap.getElem?_insert]
          simp only [beq_iff_eq,show ¬ p = i by omega,ite_false]; exact h
        · rw [commons,Std.HashMap.getElem?_insert] at h
          split at h
          · next e => have := eq_of_beq e; omega
          · have := keys i c' h; omega
        · rw [commons]; simp
        · rw [commons,Std.HashMap.getElem?_insert] at h
          split at h
          · next e => cases h; exact .inr ⟨(eq_of_beq e).symm,cie⟩
          · exact .inl h
      · next test =>
        obtain ⟨back,c,r,far,low,found,records,commons,told⟩ := frame_told one
        have function : OfFunction f k fixups p := by
          cases here : fixups.contains (p+4) with
          | true => exact .inl here
          | false =>
            refine .inr fun zero => test ?_
            rw [zero] at mark; cases mark
            simp [here]
        refine ⟨⟨State.frame_before one,fun i c' _ h => by rw [commons]; exact h,fun r h => by rw [records]; exact Array.mem_push_of_mem _ h⟩,
          fun i c' h => by rw [commons] at h; have := keys i c' h; omega,
          .inr ⟨back,c,r,function,far,low,keys _ _ found,by rw [commons]; exact found,by rw [records]; exact Array.mem_push_self,told⟩,fun r' h => ?_,fun i c' h => .inl (by rwa [commons] at h)⟩
        rw [records] at h
        rcases Array.mem_push.mp h with h | rfl
        · exact .inl h
        · exact .inr ⟨told.here.2.1,function⟩
    obtain ⟨l,keys',known,new,cie⟩ := step
    obtain ⟨l',all,only,cies⟩ := ih keys'
    refine ⟨⟨l.symbols.trans l'.symbols,fun i c lt h => l'.commons i c (by omega) (l.commons i c lt h),fun r h => l'.records r (l.records r h)⟩,fun e mem => ?_,fun r h => ?_,fun i c h => ?_⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨Nat.le_refl _,by simp only; omega,fits,by rw [size]; congr 1; simp only; omega,by simp only; omega,known.later l' (by omega)⟩
      · have := (all e mem).1
        exact ⟨by omega,(all e mem).2⟩
    · rcases only r h with h | ⟨e,mem,is⟩
      · rcases new r h with h | is
        · exact .inl h
        · exact .inr ⟨_,List.mem_cons_self,is⟩
      · exact .inr ⟨e,List.mem_cons_of_mem _ mem,is⟩
    · rcases cies i c h with h | ⟨e,mem,is⟩
      · rcases cie i c h with h | ⟨rfl,here⟩
        · exact .inl h
        · exact .inr ⟨_,List.mem_cons_self,rfl,here⟩
      · exact .inr ⟨e,List.mem_cons_of_mem _ mem,is⟩

/-- No two records start at one place. -/
theorem records_single {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {p : Nat} {x y : State} {ps : List (Nat × Nat)} (run : Records f k fixups p x ps y)
    (low : ∀ r ∈ x.records, r.start < p) (single : ∀ r ∈ x.records, ∀ r' ∈ x.records, r.start = r'.start → r = r') : ∀ r ∈ y.records, ∀ r' ∈ y.records, r.start = r'.start → r = r' := by
  induction run with
  | done => exact single
  | stop => exact single
  | skip _ _ ih => exact ih (fun r h => by have := low r h; omega) single
  | @next p n x y z ps size long short fits one rest ih =>
    have step : y.records = x.records ∨ ∃ r, r.start = p ∧ y.records = x.records.push r := by
      unfold State.one at one
      simp only [size] at one
      obtain ⟨_,same,one⟩ := bind_ok.mp one
      cases same
      obtain ⟨m,mark,one⟩ := bind_ok.mp one
      split at one
      · next test =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at test
        obtain ⟨plain,rfl⟩ := test
        obtain ⟨_,_,records,_⟩ := common_told plain mark one
        exact .inl records
      · obtain ⟨_,_,r,_,_,_,records,_,told⟩ := frame_told one
        exact .inr ⟨r,told.here.2.1,records⟩
    rcases step with same | ⟨r,start,push⟩
    · rw [same] at ih; exact ih (fun r h => by have := low r h; omega) single
    · refine ih (fun r' h => ?_) fun a ha b hb is => ?_
      · rw [push] at h
        rcases Array.mem_push.mp h with h | rfl
        · have := low r' h; omega
        · omega
      · rw [push] at ha hb
        rcases Array.mem_push.mp ha with ha' | rfl <;> rcases Array.mem_push.mp hb with hb' | rfl
        · exact single a ha' b hb' is
        · have := low a ha'; omega
        · have := low b hb'; omega
        · rfl

/-! ## Where the linker put them -/

/-- A record of the object from `p` to `next` that is at `m` in the file, with `pad` zeros after it. -/
structure Item where
  p : Nat
  next : Nat
  m : Nat
  pad : Nat

def Item.after (e : Item) : Nat := e.m+(e.next-e.p)+e.pad

/-- Each item starts where the one before it ends. -/
inductive Chain : Nat → List Item → Nat → Prop
  | nil {m} : Chain m [] m
  | cons {e l z} : Chain e.after l z → Chain e.m (e :: l) z

/-- Where symbols are in the image: what they stand for, and the cells that have these addresses. -/
structure Places where
  at_ : Nat → Nat
  cell : Nat → Nat

/-- What the unwinder should read for a record of the object. -/
def Places.frame (a : Places) (r : FrameRecord) (pad : Nat) : Runtime.Frames.Frame :=
  ⟨a.at_ r.function,a.at_ r.function+r.length,r.personality.map a.cell,r.lsda.map a.at_,r.program ++ Runtime.Frames.nops pad⟩

open Runtime.Frames in
/-- **How a CIE stands in the file**: as in the object, with a pointer to the cell of the personality function. -/
structure StandsCie (d b : ByteArray) (t : Runtime.Table) (a : Places) (e : Item) (c : Common) : Prop where
  tight : e.pad = 0
  mark : Relr.Elf.number b (e.m+4) 4 = 0
  moved : Moved d b (e.p+8) e.next (e.m+8) fun i => c.personality.isSome = true ∧ ∃ y, personAt d (e.p+8) e.next = some y ∧ Spans d y i
  person : ∀ i, c.personality = some i → ∃ y z, personAt d (e.p+8) e.next = some y ∧
    value b (d.get! (y-1)).toNat (e.m+8+(y-(e.p+8))) (t.address+(e.m+8+(y-(e.p+8))-t.offset)) b.size = .ok (a.cell i,z)

open Runtime.Frames in
/-- **How the record of a function stands in the file.** Its CIE is at `cie`. -/
structure StandsFrame (d b : ByteArray) (t : Runtime.Table) (a : Places) (e : Item) (c : Common) (r : FrameRecord) (cie : Nat) : Prop where
  back : Relr.Elf.number b (e.m+4) 4+cie = e.m+4
  moved : Moved d b (e.p+8) e.next (e.m+8) (Filled d c.contents e.p e.next r.lsda)
  zeros : ∀ i, e.m+(e.next-e.p) ≤ i → i < e.after → Relr.Elf.bytes b i = 0
  first : ∃ z, value b c.contents.pointer (e.m+8) (t.address+(e.m+8-t.offset)) b.size = .ok (a.at_ r.function,z)
  length : 0 < r.length
  room : a.at_ r.function+r.length ≤ 2^64
  long : c.contents.augmented = true → c.contents.lsda ≠ 255 → ∀ w n q w', width (c.contents.pointer%16) = .ok w → leb d e.next (e.p+8+w+w) = .ok (n,q) →
    width (c.contents.lsda%16) = .ok w' → w' ≤ n
  table : ∀ i, r.lsda = some i → ∀ w n q, width (c.contents.pointer%16) = .ok w → leb d e.next (e.p+8+w+w) = .ok (n,q) →
    (∃ z, value b c.contents.lsda (e.m+(q-e.p)) (t.address+(e.m+(q-e.p)-t.offset)) b.size = .ok (a.at_ i,z)) ∧ a.at_ i ≠ (t.address+(e.m+(q-e.p)-t.offset))%2^64

/-- What a linker owes for each record that it keeps. The CIE of a record is kept too. -/
structure Stands (f : ObjectFile) (k : Nat) (fixups : Std.HashMap Nat Fixup) (y : State) (b : ByteArray) (t : Runtime.Table) (a : Places) (all : List Item) (e : Item) : Prop where
  room : e.after ≤ b.size
  size : Relr.Elf.number b e.m 4 = e.next-e.p-4+e.pad
  small : e.next-e.p-4+e.pad < 0xfffffff0
  cie : ∀ c, y.commons[e.p]? = some c → Cie f k fixups e.p e.next c → StandsCie (f.sections[k]!).data b t a e c
  frame : ∀ (back : Int) c r, distance f f.sections[k]! fixups (e.p+4) 4 = .ok back → y.commons[((e.p+4 : Int)-back).toNat]? = some c → r ∈ y.records →
    Told f k fixups y.symbols c e.p e.next r → ∃ e' ∈ all, e'.p = ((e.p+4 : Int)-back).toNat ∧ StandsFrame (f.sections[k]!).data b t a e c r e'.m

/-- The CIE in the file. -/
def Places.common (a : Places) (c : Common) : Runtime.Frames.Common := {c.contents with personality := c.personality.map a.cell}

open Runtime.Frames in
theorem cie_reads {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {b : ByteArray} {t : Runtime.Table} {a : Places} {e : Item} {c : Common} (cie : Cie f k fixups e.p e.next c)
    (long : e.p+8 < e.next) (s : StandsCie (f.sections[k]!).data b t a e c) : common b t (e.m+8) (e.m+(e.next-e.p)) = .ok (a.common c) := by
  have ends : e.m+8+(e.next-(e.p+8)) = e.m+(e.next-e.p) := by omega
  have person := cie.person
  rw [← ends]
  refine common_moved s.moved cie.contents (fun i _ _ h => h.2) ?_
  cases named : c.personality with
  | none =>
    rw [named] at person
    have bare := person.1
    rw [bare]
    unfold Places.common
    rw [named]
    exact congrArg (fun p => {c.contents with personality := p}) bare.symm
  | some i =>
    rw [named] at person
    obtain ⟨y,z,at_,reads⟩ := s.person i named
    obtain ⟨v,some_⟩ := Option.isSome_iff_exists.mp person.1
    rw [some_]
    exact ⟨y,_,z,at_,reads,by unfold Places.common; rw [named]; rfl⟩

open Runtime.Frames in
theorem frame_reads {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {symbols : Array Symbol} {b : ByteArray} {t : Runtime.Table} {a : Places} {e : Item} {c : Common} {r : FrameRecord} {cie : Nat}
    (told : Told f k fixups symbols c e.p e.next r) (room : e.after ≤ b.size) (s : StandsFrame (f.sections[k]!).data b t a e c r cie) :
    Runtime.Frames.frame b t (a.common c) (e.m+8) e.after = .ok (a.frame r e.pad) := by
  have plain := frame_moved told (b := b) (t := t) (c' := a.common c) (table := r.lsda.map a.at_) rfl s.moved s.first s.length s.room s.long (by
    cases some_ : r.lsda with
    | none => rfl
    | some i => exact ⟨_,rfl,s.table i some_⟩)
  have grown := frame_grown (p := e.m+8) (stop := e.m+(e.next-e.p)) (last := e.after) (b := b) (c := b)
    ⟨by unfold Item.after at room; omega,room,by unfold Item.after; omega,fun _ _ _ => rfl,s.zeros⟩ plain
  rw [grown]
  simp only [Places.frame,Places.common,told.here.2.2,show e.after-(e.m+(e.next-e.p)) = e.pad by unfold Item.after; omega]

/-- What the unwinder reads for an item. -/
def Shown (y : State) (t : Runtime.Table) (a : Places) (e : Item) (g : Runtime.Frames.Record) : Prop :=
  g.offset = e.m-t.offset ∧ ((∃ c, y.commons[e.p]? = some c ∧ g.frame = none) ∨ ∃ r ∈ y.records, r.start = e.p ∧ g.frame = some (a.frame r e.pad))

/-- The records of a list that belong to those of another. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {x y l m} : R x y → Each R l m → Each R (x :: l) (y :: m)

theorem Each.left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Each R l m) : ∀ x ∈ l, ∃ y ∈ m, R x y := by
  induction h with
  | nil => intro _ h; cases h
  | cons r _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨y,m,r⟩ := ih x h; exact ⟨y,List.mem_cons_of_mem _ m,r⟩

theorem Each.right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Each R l m) : ∀ y ∈ m, ∃ x ∈ l, R x y := by
  induction h with
  | nil => intro _ h; cases h
  | cons r _ ih =>
    intro y h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨x,m,r⟩ := ih y h; exact ⟨x,List.mem_cons_of_mem _ m,r⟩

open Runtime.Frames in
/-- **The unwinder reads the records that a linker kept**, one after the other, and each says what the object says. -/
theorem run_kept {f : ObjectFile} {k : Nat} {fixups : Std.HashMap Nat Fixup} {y : State} {b : ByteArray} {t : Runtime.Table} {a : Places} {all : List Item}
    (order : all.Pairwise fun e e' => e.p < e'.p) (known : ∀ e ∈ all, e.p+8 < e.next ∧ Known f k fixups y e.p e.next)
    (cies : ∀ (i : Nat) c, y.commons[i]? = some c → ∃ n, Cie f k fixups i n c) (stands : ∀ e ∈ all, Stands f k fixups y b t a all e) : ∀ {l : List Item} {before : List Item} {m z : Nat} {C : Commons}, all = before ++ l → Chain m l z →
      (∀ e ∈ before, e.m < m ∧ ∀ c, y.commons[e.p]? = some c → C.lookup e.m = some (a.common c)) → ∃ rs D, Run b t m C rs z D ∧ Each (Shown y t a) l rs
  | [], before, m, z, C, _, chain, _ => by cases chain; exact ⟨[],C,.none,.nil⟩
  | e :: l, before, m, z, C, is, chain, held => by
    cases chain
    next rest =>
    have mem : e ∈ all := by rw [is]; simp
    obtain ⟨long,know⟩ := known e mem
    have s := stands e mem
    have size := s.size
    have after : e.m+4+Relr.Elf.number b e.m 4 = e.after := by rw [size]; unfold Item.after; omega
    have next : e.m < e.after := by omega
    suffices ∃ g D, record b t C e.m e.after = .ok (g,D) ∧ Shown y t a e ⟨e.m-t.offset,g⟩ ∧ (∀ e' ∈ before ++ [e], ∀ c, y.commons[e'.p]? = some c → D.lookup e'.m = some (a.common c)) by
      obtain ⟨g,D,one,shown,held'⟩ := this
      obtain ⟨rs,E,run,each⟩ := run_kept order known cies stands (l := l) (before := before ++ [e]) (C := D) (by rw [is]; simp) rest fun e' mem' => ⟨by
        rcases List.mem_append.mp mem' with h | h
        · have := (held e' h).1; omega
        · rw [List.mem_singleton.mp h]; exact next,held' e' mem'⟩
      exact ⟨_,E,.some ⟨by omega,by rw [size]; exact s.small⟩ (by rw [after]; exact s.room) (by rw [after]; exact one) (by rw [after]; exact run),.cons shown each⟩
    have others : ∀ (e' : Item) c, e' ∈ before → y.commons[e'.p]? = some c → ∀ v : Runtime.Frames.Common, List.lookup e'.m ((e.m,v) :: C) = some (a.common c) := fun e' c h is v => by
      have := held e' h
      rw [List.lookup_cons,show (e'.m == e.m) = false by simp; omega]
      exact this.2 c is
    unfold record
    rcases know with ⟨c,here,cie⟩ | ⟨back,c,r,not_,far,low,before_,found,mr,told⟩
    · have st := s.cie c here cie
      have tight : e.after = e.m+(e.next-e.p) := by unfold Item.after; rw [st.tight]; rfl
      refine ⟨none,(e.m,a.common c) :: C,?_,⟨rfl,.inl ⟨c,here,rfl⟩⟩,fun e' h c' is' => ?_⟩
      · simp only [st.mark,beq_self_eq_true,ite_true]
        rw [tight,cie_reads cie long st]; rfl
      · rcases List.mem_append.mp h with h | h
        · exact others e' c' h is' _
        · rw [List.mem_singleton.mp h] at is' ⊢
          rw [here] at is'; cases is'; simp
    · obtain ⟨e',mem',is',st⟩ := s.frame back c r far found mr told
      have earlier : e' ∈ before := by
        rw [is] at mem' order
        rcases List.mem_append.mp mem' with h | h
        · exact h
        · have := (List.pairwise_append.mp order).2.1
          rcases List.mem_cons.mp h with rfl | h
          · omega
          · have := (List.pairwise_cons.mp this).1 e' h; omega
      obtain ⟨lt,look⟩ := held e' earlier
      have look := look c (by rw [is']; exact found)
      have back := st.back
      refine ⟨some (a.frame r e.pad),C,?_,⟨rfl,.inr ⟨r,mr,told.here.2.1,rfl⟩⟩,fun e'' h c' is'' => ?_⟩
      · have id : (Relr.Elf.number b (e.m+4) 4 == 0) = false := by simp; omega
        simp only [id,Bool.false_eq_true,ite_false,show Relr.Elf.number b (e.m+4) 4 ≤ e.m+4 by omega,ite_true,show e.m+4-Relr.Elf.number b (e.m+4) 4 = e'.m by omega,look]
        rw [frame_reads told s.room st]; rfl
      · rcases List.mem_append.mp h with h | h
        · exact (held e'' h).2 c' is''
        · rw [List.mem_singleton.mp h] at is''
          obtain ⟨_,cie⟩ := cies _ _ is''
          exact absurd not_ cie.no_function

/-- The records of an object with one section of them. -/
theorem _root_.MachoLink.ObjectFile.explicit_records {g f : ObjectFile} (run : g.explicit = .ok f) {k : Nat} (lt : k < g.sections.size) (frames : Read.isFrames g.sections[k]! = true)
    (one : ∀ j, j < g.sections.size → Read.isFrames g.sections[j]! = true → j = k) :
    ∃ y s, section_ g k { symbols := g.symbols } = .ok (y,s) ∧ f.frames = y.records ∧ f.symbols = y.symbols := by
  unfold ObjectFile.explicit at run
  have run := Pieces.label_ok.mp run
  simp only at run
  obtain ⟨z,loop,run⟩ := bind_ok.mp run
  cases run
  have done := Pieces.range_loop (I := fun n (s : State × Array Section) => (n ≤ k → s.1 = { symbols := g.symbols }) ∧
      (k < n → ∃ s', section_ g k { symbols := g.symbols } = .ok (s.1,s'))) (fun n lt b r now one' => by
    split at one'
    · next frames' =>
      obtain ⟨⟨y,s⟩,ran,one'⟩ := bind_ok.mp one'
      cases one'
      have ran := Pieces.label_ok.mp ran
      obtain rfl := one n lt frames'
      rw [now.1 (Nat.le_refl _)] at ran
      exact ⟨_,rfl,fun h => by omega,fun _ => ⟨s,ran⟩⟩
    · next other =>
      cases one'
      refine ⟨_,rfl,fun h => now.1 (by omega),fun h => ?_⟩
      by_cases e : n = k
      · subst e; exact absurd frames other
      · exact now.2 (by omega)) ⟨fun _ => rfl,fun h => absurd h (Nat.not_lt_zero _)⟩ loop
  obtain ⟨s,ran⟩ := done.2 lt
  exact ⟨z.1,s,ran,rfl,rfl⟩

/-- The relocations of a section by their places. -/
def fixupsAt (s : Section) : Std.HashMap Nat Fixup := s.fixups.foldl (fun (m : Std.HashMap Nat Fixup) q => m.insert q.offset q) {}

theorem fixupsAt_none {s : Section} {p : Nat} (none_ : ∀ q ∈ s.fixups, q.offset ≠ p) : (fixupsAt s)[p]? = none := by
  unfold fixupsAt
  rw [← Array.foldl_toList]
  have none_ : ∀ q ∈ s.fixups.toList, q.offset ≠ p := fun q h => none_ q (by simpa using h)
  suffices ∀ m : Std.HashMap Nat Fixup, m[p]? = none → (s.fixups.toList.foldl (fun (m : Std.HashMap Nat Fixup) q => m.insert q.offset q) m)[p]? = none from this _ (by simp)
  revert none_
  generalize s.fixups.toList = l
  induction l with
  | nil => intro _ m h; exact h
  | cons q l ih =>
    intro none_ m h
    refine ih (fun q h => none_ q (List.mem_cons_of_mem _ h)) _ ?_
    rw [Std.HashMap.getElem?_insert,ite_eq_right (by simpa using none_ q List.mem_cons_self)]; exact h

/-- **What the Lean linker knows of the unwind records of an object**, which are in section `k` of it. `g` is the file as it was read, and `f` has the relocations and
symbols that `ObjectFile.explicit` adds. `y` is what it knows at the end, and `ps` are the records. -/
structure Read (g f : ObjectFile) (k : Nat) (y : State) (ps : List (Nat × Nat)) : Prop where
  records : f.frames = y.records
  symbols : f.symbols = y.symbols
  known : ∀ e ∈ ps, e.1+8 < e.2 ∧ e.2 ≤ (g.sections[k]!).data.size ∧ field (g.sections[k]!).data e.1 4 = .ok (e.2-e.1-4) ∧ e.2-e.1-4 < 0xfffffff0 ∧ Known g k (fixupsAt g.sections[k]!) y e.1 e.2
  only : ∀ r ∈ y.records, ∃ e ∈ ps, r.start = e.1 ∧ OfFunction g k (fixupsAt g.sections[k]!) e.1
  cies : ∀ (i : Nat) c, y.commons[i]? = some c → ∃ e ∈ ps, e.1 = i ∧ Cie g k (fixupsAt g.sections[k]!) i e.2 c
  single : ∀ r ∈ y.records, ∀ r' ∈ y.records, r.start = r'.start → r = r'

theorem explicit_read {g f : ObjectFile} (run : g.explicit = .ok f) {k : Nat} (lt : k < g.sections.size) (frames : Read.isFrames g.sections[k]! = true)
    (one : ∀ j, j < g.sections.size → Read.isFrames g.sections[j]! = true → j = k) : ∃ y ps, Read g f k y ps := by
  obtain ⟨y,s,ran,records,symbols⟩ := g.explicit_records run lt frames one
  obtain ⟨ps,all⟩ := section_ok ran
  obtain ⟨_,known,only,cies⟩ := records_known all fun i c h => by simp at h
  exact ⟨y,ps,records,symbols,fun e m => (known e m).2,fun r h => (only r h).resolve_left (by simp),fun i c h => (cies i c h).resolve_left (by simp),
    records_single all (by simp) (by simp)⟩

/-- Where the record of a function is among them. -/
theorem Read.at_ {g f : ObjectFile} {k : Nat} {y : State} {ps : List (Nat × Nat)} (read : Read g f k y ps) {r : FrameRecord} (mem : r ∈ f.frames) {n : Nat}
    (size : field (g.sections[k]!).data r.start 4 = .ok n) : (r.start,r.start+4+n) ∈ ps := by
  obtain ⟨e,me,start,_⟩ := read.only r (read.records ▸ mem)
  obtain ⟨long,_,size',_⟩ := read.known e me
  rw [← start,size] at size'
  cases size'
  rw [show (r.start,r.start+4+(e.2-r.start-4)) = e by rw [start]; exact Prod.ext rfl (by simp only; omega)]; exact me

theorem Read.cie_at {g f : ObjectFile} {k : Nat} {y : State} {ps : List (Nat × Nat)} (read : Read g f k y ps) {i n : Nat} {c : Common} (here : y.commons[i]? = some c)
    (size : field (g.sections[k]!).data i 4 = .ok n) : (i,i+4+n) ∈ ps ∧ Cie g k (fixupsAt g.sections[k]!) i (i+4+n) c := by
  obtain ⟨e,me,rfl,cie⟩ := read.cies i c here
  obtain ⟨long,_,size',_⟩ := read.known e me
  rw [size] at size'
  cases size'
  rw [show e.1+4+(e.2-e.1-4) = e.2 by omega]; exact ⟨me,cie⟩

/-- **An object's records in the image.** The linker kept those of `items`. The unwinder reads them one after the other, and what it learns is what the Lean linker knows. -/
theorem Read.reads {g f : ObjectFile} {k : Nat} {y : State} {ps : List (Nat × Nat)} (read : Read g f k y ps) {b : ByteArray} {t : Runtime.Table} {a : Places} {items : List Item}
    (order : items.Pairwise fun e e' => e.p < e'.p) (own : ∀ e ∈ items, (e.p,e.next) ∈ ps) (stands : ∀ e ∈ items, Stands g k (fixupsAt g.sections[k]!) y b t a items e)
    {m z : Nat} (chain : Chain m items z) (C : Runtime.Frames.Commons) : ∃ rs D, Runtime.Frames.Run b t m C rs z D ∧
      (∀ r ∈ rs, ∀ h, r.frame = some h → ∃ v ∈ f.frames, ∃ pad, (∃ e ∈ items, v.start = e.p) ∧ h = a.frame v pad) ∧
      ∀ v ∈ f.frames, (∃ e ∈ items, v.start = e.p) → ∃ r ∈ rs, ∃ pad, r.frame = some (a.frame v pad) := by
  obtain ⟨rs,D,run,each⟩ := run_kept (a := a) (C := C) order (fun e m => ⟨(read.known _ (own e m)).1,(read.known _ (own e m)).2.2.2.2⟩)
    (fun i c h => by obtain ⟨e,_,_,cie⟩ := read.cies i c h; exact ⟨_,cie⟩) stands (before := []) (by simp) chain (by simp)
  refine ⟨rs,D,run,fun r mr h is => ?_,fun v mv ⟨e,me,start⟩ => ?_⟩
  · obtain ⟨e,me,_,⟨_,_,none_⟩ | ⟨v,mv,start,is'⟩⟩ := each.right r mr
    · rw [none_] at is; cases is
    · rw [is'] at is; cases is
      exact ⟨v,by rw [read.records]; exact mv,_,⟨e,me,start⟩,rfl⟩
  · rw [read.records] at mv
    obtain ⟨r,mr,_,⟨c,here,_⟩ | ⟨v',mv',start',is⟩⟩ := each.left e me
    · obtain ⟨_,_,_,cie⟩ := read.cies _ c here
      obtain ⟨_,_,start',function⟩ := read.only v mv
      rw [← start',start] at function
      exact absurd function cie.no_function
    · obtain rfl := read.single v mv v' mv' (start.trans start'.symm)
      exact ⟨r,mr,_,is⟩

#print axioms records_known
#print axioms run_kept
#print axioms Read.reads
end MachoLink.Frames
