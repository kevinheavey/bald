import TraceRow

/-! A row of a table for stack traces says the same after Bald moved it. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceTable TraceStore TraceRow
open SystemLink (Machine)
namespace TraceMove
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- How many bytes a step has for its distance. -/
def width (form : List Nat) : Option Nat := match form.headD 0 % 16 with
  | 0 => some 1
  | 1 => some 2
  | 2 => some 4
  | _ => none

/-- The walk over the steps depends only on their bytes. -/
theorem steps_move {b b' : ByteArray} {w stop stop' : Nat} : ∀ (n p p' e : Nat), SystemLink.Traces.stepsEnd b w stop n p = some e →
    (∀ i, p+i < e → Relr.Elf.bytes b' (p'+i) = Relr.Elf.bytes b (p+i)) → p'+(e-p) ≤ stop' →
    p ≤ e ∧ SystemLink.Traces.stepsEnd b' w stop' n p' = some (p'+(e-p)) := by
  intro n
  induction n with
  | zero =>
    intro p p' e walk _ room
    simp only [SystemLink.Traces.stepsEnd] at walk
    split at walk
    · cases Option.some.inj walk
      exact ⟨Nat.le_refl _,by simp only [SystemLink.Traces.stepsEnd]; rw [ite_eq_left (by omega)]; congr 1; omega⟩
    · cases walk
  | succ n ih =>
    intro p p' e walk same room
    simp only [SystemLink.Traces.stepsEnd] at walk
    obtain ⟨_,g1,walk⟩ := Option.bind_eq_some_iff.mp walk
    obtain ⟨_,g2,walk⟩ := Option.bind_eq_some_iff.mp walk
    have known : (Relr.Elf.bytes b (p+w)/32%4 != 3) = true := by
      cases h : (Relr.Elf.bytes b (p+w)/32%4 != 3) with
      | true => rfl
      | false => simp [guard,h] at g2
    generalize step : w+1+Relr.Elf.bytes b (p+w)/2%16*2^(Relr.Elf.bytes b (p+w)/32%4) = k at *
    have later : p+w+1+Relr.Elf.bytes b (p+w)/2%16*2^(Relr.Elf.bytes b (p+w)/32%4) = p+k := by omega
    rw [later] at walk
    have mono : ∀ n p e, SystemLink.Traces.stepsEnd b w stop n p = some e → p ≤ e := by
      intro n
      induction n with
      | zero => intro p e h; simp only [SystemLink.Traces.stepsEnd] at h; split at h <;> [(cases Option.some.inj h; exact Nat.le_refl _); cases h]
      | succ n ih =>
        intro p e h
        simp only [SystemLink.Traces.stepsEnd] at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        have := ih _ _ h; omega
    have up := mono _ _ _ walk
    obtain ⟨_,walk'⟩ := ih (p+k) (p'+k) e walk (fun i lt => by have := same (k+i) (by omega); rw [Nat.add_assoc,Nat.add_assoc]; exact this) (by omega)
    refine ⟨by omega,?_⟩
    have byte := same w (by omega)
    simp only [SystemLink.Traces.stepsEnd,byte,known,guard,ite_true]
    rw [ite_eq_left (by omega),show p'+w+1+Relr.Elf.bytes b (p+w)/2%16*2^(Relr.Elf.bytes b (p+w)/32%4) = p'+k by omega,
      show p'+(e-p) = p'+k+(e-(p+k)) by omega]
    exact walk'

/-- What a row says, and where. `block` is what version 3 has in front of the steps, and the first step in version 2. -/
structure Reads (m : Machine) (b : ByteArray) (version p block size count : Nat) (form : List Nat) (length : Nat) : Prop where
  size : m.read b (p+sizeAt version) 4 = size
  two : version = 2 → m.read b (p+12) 4 = count ∧ form = [Relr.Elf.bytes b (p+16),Relr.Elf.bytes b (p+17)]
  three : version = 3 → m.read b block 2 = count ∧ form = [Relr.Elf.bytes b (block+2),Relr.Elf.bytes b (block+3),Relr.Elf.bytes b (block+4)]
  steps : ∃ w, width form = some w ∧ ∀ stop, block+(if version = 3 then 5 else 0)+length ≤ stop →
    SystemLink.Traces.stepsEnd b w stop count (block+(if version = 3 then 5 else 0)) = some (block+(if version = 3 then 5 else 0)+length)

theorem steps_fit {b : ByteArray} {w stop : Nat} : ∀ (n p e : Nat), SystemLink.Traces.stepsEnd b w stop n p = some e → e ≤ stop := by
  intro n
  induction n with
  | zero => intro p e h; simp only [SystemLink.Traces.stepsEnd] at h; split at h <;> [(cases Option.some.inj h; assumption); cases h]
  | succ n ih =>
    intro p e h
    simp only [SystemLink.Traces.stepsEnd] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact ih _ _ h

/-- The end of `SystemLink.Traces.row`. -/
def ends (m : Machine) (b : ByteArray) (stop at_ first count field : Nat) (form : List Nat) : Option SystemLink.Traces.Row := do
  let wide ← width form
  let last ← SystemLink.Traces.stepsEnd b wide stop count first
  return ⟨at_,SystemLink.Traces.signed (8*field) (m.read b at_ field),m.read b (at_+field) 4,form,count,first,last-first⟩

theorem over {α : Type} (x : Nat) (f : Nat → Option α) :
    (match x with | 0 => some 1 >>= f | 1 => some 2 >>= f | 2 => some 4 >>= f | _ => none >>= f) =
      (match x with | 0 => some 1 | 1 => some 2 | 2 => some 4 | _ => none) >>= f := by
  split <;> rfl

theorem row_two {m : Machine} {b : ByteArray} {index steps stop i : Nat} : SystemLink.Traces.row m b 2 index steps stop i =
    ends m b stop (index+i*20) (steps+m.read b (index+i*20+8) 4) (m.read b (index+i*20+12) 4) 4
      [Relr.Elf.bytes b (index+i*20+16),Relr.Elf.bytes b (index+i*20+17)] := by
  unfold SystemLink.Traces.row ends width
  dsimp only [SystemLink.Traces.stride,Nat.reduceBEq,Bool.false_eq_true,ite_false,List.headD]
  simp only [Nat.reduceBEq,Bool.false_eq_true,ite_false,pure_bind]
  exact over _ _

theorem row_three {m : Machine} {b : ByteArray} {index steps stop i : Nat} : SystemLink.Traces.row m b 3 index steps stop i =
    if steps+m.read b (index+i*16+12) 4+5 ≤ stop then
      ends m b stop (index+i*16) (steps+m.read b (index+i*16+12) 4+5) (m.read b (steps+m.read b (index+i*16+12) 4) 2) 8
        [Relr.Elf.bytes b (steps+m.read b (index+i*16+12) 4+2),Relr.Elf.bytes b (steps+m.read b (index+i*16+12) 4+3),Relr.Elf.bytes b (steps+m.read b (index+i*16+12) 4+4)]
    else none := by
  unfold SystemLink.Traces.row ends width
  dsimp only [SystemLink.Traces.stride,Nat.reduceBEq,ite_true,List.headD]
  simp only [Nat.reduceBEq,ite_true,pure_bind,guard]
  split
  · exact over _ _
  · rfl

theorem reads_of {m : Machine} {b : ByteArray} {version index steps stop i : Nat} (mix : version = 2 ∨ version = 3) {w : SystemLink.Traces.Row}
    (read : SystemLink.Traces.row m b version index steps stop i = some w) :
    ∃ block, w.first = block+(if version = 3 then 5 else 0) ∧ w.first+w.length ≤ stop ∧ Reads m b version w.site block w.size w.count w.form w.length := by
  have tail : ∀ (at_ first count field : Nat) (form : List Nat), ends m b stop at_ first count field form = some w →
      w.site = at_ ∧ w.size = m.read b (at_+field) 4 ∧ w.form = form ∧ w.count = count ∧ w.first = first ∧ first+w.length ≤ stop ∧
        ∃ wide, width form = some wide ∧ ∀ stop', first+w.length ≤ stop' → SystemLink.Traces.stepsEnd b wide stop' count first = some (first+w.length) := by
    intro at_ first count field form h
    obtain ⟨wide,isWide,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last,walk,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have fit := steps_fit _ _ _ walk
    have up := (steps_move count first first last walk (fun _ _ => rfl) (by omega : first+(last-first) ≤ first+(last-first))).1
    refine ⟨rfl,rfl,rfl,rfl,rfl,by dsimp only; omega,wide,isWide,fun stop' room => ?_⟩
    exact (steps_move count first first last walk (fun _ _ => rfl) room).2
  rcases mix with e | e <;> subst e
  · rw [row_two] at read
    obtain ⟨a1,a2,a3,a4,a5,a6,wide,a7,a8⟩ := tail _ _ _ _ _ read
    refine ⟨_,by rw [a5]; rfl,by rw [a5]; exact a6,?_⟩
    rw [a1,a2,a3,a4]
    exact ⟨rfl,fun _ => ⟨rfl,rfl⟩,fun no => absurd no (by decide),wide,a7,a8⟩
  · rw [row_three] at read
    split at read
    case isFalse => cases read
    obtain ⟨a1,a2,a3,a4,a5,a6,wide,a7,a8⟩ := tail _ _ _ _ _ read
    refine ⟨_,by rw [a5]; rfl,by rw [a5]; exact a6,?_⟩
    rw [a1,a2,a3,a4]
    exact ⟨rfl,fun no => absurd no (by decide),fun _ => ⟨rfl,rfl⟩,wide,a7,a8⟩

/-- The row that the claim's reader finds, given what is there. -/
theorem row_of {m : Machine} {b : ByteArray} {version index steps stop i block size count length : Nat} {form : List Nat} (mix : version = 2 ∨ version = 3)
    (told : m.read b (index+i*SystemLink.Traces.stride version+sizeAt version+4) 4 = block-steps) (le : steps ≤ block)
    (reads : Reads m b version (index+i*SystemLink.Traces.stride version) block size count form length)
    (fit : block+(if version = 3 then 5 else 0)+length ≤ stop) :
    SystemLink.Traces.row m b version index steps stop i = some ⟨index+i*SystemLink.Traces.stride version,
      SystemLink.Traces.signed (8*sizeAt version) (m.read b (index+i*SystemLink.Traces.stride version) (sizeAt version)),size,form,count,
      block+(if version = 3 then 5 else 0),length⟩ := by
  obtain ⟨size_,two_,three_,wide,isWide,walk⟩ := reads
  have walk := walk stop fit
  rcases mix with e | e <;> subst e
  · obtain ⟨c,f⟩ := two_ rfl
    subst f
    have told : m.read b (index+i*20+8) 4 = block-steps := told
    have far : steps+m.read b (index+i*20+8) 4 = block := by omega
    have c : m.read b (index+i*20+12) 4 = count := c
    have size_ : m.read b (index+i*20+4) 4 = size := size_
    have walk : SystemLink.Traces.stepsEnd b wide stop count block = some (block+length) := walk
    rw [row_two,far,c]
    unfold ends
    have isWide : width [Relr.Elf.bytes b (index+i*20+16),Relr.Elf.bytes b (index+i*20+17)] = some wide := isWide
    rw [isWide]
    simp [walk,size_,sizeAt,SystemLink.Traces.stride]
  · obtain ⟨c,f⟩ := three_ rfl
    subst f
    have told : m.read b (index+i*16+12) 4 = block-steps := told
    have far : steps+m.read b (index+i*16+12) 4 = block := by omega
    have size_ : m.read b (index+i*16+8) 4 = size := size_
    have walk : SystemLink.Traces.stepsEnd b wide stop count (block+5) = some (block+5+length) := walk
    have fit : block+5+length ≤ stop := fit
    rw [row_three,far,c,ite_eq_left (by omega)]
    unfold ends
    rw [isWide]
    simp [walk,size_,sizeAt,SystemLink.Traces.stride]

end TraceMove
