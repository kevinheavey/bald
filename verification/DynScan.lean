import DynLink
import DynScanMir

/-! Contracts of the common relocation scan loop, independent of the
target hook's class type. Consumed rows are still references. -/
namespace Relr.Dynamic.Scan
open Wire

theorem dispatch (a : Arch) : Mir.scanner a =
    match a with
    | .X86 => "i386"
    | .X86_64 => "x86_64"
    | .Arm | .ArmBe => "arm"
    | .Aarch64 | .Aarch64Be => "aarch64"
    | .S390x => "s390x"
    | .M68k => "m68k"
    | .LoongArch32 | .LoongArch64 => "loongarch64"
    | .Sh4 | .Sh4Be => "sh4"
    | .Sparc64 => "sparc64"
    | .Ppc32 => "ppc32"
    | .Ppc64 => "ppc64::<V2>"
    | .Ppc64Be => "ppc64::<V2Be>"
    | .Ppc64V1 => "ppc64::<V1>"
    | .Riscv32 | .Riscv32Be => "riscv64::<true>"
    | .Riscv64 | .Riscv64Be => "riscv64::<false>" := by cases a <;> rfl

theorem visit (drop merge frame debug alloc : Bool) :
    Mir.sectionRoute drop merge frame debug alloc = 2 ↔
      ¬drop ∧ ¬merge ∧ ¬frame ∧ (debug ∨ alloc) := by
  cases drop <;> cases merge <;> cases frame <;> cases debug <;> cases alloc <;> decide

theorem recorded (debug alloc absolute : Bool) :
    Mir.remember debug alloc absolute = ((!debug || alloc) && absolute) := by
  cases debug <;> cases alloc <;> rfl

theorem lookup (en hook common ppc v2 strict abs global : Bool) :
    Mir.collect en hook common ppc v2 strict abs global =
      (en && hook && !((common || (ppc && v2 && strict)) && abs && global)) := by
  cases common <;> cases ppc <;> cases v2 <;> cases strict <;> cases abs <;> cases global <;> cases en <;> cases hook <;> rfl

theorem targets (all alloc target lld pic abs direct : Bool) :
    Mir.push all alloc target lld pic abs direct =
      ((all || alloc) && target && !(alloc && !lld && pic && abs && direct)) := by
  cases all <;> cases alloc <;> cases lld <;> cases pic <;> cases abs <;> cases target <;> rfl

structure Hook (α : Type) where
  absolute : Bool
  resolves : Bool
  consume : Nat
  output : Option α
  failure : Option String := none

structure Policy (ι α : Type) where
  loose : Bool
  debug : Bool
  alloc : Bool
  outOfRange : ι → Bool
  imported : ι → Bool
  global : ι → Bool
  classify : ι → Except String (Option (Hook α))

structure Step (α : Type) where
  saved : Bool := false
  consume : Nat := 0
  output : Option α := none

def advance (p : Policy ι α) (i : ι) : Except String (Step α) :=
  if Mir.bad p.loose (p.outOfRange i) then .error "bad symbol index" else
  match p.classify i with
  | .error err => .error err
  | .ok none => .ok {}
  | .ok (some h) =>
    let saved := Mir.remember p.debug p.alloc h.absolute
    if !h.resolves then .ok {saved} else
    match h.failure with
    | some e => .error e
    | none => .ok ⟨saved,h.consume,h.output⟩

theorem invalid (p : Policy ι α) (i : ι) (loose : p.loose) (bad : p.outOfRange i) :
    advance p i = .error "bad symbol index" := by simp [advance,Mir.bad,loose,bad]

theorem unresolved (p : Policy ι α) (i : ι) (h : Hook α)
    (well : Mir.bad p.loose (p.outOfRange i) = false) (classed : p.classify i = .ok (some h))
    (skip : h.resolves = false) :
    advance p i = .ok ⟨(!p.debug || p.alloc) && h.absolute,0,none⟩ := by
  simp [advance,well,classed,skip,recorded]

structure Group (ι α : Type) where
  lead : ι
  step : Step α
  rest : List ι

def run (p : Policy ι α) : Nat → List ι → Except String (List (Group ι α))
  | _, [] => .ok []
  | 0, _::_ => .error "short scan budget"
  | k+1, x::xs => do
    let s ← advance p x
    if s.consume > xs.length then throw "truncated relaxed sequence" else
    let gs ← run p k (xs.drop s.consume)
    return ⟨x,s,xs.take s.consume⟩::gs

inductive Trace (p : Policy ι α) : List ι → List (Group ι α) → Prop
  | nil : Trace p [] []
  | cons {i s before after gs}
      (one : advance p i = .ok s) (span : before.length = s.consume)
      (tail : Trace p after gs) :
      Trace p (i::(before ++ after)) (⟨i,s,before⟩::gs)

theorem trace {p : Policy ι α} {is : List ι} {gs : List (Group ι α)} {k : Nat}
    (ok : run p k is = .ok gs) : Trace p is gs := by
  induction k generalizing is gs with
  | zero => cases is <;> cases ok; exact .nil
  | succ k ih =>
    cases is with
    | nil => cases ok; exact .nil
    | cons x xs =>
      rw [run] at ok
      obtain ⟨s,hs,ok⟩ := Dir.bound ok
      split at ok
      · contradiction
      · rename_i h
        obtain ⟨tail,ht,ok⟩ := Dir.bound ok
        cases ok
        have z := Trace.cons hs (List.length_take_of_le (Nat.le_of_not_gt h)) (ih ht)
        rw [List.take_append_drop] at z
        exact z

theorem replay {p : Policy ι α} {is : List ι} {gs : List (Group ι α)}
    (h : Trace p is gs) (k : Nat) (enough : gs.length ≤ k) : run p k is = .ok gs := by
  induction h generalizing k with
  | nil => cases k <;> rfl
  | @cons i s before after gs one span _ ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      have len : ¬s.consume > (before ++ after).length := by simp [← span]
      have drop : (before ++ after).drop s.consume = after := by simp [← span]
      have take : (before ++ after).take s.consume = before := by simp [← span]
      simp only [run,one,Bind.bind,Except.bind,ite_eq_right len,drop,take,ih k (by simpa using enough)]
      try rfl

def flattened (gs : List (Group ι α)) := gs.flatMap fun g => g.lead :: g.rest

theorem partition {p : Policy ι α} {is : List ι} {gs : List (Group ι α)}
    (h : Trace p is gs) : flattened gs = is ∧ gs.length ≤ is.length := by
  induction h with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons _ _ _ ih =>
    simp [flattened] at ih ⊢
    exact ⟨ih.1,by omega⟩

theorem unique {p : Policy ι α} {is : List ι} {a b : List (Group ι α)}
    (h : Trace p is a) (k : Trace p is b) : a = b :=
  Except.ok.inj ((replay h _ (partition h).2).symm.trans (replay k _ (partition k).2))

def relaxed (p : Policy ι α) (gs : List (Group ι α)) :=
  gs.flatMap fun g => g.rest.filter fun i => Mir.note (p.global i) (p.imported i)

theorem consumed (p : Policy ι α) (gs : List (Group ι α)) (i : ι) :
    i ∈ relaxed p gs ↔ (∃ g ∈ gs, i ∈ g.rest) ∧ p.global i ∧ p.imported i := by
  simp [relaxed,Mir.note,← exists_and_right,and_assoc]

/-- One file at the deferred-symbol check. Eligible rows are the live
relocations examined for the current symbol. A consumed key identifies a
section and an offset within this file. -/
structure DeferredFile (ι α : Type) where
  policy : Policy ι α
  groups : List (Group ι α)
  deferred : ι → Bool
  site : ι → Nat × Nat
  eligible : List ι
  same : ι → Bool

def DeferredFile.consumedSites (f : DeferredFile ι α) :=
  f.groups.flatMap fun g =>
    (g.rest.filter fun i => Mir.noteDeferred (f.policy.global i) (f.deferred i)).map f.site

theorem recordedSite (f : DeferredFile ι α) (s : Nat × Nat) :
    s ∈ f.consumedSites ↔ ∃ g ∈ f.groups, ∃ i ∈ g.rest,
      f.policy.global i ∧ f.deferred i ∧ f.site i = s := by
  simp [DeferredFile.consumedSites,Mir.noteDeferred,and_assoc]

def DeferredFile.locations (f : DeferredFile ι α) :=
  let sites := f.consumedSites
  f.eligible.filter fun i => Mir.surviving (f.same i) (sites.contains (f.site i))

/-- For arbitrary scan groups and eligible rows, a deferred reference
survives exactly when its file lacks a matching consumed site. -/
theorem warning (files : List (DeferredFile ι α)) :
    Mir.warnDeferred (files.flatMap DeferredFile.locations).isEmpty = true ↔
      ∃ f ∈ files, ∃ i ∈ f.eligible, f.same i ∧
        ¬ ∃ g ∈ f.groups, ∃ j ∈ g.rest, f.policy.global j ∧ f.deferred j ∧ f.site j = f.site i := by
  have nonempty (xs : List ι) : Mir.warnDeferred xs.isEmpty = true ↔ ∃ i, i ∈ xs := by
    cases xs <;> simp [Mir.warnDeferred]
  have absent (xs : List (Nat × Nat)) (s : Nat × Nat) : xs.contains s = false ↔ s ∉ xs := by
    rw [Bool.eq_false_iff,ne_eq,List.contains_iff_exists_mem_beq]
    simp
  rw [nonempty]
  simp only [List.mem_flatMap,DeferredFile.locations,List.mem_filter,Mir.surviving,Bool.and_eq_true,
    Bool.not_eq_true',absent,recordedSite]
  constructor
  · rintro ⟨i,f,hf,hi,hm,hs⟩
    exact ⟨f,hf,i,hi,hm,hs⟩
  · rintro ⟨f,hf,i,hi,hm,hs⟩
    exact ⟨i,f,hf,hi,hm,hs⟩

theorem direct (a : Arch) (v2 preemptible zero : Bool) (addend : Int) :
    Mir.direct (layout a).machine (addend != 0) v2 preemptible zero =
    ((addend == 0) &&
      match a with
      | .X86_64 | .Riscv32 | .Riscv32Be | .Riscv64 | .Riscv64Be => true
      | .Ppc64 | .Ppc64Be | .Ppc64V1 => v2
      | .Ppc32 => preemptible
      | .X86 | .Arm | .ArmBe => zero
      | _ => false) := by
  by_cases eq : addend = 0
  · subst addend; cases a <;> rfl
  · simp [Mir.direct,eq]

/-- Independent decoding of every x86-64 fast scan class. Unclassified
opcodes are zero, including all opcodes outside the table. -/
def xClass (pie shared symbols noOverflow absolute : Bool) (k : Nat) :=
  let cls := fun (flags kind : Nat) => 1 + flags + kind*16 + if symbols then 128 else 0
  let pc := if pie && absolute then 8 else 0
  let narrow := if pie then 4 else 0
  if k == 0 then cls 0 0
  else if k == 1 then cls 2 (if shared then 2 else 6)
  else if [2,13,15,24,25].contains k then cls pc 1
  else if [4,31].contains k then cls pc 3
  else if [26,29].contains k then cls 0 1
  else if [10,11].contains k then
    if pie && noOverflow then if k == 10 then cls 2 2 else cls 0 0
    else cls narrow (if shared then 1 else 6)
  else if [12,14].contains k then cls narrow 1
  else if [17,21].contains k then cls 0 (if shared then 5 else 4)
  else if [18,23].contains k then cls (if shared then 8 else 0) 4
  else if [32,33].contains k then cls 0 7
  else if [3,9,19,20,22,27,28,30,34,35].contains k || (41 ≤ k && k ≤ 51) then cls 8 0
  else 0

theorem classBound (p s y n a : Bool) (k : Nat) (large : k ≥ 52) :
    xClass p s y n a k = 0 := by
  simp [xClass]
  repeat rw [ite_eq_right (by omega)]

theorem overflow (shared symbols absolute : Bool) :
    xClass true shared symbols true absolute 10 = (if symbols then 163 else 35) ∧
    xClass true shared symbols true absolute 11 = (if symbols then 129 else 1) := by
  cases symbols <;> exact ⟨rfl,rfl⟩

end Relr.Dynamic.Scan
