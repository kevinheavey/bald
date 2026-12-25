import ShortThreadProofs

/-! The detailed description of a static program implies the short one. This is the part about the relocations of a whole section. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr
open LinkReference.TlsLower (Form gdForm)

variable {c : Case} {first last : Nat} {x : Inputs} {l : Layout} {base file : Nat} {d : SystemLink.Contribution}

/-- An invariant of a loop that can fail. -/
theorem option_loop {β : Type} {n : Nat} {f : Nat → β → Option (ForInStep β)} {b c : β} {I : Nat → β → Prop}
    (step : ∀ i < n, ∀ b r, I i b → f i b = some r → ∃ c, r = .yield c ∧ I (i+1) c)
    (ok : forIn [:n] b f = some c) (start : I 0 b) : I n c := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at ok
  suffices h : ∀ (k s : Nat) (b : β), s+k = n → I s b → forIn (List.range' s k 1) b f = some c → I n c from h n 0 b (by omega) start ok
  intro k
  induction k with
  | zero => intro s b eq inv ok; cases ok; exact (show s = n by omega) ▸ inv
  | succ k ih =>
    intro s b eq inv ok
    rw [List.range'_succ,List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨d,rfl,next⟩ := step s (by omega) b r inv first
    exact ih (s+1) d (by omega) next ok

theorem mapM_each {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, mem => by cases mem
  | z::xs, ys, ok, x, mem => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs,more,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,List.mem_cons_self,one⟩
    · obtain ⟨w,hw,eq⟩ := mapM_each more x mem
      exact ⟨w,List.mem_cons_of_mem _ hw,eq⟩

/-- The relocations that say where offsets in the block of a thread count from. -/
def anchor (c : Case) (file : Nat) (r : SystemLink.Reloc) : Bool :=
  r.code == 20 || [34,45].contains r.code && c.label (c.link.key file r.symbol) == Case.moduleBase

/-- What `Case.changes` finds for relocation `n`, if the one before it did not take it with it: one accepted change. `takes` says that
the next relocation belongs to this one. -/
def Found (c : Case) (base file : Nat) (d : SystemLink.Contribution) (from_ : Option Nat) (n : Nat) (takes : Bool) (ch : Case.Change) : Prop :=
  let r := d.relocs[n]!
  if Case.threadCode r.code then ∃ acc, c.access base file d r d.relocs[n+1]? from_ = some acc ∧ acc.ok = true ∧ acc.change = ch ∧ takes = acc.joined
  else takes = false ∧ ∃ rule, SystemLink.X86.rule r.code = some rule ∧ c.field base file d r rule = some ch

/-- What `Case.changes` accepts, one relocation after the other. -/
theorem changes_each {cs : List Case.Change} (ok : c.changes base file d = some cs) : ∃ from_ : Option Nat,
    (∀ n < d.relocs.size, anchor c file d.relocs[n]! = true → ∃ acc, c.access base file d d.relocs[n]! d.relocs[n+1]? none = some acc ∧ acc.start = from_) ∧
    ((∀ n < d.relocs.size, anchor c file d.relocs[n]! = false) → from_ = none) ∧
    ∃ skipped : Nat → Bool, skipped 0 = false ∧
      (∀ n < d.relocs.size, if skipped n = true then skipped (n+1) = false else ∃ ch ∈ cs, Found c base file d from_ n (skipped (n+1)) ch) ∧
      ∀ ch ∈ cs, ∃ n < d.relocs.size, skipped n = false ∧ Found c base file d from_ n (skipped (n+1)) ch := by
  unfold Case.changes at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨starts,listed,_,same,s,loop,ok⟩ := ok
  cases ok
  refine ⟨starts.headD none,?_,?_,?_⟩
  · intro n lt yes
    obtain ⟨y,mem,at_⟩ := mapM_each listed n (List.mem_filter.mpr ⟨List.mem_range.mpr lt,yes⟩)
    obtain ⟨acc,found,rfl⟩ := Option.map_eq_some_iff.mp at_
    exact ⟨acc,found,beq_iff_eq.mp (List.all_eq_true.mp (guard_some.mp same) _ mem)⟩
  · intro none_
    have : ((List.range d.relocs.size).filter fun n => anchor c file d.relocs[n]!) = [] :=
      List.filter_eq_nil_iff.mpr fun n mem => by rw [none_ n (List.mem_range.mp mem)]; exact Bool.false_ne_true
    replace listed : ((List.range d.relocs.size).filter fun n => anchor c file d.relocs[n]!).mapM _ = some starts := listed
    rw [this] at listed
    cases listed
    rfl
  · have done := option_loop (I := fun i (s : List Case.Change × Bool × _) => ∃ sk : Nat → Bool, sk 0 = false ∧ sk i = s.2.1 ∧
        (∀ n < i, if sk n = true then sk (n+1) = false else ∃ ch ∈ s.1, Found c base file d (starts.headD none) n (sk (n+1)) ch) ∧
        ∀ ch ∈ s.1, ∃ n < i, sk n = false ∧ Found c base file d (starts.headD none) n (sk (n+1)) ch) ?_ loop
      ⟨fun _ => false,rfl,rfl,fun n lt => absurd lt (Nat.not_lt_zero n),fun ch mem => by cases mem⟩
    · obtain ⟨sk,zero,_,all,made⟩ := done
      exact ⟨sk,zero,fun n lt => by
        have := all n lt
        split at this
        · rename_i yes; rw [ite_eq_left yes]; exact this
        · rename_i no
          rw [ite_eq_right no]
          obtain ⟨ch,mem,found⟩ := this
          exact ⟨ch,List.mem_reverse.mpr mem,found⟩,fun ch mem => made ch (List.mem_reverse.mp mem)⟩
    · intro i lt s r ⟨sk,zero,now,all,made⟩ step
      -- Extend the record of skipped relocations by one.
      have extend : ∀ (next : Bool) (out : List Case.Change) (rest : Std.HashMap Key Bool), (∀ ch ∈ s.1, ch ∈ out) →
          (if s.2.1 = true then next = false ∧ out = s.1 else ∃ ch, out = ch :: s.1 ∧ Found c base file d (starts.headD none) i next ch) →
          ∃ sk : Nat → Bool, sk 0 = false ∧ sk (i+1) = (out,next,rest).2.1 ∧
            (∀ n < i+1, if sk n = true then sk (n+1) = false else ∃ ch ∈ (out,next,rest).1, Found c base file d (starts.headD none) n (sk (n+1)) ch) ∧
            ∀ ch ∈ (out,next,rest).1, ∃ n < i+1, sk n = false ∧ Found c base file d (starts.headD none) n (sk (n+1)) ch := by
        intro next out rest more fresh
        refine ⟨fun m => if m = i+1 then next else sk m,by simp [zero],by simp,?_,?_⟩
        · intro n le
          by_cases here : n = i
          · subst here
            simp only [show ¬n = n+1 by omega,ite_false,ite_true]
            rw [now]
            split at fresh
            · rename_i yes; rw [ite_eq_left yes]; exact fresh.1
            · rename_i no
              rw [ite_eq_right no]
              obtain ⟨ch,rfl,found⟩ := fresh
              exact ⟨ch,List.mem_cons_self,found⟩
          · have old := all n (by omega)
            simp only [show ¬n = i+1 by omega,show ¬n+1 = i+1 by omega,ite_false]
            split at old
            · rename_i yes; rw [ite_eq_left yes]; exact old
            · rename_i no
              rw [ite_eq_right no]
              obtain ⟨ch,mem,found⟩ := old
              exact ⟨ch,more ch mem,found⟩
        · have before : ∀ ch ∈ s.1, ∃ n < i+1, (if n = i+1 then next else sk n) = false ∧
              Found c base file d (starts.headD none) n (if n+1 = i+1 then next else sk (n+1)) ch := by
            intro ch mem
            obtain ⟨n,lt,a,b⟩ := made ch mem
            exact ⟨n,by omega,by simp only [show ¬n = i+1 by omega,ite_false]; exact a,by simp only [show ¬n+1 = i+1 by omega,ite_false]; exact b⟩
          intro ch mem
          split at fresh
          · rw [show (out,next,rest).1 = s.1 from fresh.2] at mem
            exact before ch mem
          · rename_i no
            obtain ⟨new,same,found⟩ := fresh
            rw [show (out,next,rest).1 = new :: s.1 from same] at mem
            rcases List.mem_cons.mp mem with rfl | mem
            · refine ⟨i,by omega,?_,by simpa using found⟩
              simp only [show ¬i = i+1 by omega,ite_false]
              rw [now]
              simpa using no
            · exact before ch mem
      split at step
      · rename_i yes
        cases step
        exact ⟨_,rfl,extend false s.1 _ (fun _ h => h) (by rw [ite_eq_left yes]; exact ⟨rfl,rfl⟩)⟩
      rename_i no
      have marker : (SystemLink.X86.marker d.relocs[i]!.code && d.relocs[i]!.code != 35) = false := by
        unfold SystemLink.X86.marker
        by_cases e : d.relocs[i]!.code = 35 <;> simp [e]
      rw [marker,ite_eq_right Bool.false_ne_true] at step
      split at step
      · rename_i thread
        simp only [Option.bind_eq_some_iff] at step
        obtain ⟨acc,found,_,good,step⟩ := step
        have found : Found c base file d (starts.headD none) i acc.joined acc.change := by
          unfold Found
          dsimp only
          rw [ite_eq_left thread]
          exact ⟨acc,found,guard_some.mp good,rfl,rfl⟩
        split at step
        · obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
          cases step
          exact ⟨_,rfl,extend acc.joined _ _ (fun _ h => List.mem_cons_of_mem _ h) (by rw [ite_eq_right no]; exact ⟨_,rfl,found⟩)⟩
        · cases step
          exact ⟨_,rfl,extend acc.joined _ _ (fun _ h => List.mem_cons_of_mem _ h) (by rw [ite_eq_right no]; exact ⟨_,rfl,found⟩)⟩
      · rename_i thread
        simp only [Option.bind_eq_some_iff] at step
        obtain ⟨rule,known,ch,field,step⟩ := step
        cases step
        refine ⟨_,rfl,extend _ _ _ (fun _ h => List.mem_cons_of_mem _ h) (by
          rw [ite_eq_right no]
          refine ⟨_,rfl,?_⟩
          unfold Found
          dsimp only
          rw [ite_eq_right thread]
          exact ⟨by simpa using no,rule,known,field⟩)⟩

/-! ## The relocations of a section -/

/-- The code around relocation `r` is replacement `k` of the short description, at the address that belongs to it. -/
def Exchanged (x : Inputs) (l : Layout) (c : Case) (base : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat)
    (call : Bool) (k : Nat) (ch : Case.Change) : Prop :=
  ∃ e : Short.Change, (changes gap r.code (Elf.bytes d.data) r.offset)[k]? = some e ∧ e.back ≤ r.offset ∧ e.call = call ∧
    ch = (r.offset-e.back,e.code.length) ∧ let a := base+(r.offset-e.back)
    (∀ i < e.code.length, (∀ f ∈ e.field, i < f.1 ∨ f.1+4 ≤ i) → (image c).memory (a+i) = some (.byte e.code[i]!)) ∧
    ∀ f ∈ e.field, let u := spot x t kind (r.addend+f.2.2)
      Means x (image c) l gap u.1 kind size f.2.1 u.2 (a+f.1)

/-- One relocation is right, with replacement `k` or as it is. -/
def Settled (x : Inputs) (l : Layout) (c : Case) (base : Nat) (d : SystemLink.Contribution) (r : SystemLink.Reloc) (t : Target) (kind size gap : Nat)
    (call : Bool) (k : Option Nat) (ch : Case.Change) : Prop :=
  match k with
  | none => call = false ∧ (∃ f n range, formula r.code = some (f,n,range) ∧ ch = (r.offset,n)) ∧
    (Right x l c base r t kind size gap ∨ Runs x (image c) l t kind (Elf.bytes d.data) r.code r.offset r.addend (base+r.offset))
  | some k => Exchanged x l c base d r t kind size gap call k ch

/-- What has to be known about the inputs and the layout for one relocation of a section at `base`. -/
structure Known (x : Inputs) (l : Layout) (c : Case) (base file : Nat) (d : SystemLink.Contribution) (from_ : Option Nat) (r : SystemLink.Reloc)
    (t : Target) (kind size gap : Nat) : Prop where
  ordinary : Case.threadCode r.code = false → ∀ rule, SystemLink.X86.rule r.code = some rule → Agrees x l c base file d r rule.width t kind size
  inside : r.offset+4 ≤ d.size ∨ r.code ∉ [9,41,42,43]
  still : r.code ∈ [9,35,41,42,43] → Still c.view base d.size
  thread : Case.threadCode r.code = true → ThreadAgrees x l c base file d r t kind
  /-- A static program has no call or word in the GOT for what it can compute itself. -/
  general : r.code = 19 → (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false ∧
    ∀ f callee, (gdForm (beforeOf d r 4) (afterOf d r)).or (gdForm (beforeOf d r 3) (afterOf d r)) = some (f,callee) → (valueOf c base r f).isSome = true
  module : r.code = 20 → (3 ≤ r.offset && c.has (base+r.offset-3) (beforeOf d r 3) && c.file.still (base+r.offset) 4) = false ∧ d.code = true
  descriptor : r.code ∈ [34,45] → (∀ n, r.code = 34 ∧ n = 3 ∨ r.code = 45 ∧ n = 4 → n ≤ r.offset →
      c.has (base+r.offset-n) (beforeOf d r n) = false ∧ c.has (base+r.offset-n) ((beforeOf d r n).set (n-2) 0x8b) = false) ∧
    (c.label (c.link.key file r.symbol) = Case.moduleBase → ∀ n, from_ = some n → l.address x t = n)
  marker : r.code = 35 → c.has (base+r.offset) [0xff,0x10] = false

theorem found_settled (h : Fixed c first last) {from_ : Option Nat} {n : Nat} {takes : Bool} {ch : Case.Change} {t : Target} {kind size gap : Nat}
    (k : Known x l c base file d from_ d.relocs[n]! t kind size gap)
    (anchors : anchor c file d.relocs[n]! = true → ∃ acc, c.access base file d d.relocs[n]! d.relocs[n+1]? none = some acc ∧ acc.start = from_)
    (start : ((if d.code then from_.getD c.block.2 else c.block.1 : Nat) : Int)+gap = threadPointer (image c).headers)
    (ok : Found c base file d from_ n takes ch) : ∃ p, Settled x l c base d d.relocs[n]! t kind size gap takes p ch ∧
      (takes = true → (d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20) ∧ ∃ y, d.relocs[n+1]? = some y ∧ d.relocs[n]!.offset < y.offset ∧ y.offset < ch.1+ch.2) ∧
      (d.relocs[n]!.code ∈ [34,35,45] → p.isSome = true) ∧ (d.relocs[n]!.code = 19 ∨ d.relocs[n]!.code = 20 → takes = true) := by
  unfold Found at ok
  dsimp only at ok
  generalize d.relocs[n]! = r at k anchors ok ⊢
  -- The names of the earlier results.
  have swap : ∀ {s : ThreadAgrees x l c base file d r t kind} {call : Bool} {ch : Case.Change}, Swapped x l c base d r t kind size gap call ch →
      ∃ p : Nat, Settled x l c base d r t kind size gap call (some p) ch := by
    rintro s call ch ⟨q,e,a1,a2,a3,a4,a5,a6⟩
    refine ⟨q,e,a1,a2,a3,a4,a5,fun f hf => ?_⟩
    simp only [s.spot]
    exact a6 f hf
  have keep : ∀ {s : ThreadAgrees x l c base file d r t kind} {n : Nat} {f : Formula} {range : Range}, formula r.code = some (f,n,range) →
      Kept x l c base r t kind size gap → Settled x l c base d r t kind size gap false none (r.offset,n) := by
    intro s n f range e kept
    refine ⟨rfl,⟨f,n,range,e,rfl⟩,.inl ?_⟩
    unfold Right
    rw [s.spot]
    exact kept
  split at ok
  · rename_i thread
    obtain ⟨acc,found,good,rfl,rfl⟩ := ok
    have s := k.thread thread
    have cases_ : r.code ∈ [17,18,19,20,21,22,23,34,35,44,45,50] := by simpa [Case.threadCode] using thread
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases_
    have pointer := s.pointer
    have descriptor : r.code = 34 ∨ r.code = 45 → acc.joined = false ∧ Swapped x l c base d r t kind size gap false acc.change := by
      intro e
      obtain ⟨low,only⟩ := k.descriptor (by rcases e with e | e <;> simp [e])
      refine descriptor_access h s e low (fun m hm => ?_) found good
      by_cases module : (c.label (c.link.key file r.symbol) == Case.moduleBase) = true
      · obtain ⟨acc',again,from'⟩ := anchors (by unfold anchor; rcases e with e | e <;> simp [e,beq_iff_eq.mp module])
        rw [access_anywhere (.inr e) (to := from_),found] at again
        cases again
        exact only (beq_iff_eq.mp module) m (from'.symm.trans hm)
      · rw [descriptor_start e (Bool.eq_false_iff.mpr module) found] at hm
        cases hm
    rcases cases_ with e | e | e | e | e | e | e | e | e | e | e | e
    · obtain ⟨a,b,z⟩ := block_access (gap := gap) (size := size) h s (.inl ⟨e,rfl,rfl⟩) start found good
      exact ⟨none,by rw [a,b]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by rw [b] at y; cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
    · obtain ⟨a,b,z⟩ := pointer_access (gap := gap) (size := size) h s e found good
      exact ⟨none,by rw [a,b]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by rw [b] at y; cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z,y⟩ := general_access (gap := gap) (size := size) h s e (k.general e) found good
      rw [b]
      obtain ⟨p,z⟩ := swap (s := s) z
      exact ⟨some p,z,fun _ => ⟨.inl e,y⟩,⟨fun _ => rfl,fun _ => rfl⟩⟩
    · obtain ⟨low,code⟩ := k.module e
      obtain ⟨acc',again,from'⟩ := anchors (by simp [anchor,e])
      rw [access_anywhere (.inl e) (to := from_),found] at again
      cases again
      obtain ⟨b,z,y⟩ := module_access (l := l) (x := x) (t := t) (kind := kind) (gap := gap) (size := size) h e low (fun m hm => by
        rw [← from',hm,code] at start
        simp only [ite_true,Option.getD_some] at start
        omega) found
      rw [b]
      obtain ⟨p,z⟩ := swap (s := s) z
      exact ⟨some p,z,fun _ => ⟨.inr e,y⟩,⟨fun _ => rfl,fun _ => rfl⟩⟩
    · obtain ⟨a,b,z⟩ := block_access (gap := gap) (size := size) h s (.inr ⟨e,rfl,rfl⟩) start found good
      exact ⟨none,by rw [a,b]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by rw [b] at y; cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := load_access (gap := gap) (size := size) h s (by simp [e]) found good
      rw [b]
      rcases z with ⟨a,z⟩ | z
      · exact ⟨none,by rw [a]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
      · obtain ⟨p,z⟩ := swap (s := s) z
        exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
    · obtain ⟨a,b,z⟩ := direct_access (gap := gap) (size := size) h s e found good
      exact ⟨none,by rw [a,b]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by rw [b] at y; cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := descriptor (by simp [e])
      rw [b]
      obtain ⟨p,z⟩ := swap (s := s) z
      exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := marker_access (x := x) (l := l) (t := t) (kind := kind) (gap := gap) (size := size) h e (k.marker e) (k.still (by simp [e])) found
      rw [b]
      obtain ⟨p,z⟩ := swap (s := s) z
      exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := load_access (gap := gap) (size := size) h s (by simp [e]) found good
      rw [b]
      rcases z with ⟨a,z⟩ | z
      · exact ⟨none,by rw [a]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
      · obtain ⟨p,z⟩ := swap (s := s) z
        exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := descriptor (by simp [e])
      rw [b]
      obtain ⟨p,z⟩ := swap (s := s) z
      exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
    · obtain ⟨b,z⟩ := load_access (gap := gap) (size := size) h s (by simp [e]) found good
      rw [b]
      rcases z with ⟨a,z⟩ | z
      · exact ⟨none,by rw [a]; exact keep (s := s) (by rw [e]; rfl) z,(fun y => by cases y),⟨fun w => by simp [e] at w,fun w => by simp [e] at w⟩⟩
      · obtain ⟨p,z⟩ := swap (s := s) z
        exact ⟨some p,z,(fun y => by cases y),⟨fun _ => rfl,fun w => by simp [e] at w⟩⟩
  · rename_i thread
    have thread := Bool.eq_false_iff.mpr thread
    obtain ⟨rfl,rule,known,field⟩ := ok
    have s := k.ordinary thread rule known
    have other : r.code ∉ [34,35,45] := by
      intro w
      simp only [List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with w | w | w <;> rw [w] at thread <;> cases thread
    have call : ¬(r.code = 19 ∨ r.code = 20) := by
      intro w
      rcases w with w | w <;> rw [w] at thread <;> cases thread
    refine (?_ : ∃ p, _).imp fun p hp => ⟨hp,(fun y => by cases y),fun w => absurd w other,fun w => absurd w call⟩
    rcases field_right (gap := gap) h known s (fun which => ⟨k.inside.resolve_right (fun no => no which),k.still (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which ⊢; omega)⟩) thread field with ⟨f,range,e,rfl,right⟩ | ⟨q,e,a1,a2,a3,a4,a5,a6⟩
    · exact ⟨none,rfl,⟨f,_,range,e,rfl⟩,right⟩
    · exact ⟨some q,e,a1,a2,a3,a4,a5,a6⟩

end Short
