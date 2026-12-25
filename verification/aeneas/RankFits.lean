import RankNames
import RankLink
import RelroNames
import RelroOrder

/-! The ranks that Bald gives sections fit what RELRO protects, so `RelroOrder.before` holds for them: GNU mode, x86-64, no
script. `Ordinary` lists the sections that it is about. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic.Merge NameTests
open bald_layout_builtin_step (plain.Rules plain.Traits relro.in_relro_for relro.has_lazy_header)
namespace RankFits
set_option linter.unusedTactic false
variable {σ : Type} [bald_layout_builtin_order.Foreign σ]

/-- The rank of a section in such a link. -/
theorem rank_linked {now : Bool} {rules : bald_layout_builtin_step.relro.RankRules} (native : RankLink.Native now rules) (n : Slice Std.U8) (flags : Std.U64) (ty : Std.U32) :
    Gives (fun v => v.val = RankLink.linked now (bytes n) flags.val (Rust.rank (bytes n) flags.val ty.val))
      (do let r ← bald_layout_script_order.rank.section_rank n flags ty; bald_layout_builtin_step.relro.linked_rank r n flags ty rules) := by
  obtain ⟨r,run,is⟩ := RankNames.rank_exact n flags ty
  refine Gives.next (P := fun v => v.val = Rust.rank (bytes n) flags.val ty.val) ⟨r,run,is⟩ fun v is => ?_
  rw [show Rust.rank (bytes n) flags.val ty.val = v.val from is.symm]
  exact RankLink.linked_exact native v n flags ty

def tails : List Name := [str ".data.rel.ro",str ".bss.rel.ro"]

/-- GNU ld's default script has these names. -/
theorem known (n : Slice Std.U8) (h : bytes n ∈ tails) : bald_layout_builtin_order.bald_layout_default_names.named_by_default_script n = ok true := by
  have inj : Function.Injective (List.map (UScalar.val : Std.U8 → Nat)) := List.map_injective_iff.mpr fun _ _ => UScalar.eq_of_val_eq
  simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at h
  refine ScriptNames.named (rest := [114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]) (h.imp (fun h => inj ?_) fun h => inj ?_)
  · exact h.trans (by decide)
  · exact h.trans (by decide)

/-- All that the tests and the rank ask about a name of writable data. -/
structure Kind where
  always : Bool
  plts : Bool
  tables : Bool
  ifuncs : Bool
  others : Bool
  got : Bool
  slots : Bool
  tail : Bool
  bss : Bool
  zero : Nat
  rw : Nat
deriving DecidableEq

def kind (n : Name) : Kind :=
  ⟨RelroNames.always.contains n,RelroNames.plts.contains n,RelroNames.tables.contains n,RelroNames.ifuncs.contains n,RelroNames.others.contains n,
    RelroNames.got.contains n,RankLink.slots.contains n,tails.contains n,n == str ".bss",Rust.zero n,Rust.rw n⟩

/-- The rank of writable data. -/
def rank (k : Kind) (a x t h z now : Bool) : Nat :=
  let r := if !a then 100 else if h && !x && !t then (if z then 42 else 41) else if t then (if z then 30 else 29)
    else if z then k.zero else if x && k.plts then 37 else k.rw
  if a && now && k.slots then 34 else if r = 34 ∧ k.tables = true then 37 else if r = 37 ∧ k.bss = true then 40 else r

def kept (k : Kind) (x t z now lazy : Bool) (r : Nat) : Bool :=
  !(t && z) && (now || !lazy) &&
    if t || k.always || now && (k.got || k.plts && !x) then r == 34 || !k.tables
    else k.ifuncs && (now || r == 34) || k.others && r == 34 || k.got && !lazy

def header (k : Kind) (z lazy : Bool) : Bool := k.got && lazy && !z

/-- What `Ordinary` says of a section that RELRO protects as a whole (`keeps`) or in part (`heads`). -/
def Usual (k : Kind) (a x t h z now lazy keeps heads : Bool) : Bool :=
  (!(keeps || heads) || a && !(h && !x && !t)) && (!(keeps && z) || k.tail) && (!t || !k.tables && !k.got && !lazy) &&
    (!k.plts || now && !x) && (!lazy || k.got)

/-- The rank `r` fits the section. -/
def Fit (k : Kind) (t z keeps heads : Bool) (r : Nat) : Prop :=
  r ≤ 100 ∧ (r = 34 → k.tables = false) ∧ (keeps = true → r ≤ 35) ∧ (heads = true → r = 35) ∧
  ((t && z) = false → (keeps || heads) = false → 36 ≤ r)

instance (k : Kind) (t z keeps heads : Bool) (r : Nat) : Decidable (Fit k t z keeps heads r) := by unfold Fit; infer_instance

/-- The rank fits for one name. -/
def Good (k : Kind) : Prop := ∀ a x t h z now lazy : Bool,
  Usual k a x t h z now lazy (kept k x t z now lazy (rank k a x t h z now)) (header k z lazy) = true →
    Fit k t z (kept k x t z now lazy (rank k a x t h z now)) (header k z lazy) (rank k a x t h z now)

instance (k : Kind) : Decidable (Good k) := by unfold Good; infer_instance

/-- Every name with a rule of its own. -/
def words : List Name := ([".preinit_array",".init_array",".fini_array",".ctors",".dtors",".jcr",".dynamic",".got",".toc",".data.rel.ro",
  ".bss.rel.ro",".plt",".iplt",".got2",".igot",".igot.plt",".opd",".toc1",".got.plt",".lbss",".data",".ldata",".bss"]).map str

theorem rows (n : Name) (d : Nat) (rs : List (Name × Bool × Nat)) (h : ∀ r ∈ rs, r.2.1 = false ∧ r.1 ∈ words) (no : n ∉ words) :
    Rust.ranked n d rs = d := by
  unfold Rust.ranked
  rw [List.find?_eq_none.mpr]
  · rfl
  · rintro ⟨w,p,v⟩ m
    obtain ⟨rfl,k⟩ := h _ m
    simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq]
    rintro rfl; exact no k

theorem good (n : Name) : Good (kind n) := by
  by_cases h : n ∈ words
  · have all : ∀ w ∈ words, Good (kind w) := by decide +kernel
    exact all n h
  · have out (l : List Name) (sub : ∀ w ∈ l, w ∈ words) : l.contains n = false := absent fun w m e => h (e ▸ sub w m)
    have k : kind n = ⟨false,false,false,false,false,false,false,false,false,40,37⟩ := by
      unfold kind Rust.zero Rust.rw
      rw [beq_eq_false_iff_ne.mpr fun e : n = str ".bss" => h (by rw [e]; decide)]
      rw [out _ (by decide),out _ (by decide),out _ (by decide),out _ (by decide),out _ (by decide),out _ (by decide),out _ (by decide),
        out _ (by decide),rows n _ _ (by decide) h,rows n _ _ (by decide) h]
    rw [k]; decide +kernel

private theorem one (f k : Nat) : f &&& 2^k = if f.testBit k then 2^k else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases e : k = i
  · subst e; cases b : f.testBit k <;> simp
  · cases b : f.testBit k <;> simp [e]

theorem bits (f : Nat) : f &&& 1 = (if f.testBit 0 then 1 else 0) ∧ f &&& 2 = (if f.testBit 1 then 2 else 0) ∧
    f &&& 4 = (if f.testBit 2 then 4 else 0) ∧ f &&& 1024 = (if f.testBit 10 then 1024 else 0) ∧
    f &&& 3 = (if f.testBit 0 then 1 else 0) ||| (if f.testBit 1 then 2 else 0) ∧
    f &&& 5 = (if f.testBit 0 then 1 else 0) ||| (if f.testBit 2 then 4 else 0) ∧
    f &&& 268436484 = (if f.testBit 28 then 268435456 else 0) ||| ((if f.testBit 2 then 4 else 0) ||| (if f.testBit 10 then 1024 else 0)) := by
  have a := one f 0
  have b := one f 1
  have c := one f 2
  have d := one f 10
  have e := one f 28
  simp only [Nat.reducePow] at a b c d e
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · rw [show 3 = 1 ||| 2 by decide,Nat.and_or_distrib_left,a,b]
  · rw [show 5 = 1 ||| 4 by decide,Nat.and_or_distrib_left,a,c]
  · rw [show 268436484 = 268435456 ||| (4 ||| 1024) by decide,Nat.and_or_distrib_left,Nat.and_or_distrib_left,e,c,d]

theorem rank_is (n : Name) (f ty : Nat) (now : Bool) (w : f.testBit 0 = true) :
    RankLink.linked now n f (Rust.rank n f ty) =
      rank (kind n) (f.testBit 1) (f.testBit 2) (f.testBit 10) (f.testBit 28) (ty == 8) now := by
  obtain ⟨b0,b1,b2,b10,b3,b5,big⟩ := bits f
  have same : RankLink.tables = RelroNames.tables := rfl
  have pl : ([str ".plt",str ".iplt"] : List Name) = RelroNames.plts := rfl
  unfold RankLink.linked Rust.rank rank kind
  simp only [b0,b1,b2,b10,b3,big,w,same,pl]
  generalize RelroNames.plts.contains n = p
  generalize RelroNames.tables.contains n = q
  generalize RankLink.slots.contains n = s
  generalize (ty == 8) = z
  simp only [beq_iff_eq]
  cases f.testBit 1 <;> cases f.testBit 2 <;> cases f.testBit 10 <;> cases f.testBit 28 <;> cases z <;> cases now <;> cases s <;> cases p <;>
    simp

theorem kept_is (n : Name) (f ty r : Nat) (now lazy : Bool) (w : f.testBit 0 = true) :
    RelroNames.kept n f ty r now lazy = kept (kind n) (f.testBit 2) (f.testBit 10) (ty == 8) now lazy r := by
  obtain ⟨b0,b1,b2,b10,b3,b5,big⟩ := bits f
  unfold RelroNames.kept RelroNames.named kept kind
  simp only [b0,b10,b5,w]
  cases f.testBit 2 <;> cases f.testBit 10 <;> simp

open LoadStage OrderStage in
/-- Sections of ordinary x86-64 links in GNU mode without a script. The names that have rules of their own get their usual flags and
types. Without this Bald does not keep RELRO in one piece: large or zero-filled `.ctors`, `SHF_TLS` on `.got.plt`. -/
structure Plain (now : Bool) (s : Step.Section) : Prop where
  linker : s.script_command = none
  /-- What RELRO protects is loaded and writable, and not large data. -/
  small : relro.in_relro_for s now false = ok true ∨ relro.has_lazy_header s = ok true →
    s.flags.val.testBit 1 = true ∧ s.flags.val.testBit 0 = true ∧
      (s.flags.val.testBit 28 = true → s.flags.val.testBit 2 = true ∨ s.flags.val.testBit 10 = true)
  filled : relro.in_relro_for s now false = ok true → s.sh_type.val = 8 → bytes s.name ∈ tails
  thread : s.flags.val.testBit 10 = true → bytes s.name ∉ RelroNames.tables ∧ bytes s.name ∉ RelroNames.got
  /-- No thread-local data has the name of a table of functions. -/
  data : s.flags.val.testBit 10 = true → bytes s.name ∉ RankLink.slots
  /-- A `.plt` that is data. -/
  plts : s.flags.val.testBit 0 = true → bytes s.name ∈ RelroNames.plts → now = true ∧ s.flags.val.testBit 2 = false
  /-- Lazy binding writes to `.got.plt` only. -/
  slots : bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok true → bytes s.name ∈ RelroNames.got
  /-- Parts of `.plt` are code. -/
  parts : bytes s.name ∈ [str ".plt.got",str ".plt.sec"] → s.flags.val.testBit 1 = true ∧ s.flags.val.testBit 0 = false ∧ s.flags.val.testBit 2 = true ∧ s.sh_type.val ≠ 8

/-- The rank that the name, the flags and the type give a section. Only `-Ttext`, `-Tldata-segment` and sections with a start address
get others. -/
def ranking (now : Bool) (s : LoadStage.Step.Section) : Nat :=
  RankLink.linked now (bytes s.name) s.flags.val (Rust.rank (bytes s.name) s.flags.val s.sh_type.val)

/-- A name from such a table has the rank 35 only if a row with this rank is about it. -/
theorem ranked_from (l : List Name) (n : Name) (d : Nat) (rs : List (Name × Bool × Nat)) (other : d ≠ 35)
    (all_ : ∀ r ∈ rs, r.2.2 = 35 → r.2.1 = false ∧ r.1 ∈ l) (h : Rust.ranked n d rs = 35) : n ∈ l := by
  unfold Rust.ranked at h
  cases f : rs.find? fun (s,starts,_) => if starts then s.isPrefixOf n else n == s with
  | none => rw [f] at h; exact absurd h other
  | some r =>
    rw [f] at h
    obtain ⟨whole,mem⟩ := all_ r (List.mem_of_find?_eq_some f) h
    have on := List.find?_some f
    simp only [whole,Bool.false_eq_true,↓reduceIte,beq_iff_eq] at on
    exact on ▸ mem

/-- **Only three names have the rank of `.got.plt`,** and only if they are writable. -/
theorem slot_names {now : Bool} {s : LoadStage.Step.Section} (h : ranking now s = 35) :
    s.flags.val.testBit 0 = true ∧ (bytes s.name = str ".got.plt" ∨ bytes s.name ∈ RelroNames.plts) := by
  have r : Rust.rank (bytes s.name) s.flags.val s.sh_type.val = 35 := by
    unfold ranking RankLink.linked at h
    split at h
    · omega
    split at h
    · omega
    split at h <;> omega
  have low := (bits s.flags.val).1
  unfold Rust.rank at r
  cases w : s.flags.val.testBit 0 with
  | false =>
    rw [low,w] at r
    simp only [Bool.false_eq_true,↓reduceIte,beq_self_eq_true] at r
    exfalso
    split at r
    · omega
    split at r
    · omega
    split at r
    · exact List.not_mem_nil (ranked_from [] _ _ _ (by decide) (by decide) r)
    · exact List.not_mem_nil (ranked_from [] _ _ _ (by decide) (by decide) r)
  | true =>
    rw [low,w] at r
    simp only [↓reduceIte,show ((1 : Nat) == 0) = false from rfl,Bool.false_eq_true] at r
    refine ⟨rfl,?_⟩
    split at r
    · omega
    split at r
    · split at r <;> omega
    split at r
    · split at r <;> omega
    split at r
    · exact absurd (ranked_from [] _ _ _ (by decide) (by decide) r) List.not_mem_nil
    split at r
    · omega
    · have := ranked_from (str ".got.plt" :: RelroNames.plts) _ _ _ (by decide) (by decide) r
      exact List.mem_cons.mp this

structure Ordinary (now : Bool) (s : LoadStage.Step.Section) : Prop extends Plain now s where
  ranked : s.rank.val = ranking now s

theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- Only two names belong beside `.plt`. -/
theorem no_parts (n : Slice Std.U8) (h : bytes n ∉ [str ".plt.got",str ".plt.sec"]) :
    bald_layout_builtin_order.bald_layout_default_names.plt_parts n = ok none := by
  have a : bytes n ≠ [46,112,108,116,46,103,111,116] := fun e => h (by rw [e]; decide)
  have b : bytes n ≠ [46,112,108,116,46,115,101,99] := fun e => h (by rw [e]; decide)
  suffices h : Gives (fun x => x = none) (bald_layout_builtin_order.bald_layout_default_names.plt_parts n) by
    obtain ⟨x,run,rfl⟩ := h; exact run
  unfold bald_layout_builtin_order.bald_layout_default_names.plt_parts
  simp only [lift,bind_ok]
  repeat' first
    | exact ⟨_,rfl,rfl⟩
    | refine Gives.word _ _ _ (by assumption) rfl (fun e => by first | exact absurd e a | exact absurd e b) (fun _ _ _ => ?_)
    | (split <;> first | contradiction | skip)

open LoadStage OrderStage bald_layout_builtin_order in
/-- The rank of an ordinary section fits, and no other rule of GNU ld's order moves it. -/
theorem fits
    {now : Bool} {rules : plain.Rules} {T : Step.Section → plain.Traits} (on : rules.relro = true)
    (tests : ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy)
    (s : Step.Section) (o : Ordinary now s) : RelroOrder.Fits rules T s ∧ (s.flags &&& 1#u64 ≠ 0#u64 → RelroOrder.Named (OrderStage.sorted s)) := by
  have eq := o.ranked
  obtain ⟨lazy,isL,k,runK,isK⟩ := RelroNames.kept_exact s now
  obtain ⟨lazy',isL',l,runL,isH⟩ := RelroNames.header_exact s o.linker
  obtain rfl : lazy = lazy' := by rw [isL] at isL'; exact same isL'
  obtain rfl : k = (T s).relro := by have := (tests s).1; rw [runK] at this; exact same this
  obtain rfl : l = (T s).lazy := by have := (tests s).2; rw [runL] at this; exact same this
  have in_ {l : List Name} {n : Name} : l.contains n = true ↔ n ∈ l := List.contains_iff_mem
  have out_ {l : List Name} {n : Name} : l.contains n = false ↔ n ∉ l := by rw [← Bool.not_eq_true,in_]
  have write : (s.flags &&& 1#u64 ≠ 0#u64) ↔ s.flags.val.testBit 0 = true := by
    rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
    show ¬ s.flags.val &&& 1 = 0 ↔ _
    rw [(bits s.flags.val).1]; cases s.flags.val.testBit 0 <;> decide
  have heads : (T s).lazy = header (kind (bytes s.name)) (s.sh_type.val == 8) lazy := isH
  have main (w : s.flags.val.testBit 0 = true) : s.rank.val ≤ 100 ∧ (s.rank.val = 34 → RelroNames.tables.contains (bytes s.name) = false) ∧
      ((T s).relro = true → s.rank.val ≤ 35) ∧ ((T s).lazy = true → s.rank.val = 35) ∧
      ((s.flags.val.testBit 10 && s.sh_type.val == 8) = false → ((T s).relro || (T s).lazy) = false → 36 ≤ s.rank.val) := by
    have rk : s.rank.val = rank (kind (bytes s.name)) (s.flags.val.testBit 1) (s.flags.val.testBit 2) (s.flags.val.testBit 10)
        (s.flags.val.testBit 28) (s.sh_type.val == 8) now := by rw [eq,ranking,rank_is _ _ _ _ w]
    have keeps := isK.trans (kept_is (bytes s.name) s.flags.val s.sh_type.val s.rank.val now lazy w)
    have g := good (bytes s.name) (s.flags.val.testBit 1) (s.flags.val.testBit 2) (s.flags.val.testBit 10) (s.flags.val.testBit 28)
      (s.sh_type.val == 8) now lazy
    rw [← rk,← keeps,← heads] at g
    refine g ?_
    have c1 : ((T s).relro || (T s).lazy) = true → (s.flags.val.testBit 1 && !(s.flags.val.testBit 28 && !s.flags.val.testBit 2 &&
        !s.flags.val.testBit 10)) = true := fun h => by
      obtain ⟨a,-,b⟩ := o.small (by rw [runK,runL]; simpa using h)
      cases h28 : s.flags.val.testBit 28 with
      | false => simp [a]
      | true => rcases b h28 with b|b <;> simp [a,b]
    have c2 : ((T s).relro && s.sh_type.val == 8) = true → tails.contains (bytes s.name) = true := fun h => by
      rw [Bool.and_eq_true,beq_iff_eq] at h
      exact in_.mpr (o.filled (by rw [runK,h.1]) h.2)
    have c3 : s.flags.val.testBit 10 = true → (!RelroNames.tables.contains (bytes s.name) && !RelroNames.got.contains (bytes s.name) && !lazy) = true :=
      fun t => by
        have := o.thread t
        rw [out_.mpr this.1,out_.mpr this.2]
        cases lazy with
        | false => rfl
        | true => exact absurd (o.slots isL) this.2
    have c4 : RelroNames.plts.contains (bytes s.name) = true → (now && !s.flags.val.testBit 2) = true := fun p => by
      have := o.plts w (in_.mp p); simp [this.1,this.2]
    have c5 : lazy = true → RelroNames.got.contains (bytes s.name) = true := fun z => in_.mpr (o.slots (by rw [isL,z]))
    have imp {a b : Bool} (h : a = true → b = true) : (!a || b) = true := by cases a <;> simp_all
    unfold Usual kind
    simp only [Bool.and_eq_true] at c1 c2 c3 c4 c5 ⊢
    exact ⟨⟨⟨⟨imp (by simpa using c1),imp (by simpa using c2)⟩,imp (by simpa using c3)⟩,imp (by simpa using c4)⟩,imp c5⟩
  have stays (h : ((T s).relro || (T s).lazy) = true) : s.flags.val.testBit 0 = true := (o.small (by rw [runK,runL]; simpa using h)).2.1
  have orphan (h : ((T s).relro || (T s).lazy) = true) : ¬ RelroOrder.orphan (OrderStage.sorted s) := by
    unfold RelroOrder.orphan gnu_nobits_orphan
    intro no
    by_cases z : s.sh_type.val = 8
    · have k : (T s).relro = true := by
        rcases Bool.or_eq_true _ _ ▸ h with h|h
        · exact h
        · rw [heads] at h; simp [header,z] at h
      have name_ := known s.name (o.filled (by rw [runK,k]) z)
      simp only [SectionKeys.alloc_flag,SectionKeys.tls_flag,lift,bind_ok] at no
      rw [show (OrderStage.sorted s).name = s.name from rfl,name_] at no
      revert no; split <;> (try split) <;> simp
    · have z' : ¬ s.sh_type = 8#u32 := fun e => z (by rw [e]; rfl)
      have : ¬ (OrderStage.sorted s).sh_type = bald_elf_types.SHT_NOBITS := by simp only [global_simps]; exact z'
      rw [ite_eq_right this] at no; cases same no
  have place (h : ¬ RelroOrder.orphan (OrderStage.sorted s)) : RelroOrder.place (OrderStage.sorted s) = s.rank.val * 4 := by
    unfold RelroOrder.place; rw [ite_eq_right h]; rfl
  refine ⟨⟨fun k => ?_,fun l => ?_,fun w own no => ?_⟩,fun w => ⟨(main (write.mp w)).1,?_,fun h => ?_⟩⟩
  · have k' : (T s).relro = true := by simpa [on] using k
    have h : ((T s).relro || (T s).lazy) = true := by simp [k']
    rw [place (orphan h)]; have := (main (stays h)).2.2.1 k'; omega
  · have h : ((T s).relro || (T s).lazy) = true := by simp [l]
    rw [place (orphan h),(main (stays h)).2.2.2.1 l]
  · by_cases h : RelroOrder.orphan (OrderStage.sorted s)
    · unfold RelroOrder.place; rw [ite_eq_left h]; decide
    · have zero : LoadPlace.zero s = (s.sh_type.val == 8) := by
        unfold LoadPlace.zero; rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
      have := (main (write.mp w)).2.2.2.2 (by rw [← zero]; exact own) (by
        unfold LoadPlace.Guarded at no; rw [on] at no; simpa using no)
      rw [place h]; omega
  · exact no_parts s.name fun m => by have := (o.parts m).2.1; rw [write.mp w] at this; cases this
  · have q : RelroNames.tables.contains (bytes s.name) = false := (main (write.mp w)).2.1 h
    show bald_layout_default_names.foreign_table s.name 62#u16 = ok false
    have a : bytes s.name ≠ [46,116,111,99] := fun e => by rw [e] at q; revert q; decide
    have b : bytes s.name ≠ [46,103,111,116,50] := fun e => by rw [e] at q; revert q; decide
    suffices h : Gives (fun x => x = false) (bald_layout_default_names.foreign_table s.name 62#u16) by
      obtain ⟨x,run,rfl⟩ := h; exact run
    unfold bald_layout_default_names.foreign_table
    simp only [lift,bind_ok]
    repeat' first
      | exact ⟨_,rfl,rfl⟩
      | refine Gives.word _ _ _ (by assumption) rfl (fun e => by first | exact absurd e a | exact absurd e b) (fun _ _ _ => ?_)
      | (split <;> first | contradiction | skip)

#print axioms fits
#print axioms slot_names

open LoadStage OrderStage in
/-- Every section of the sort is one of the layout. -/
theorem sorted_onto (s : bald_layout_builtin_order.bald_layout_merge_types.OutputSection) : ∃ t : Step.Section, OrderStage.sorted t = s :=
  ⟨{ «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command, align := s.align, size := s.size,
     entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset, rank := s.rank, mbind_node := s.mbind_node,
     inputs := s.inputs, script_name_primary := s.script_name_primary, backend_metadata := s.backend_metadata,
     script_input_policy := s.script_input_policy },rfl⟩

open LoadStage OrderStage bald_layout_builtin_order in
open bald_layout_merge_types (OutputSection OutputSectionId) in
/-- The order of writable sections. -/
abbrev Placed (secs : Slice OutputSection) (order : List OutputSectionId) : Prop :=
  order.Pairwise fun a b => ∀ s t, secs.val[a.val]? = some s → secs.val[b.val]? = some t →
    s.flags &&& 1#u64 ≠ 0#u64 → t.flags &&& 1#u64 ≠ 0#u64 → RelroOrder.place s ≤ RelroOrder.place t

open LoadStage OrderStage bald_layout_builtin_order in
open bald_layout_merge_types (OutputSection OutputSectionId) in
/-- The sort puts ordinary sections in this order. -/
theorem placed (total : SectionKeys.Total σ)
    {now : Bool} {rules : plain.Rules} {T : Step.Section → plain.Traits} (on : rules.relro = true)
    (tests : ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy)
    (secs : Slice OutputSection) (order out : Slice OutputSectionId)
    (ready : ∀ i ∈ order.val, ∃ s, secs.val[i.val]? = some s ∧ SectionKeys.Ranked s ∧ SectionKeys.Sound s ∧ SectionKeys.Usual s)
    (all : ∀ (i : Nat) (s : Step.Section), secs.val[i]? = some (OrderStage.sorted s) → Ordinary now s)
    (run : sort false secs order none 62#u16 = ok out) : Placed secs out.val :=
  RelroOrder.sorted total secs order out ready (fun i _ s hs w => by
    obtain ⟨t,rfl⟩ := sorted_onto s
    exact (fits on tests t (all i.val t hs)).2 w) run

open LoadStage OrderStage bald_layout_builtin_order in
open bald_layout_merge_types (OutputSection OutputSectionId) in
/-- The clause `before` of `RelroPlace.Ahead`: no writable section that RELRO does not protect comes before one that it protects. At
most one section has the rank of `.got.plt`. -/
theorem protected_first
    {now : Bool} {rules : plain.Rules} {T : Step.Section → plain.Traits} (on : rules.relro = true)
    (tests : ∀ s, relro.in_relro_for s now false = ok (T s).relro ∧ relro.has_lazy_header s = ok (T s).lazy)
    (secs : Slice OutputSection) (order : List OutputSectionId)
    (all : ∀ (i : Nat) (s : Step.Section), secs.val[i]? = some (OrderStage.sorted s) → Ordinary now s)
    (pairs : Placed secs order) {ss : List Step.Section}
    (row : order.map (fun i => secs.val[i.val]?) = ss.map fun s => some (OrderStage.sorted s))
    (one : ss.Pairwise fun s t => RelroOrder.place (OrderStage.sorted s) = 140 → RelroOrder.place (OrderStage.sorted t) ≠ 140) :
    ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → LoadPlace.overlay s = false → s.flags &&& 1#u64 ≠ 0#u64 →
      LoadPlace.Guarded rules (T t) → (rules.relro && (T s).relro) = true := by
  have each : ∀ s ∈ ss, Ordinary now s := fun s m => by
    have : some (OrderStage.sorted s) ∈ order.map (fun i => secs.val[i.val]?) := by rw [row]; exact List.mem_map_of_mem m
    obtain ⟨i,-,is⟩ := List.mem_map.mp this
    exact all i.val s is
  intro i j s t lt hs ht lives own w guard
  refine RelroOrder.before row pairs (fun s m => (fits on tests s (each s m)).1) one (fun s m _ g => ?_) lt hs ht lives own w guard
  have g' : relro.in_relro_for s now false = ok true ∨ relro.has_lazy_header s = ok true := by
    rcases g with g|g
    · left; rw [(tests s).1]; simp [on] at g; rw [g]
    · right; rw [(tests s).2,g]
  have b := ((each s m).small g').2.1
  rw [ne_eq,UScalar.eq_equiv,UScalar.val_and]
  show ¬ s.flags.val &&& 1 = 0
  rw [(bits s.flags.val).1,b]; decide

#print axioms placed
#print axioms protected_first
end RankFits
