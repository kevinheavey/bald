import RelroTests
import NameTests

/-! Which sections RELRO protects in GNU mode, for every name, all flags and every type and rank. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_step
open SectionStep LoadPlace LoadBody
open Relr.Dynamic.Merge NameTests
namespace RelroNames
-- The two builds of the crate do not need the same steps.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def always : List Name := [str ".preinit_array",str ".init_array",str ".fini_array",str ".ctors",str ".dtors",str ".jcr",str ".dynamic",
  str ".got",str ".toc",str ".data.rel.ro",str ".bss.rel.ro"]
def plts : List Name := [str ".plt",str ".iplt"]
def tables : List Name := [str ".toc",str ".got2"]
def ifuncs : List Name := [str ".igot",str ".igot.plt"]
def others : List Name := [str ".opd",str ".toc1",str ".got2"]
def got : List Name := [str ".got.plt"]

private theorem always_eq : always = [[46,112,114,101,105,110,105,116,95,97,114,114,97,121],[46,105,110,105,116,95,97,114,114,97,121],
  [46,102,105,110,105,95,97,114,114,97,121],[46,99,116,111,114,115],[46,100,116,111,114,115],[46,106,99,114],[46,100,121,110,97,109,105,99],
  [46,103,111,116],[46,116,111,99],[46,100,97,116,97,46,114,101,108,46,114,111],[46,98,115,115,46,114,101,108,46,114,111]] := by decide
private theorem plts_eq : plts = [[46,112,108,116],[46,105,112,108,116]] := by decide
private theorem tables_eq : tables = [[46,116,111,99],[46,103,111,116,50]] := by decide
private theorem ifuncs_eq : ifuncs = [[46,105,103,111,116],[46,105,103,111,116,46,112,108,116]] := by decide
private theorem got_eq : got = [[46,103,111,116,46,112,108,116]] := by decide

/-- `relro::is_relro`. -/
def named (n : Name) (flags : Nat) (now : Bool) : Bool :=
  flags &&& 1024 != 0 || always.contains n || now && (got.contains n || plts.contains n && flags &&& 5 == 1)

/-- `relro::in_relro_for` in GNU mode. -/
def kept (n : Name) (flags ty rank : Nat) (now lazy : Bool) : Bool :=
  flags &&& 1 != 0 && !(flags &&& 1024 != 0 && ty == 8) && (now || !lazy) &&
    if named n flags now then rank == 34 || !tables.contains n
    else ifuncs.contains n && (now || rank == 34) || others.contains n && rank == 34 || got.contains n && !lazy

theorem among_gnu (n : Slice Std.U8) (ranked lazy : Bool) :
    Gives (fun b => b = (others.contains (bytes n) && ranked || got.contains (bytes n) && !lazy)) (relro.gnu_only n ranked lazy) := by
  unfold relro.gnu_only
  simp only [lift,bind_ok]
  repeat' first
    | refine Gives.word _ _ _ (by assumption) rfl (fun e => ⟨_,rfl,by rw [e]; cases ranked <;> cases lazy <;> decide⟩) (fun _ _ _ => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    have o : others.contains (bytes n) = false := by
      rw [show others = [[46,111,112,100],[46,116,111,99,49],[46,103,111,116,50]] by decide]; absent
    have g : got.contains (bytes n) = false := by rw [got_eq]; absent
    exact ⟨_,rfl,by rw [o,g]; rfl⟩

theorem among_late (n : Slice Std.U8) (b : Bool) : Gives (fun x => x = (ifuncs.contains (bytes n) && b)) (relro.late n b) := by
  unfold relro.late
  simp only [lift,bind_ok]
  repeat' first
    | refine Gives.word _ _ _ (by assumption) rfl (fun e => ⟨_,rfl,by rw [e]; cases b <;> decide⟩) (fun _ _ _ => ?_)
    | (split <;> first | contradiction | skip)
  all_goals
    have o : ifuncs.contains (bytes n) = false := by rw [ifuncs_eq]; absent
    exact ⟨_,rfl,by rw [o]; rfl⟩

theorem among_toc (n : Slice Std.U8) : Among tables n (relro.toc n) := by
  rw [tables_eq]; unfold relro.toc; among

private theorem bit (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : 1#u64 <<< k = ok ⟨1#64 <<< k.toNat⟩ := Straight.shl _ _ h
private theorem write_bit : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rw [bit _ (by decide)]; rfl
private theorem code_bit : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rw [bit _ (by decide)]; rfl
private theorem thread_bit : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; rw [bit _ (by decide)]; rfl

private theorem masked (flags m v : Std.U64) : (flags &&& m = v) = (flags.val &&& m.val = v.val) := by
  rw [UScalar.eq_equiv]; simp only [UScalar.val_and]

theorem named_exact (n : Slice Std.U8) (flags : Std.U64) (now : Bool) :
    Gives (fun b => b = named (bytes n) flags.val now) (relro.is_relro n flags now) := by
  have mask : (1#u64 ||| 4#u64 : Std.U64) = 5#u64 := by decide
  have tls := masked flags 1024#u64 0#u64
  have wr := masked flags 5#u64 1#u64
  unfold relro.is_relro
  simp only [thread_bit,write_bit,code_bit,lift,bind_ok,mask]
  refine .either (fun h => ⟨_,rfl,?_⟩) (fun h => ?_)
  · have : flags.val &&& 1024 ≠ 0 := by simpa [tls] using h
    simp [named,this]
  have t : (flags.val &&& 1024 != 0) = false := by simpa [tls] using h
  refine Gives.next (P := fun b => b = always.contains (bytes n)) ?_ fun a isA => ?_
  · change Among always n _
    rw [always_eq]; among
  refine .either (fun h => ⟨_,rfl,by simp only [named,← isA,h,Bool.or_true,Bool.true_or]⟩) (fun h => ?_)
  have a' : a = false := by simpa using h
  cases now with
  | false => exact ⟨_,rfl,by simp only [named,t,← isA,a']; rfl⟩
  | true =>
    simp only [↓reduceIte]
    refine Gives.next (P := fun b => b = got.contains (bytes n)) ?_ fun g isG => ?_
    · change Among got n _
      rw [got_eq]; clear isA a' tls wr; among
    refine .either (fun h => ⟨_,rfl,by simp only [named,← isG,h,Bool.true_or,Bool.true_and,Bool.or_true]⟩) (fun h => ?_)
    have g' : g = false := by simpa using h
    refine Gives.next (P := fun b => b = plts.contains (bytes n)) ?_ fun p isP => ?_
    · change Among plts n _
      rw [plts_eq]; clear isA a' isG g' tls wr; among
    refine .either (fun h => ⟨_,rfl,?_⟩) (fun h => ⟨_,rfl,?_⟩)
    · simp only [named,t,← isA,a',← isG,g',← isP,h,wr,Bool.false_or,Bool.true_and]; rfl
    · have p' : p = false := by simpa using h
      simp only [named,t,← isA,a',← isG,g',← isP,p']; rfl

theorem kept_exact (s : Section) (now : Bool) : ∃ lazy, bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok lazy ∧
    Gives (fun b => b = kept (bytes s.name) s.flags.val s.sh_type.val s.rank.val now lazy) (relro.in_relro_for s now false) := by
  obtain ⟨lazy,isL,-⟩ := RelroTests.lazy_slots s.inputs
  refine ⟨lazy,isL,?_⟩
  have rank : (s.rank = 34#u16) = (s.rank.val = 34) := by rw [UScalar.eq_equiv]; rfl
  have stays : relro.stays_after_startup s now =
      ok (s.flags.val &&& 1 != 0 && !(s.flags.val &&& 1024 != 0 && s.sh_type.val == 8) && (now || !lazy)) := by
    have nobits : bald_layout_merge_types.OutputSection.is_nobits s = ok (s.sh_type.val == 8) := by
      unfold bald_layout_merge_types.OutputSection.is_nobits
      simp only [global_simps]
      congr 1
      rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
    have w := masked s.flags 1#u64 0#u64
    have t := masked s.flags 1024#u64 0#u64
    unfold relro.stays_after_startup
    simp only [write_bit,thread_bit,lift,bind_ok,nobits,isL,w,bne_iff_ne,ne_eq,t,UScalar.ofNatCore_val_eq]
    generalize s.flags.val &&& 1 = one
    generalize s.flags.val &&& 1024 = two
    by_cases c1 : one = 0
    · simp [c1]
    by_cases c2 : two = 0 <;> by_cases c3 : s.sh_type.val = 8 <;> cases now <;> cases lazy <;> simp [c1,c2,c3]
  unfold relro.in_relro_for
  rw [stays,bind_ok]
  refine .either (fun h => ?_) (fun h => ⟨_,rfl,by unfold kept; rw [Bool.not_eq_true] at h; rw [h]; rfl⟩)
  unfold kept
  rw [h,Bool.true_and]
  refine (named_exact s.name s.flags now).next fun a isA => ?_
  rw [← isA]
  refine .either (fun h => ?_) (fun h => ?_)
  · rw [h]
    simp only [Bool.false_eq_true,↓reduceIte,rank]
    refine .either (fun r => ⟨_,rfl,by simp [r]⟩) (fun r => ?_)
    refine (among_toc s.name).next fun b isB => ⟨_,rfl,?_⟩
    subst isB
    simp [r]
  · have a' : a = false := by simpa using h
    rw [a']
    simp only [Bool.false_eq_true,↓reduceIte,rank,isL,bind_ok]
    refine Gives.next (P := fun b => b = (now || s.rank.val == 34)) ?_ fun r isR => ?_
    · refine .either (fun h => ⟨_,rfl,by simp [h]⟩) (fun h => ⟨_,rfl,?_⟩)
      have : now = false := by simpa using h
      subst this; show decide _ = _; rw [Bool.false_or,Bool.eq_iff_iff]; simp
    refine (among_late s.name r).next fun l isL' => ?_
    refine .either (fun h => ⟨_,rfl,by rw [← isR,← isL',h]; rfl⟩) (fun h => ?_)
    have l' : l = false := by simpa using h
    obtain ⟨g,run,isG⟩ := among_gnu s.name (decide (s.rank.val = 34)) lazy
    refine ⟨g,run,?_⟩
    rw [isG,← isR,← isL',l',Bool.false_or]
    congr 2

/-- What the test for a GOT with a protected header says. Such a section is not from a script. -/
theorem header_exact (s : Section) (plain : s.script_command = none) :
    ∃ lazy, bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok lazy ∧
      Gives (fun b => b = (got.contains (bytes s.name) && lazy && s.sh_type.val != 8)) (relro.has_lazy_header s) := by
  obtain ⟨lazy,isL,-⟩ := RelroTests.lazy_slots s.inputs
  obtain ⟨h,isH,-⟩ : RelroTests.Returns bald_layout_merge_types.SectionOrigin.HOST := by
    unfold bald_layout_merge_types.SectionOrigin.HOST; exact ⟨_,Straight.shl _ _ (by decide),trivial⟩
  have script : bald_layout_merge_types.OutputSection.script_index s = ok none := by
    unfold bald_layout_merge_types.OutputSection.script_index bald_layout_merge_types.OutputSection.script_id
    rw [plain]; simp [core.option.Option.filter,core.option.Option.map]
  refine ⟨lazy,isL,?_⟩
  unfold relro.has_lazy_header
  refine Gives.next (P := fun b => b = got.contains (bytes s.name)) ?_ fun g isG => ?_
  · change Among got s.name _
    rw [got_eq]; among
  rw [← isG]
  refine .either (fun h => ?_) (fun h => ⟨_,rfl,by have : g = false := by simpa using h
                                                   simp [this]⟩)
  simp only [script,isL,bind_ok,core.option.Option.is_none,h]
  cases lazy with
  | false => exact ⟨_,rfl,by simp⟩
  | true =>
    refine ⟨_,rfl,?_⟩
    simp only [global_simps]
    rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]

/-- RELRO never protects `.bss`. -/
theorem bss_free (s : Section) (now : Bool) (name_ : bytes s.name = str ".bss") (own : s.flags.val.testBit 10 = false) :
    relro.in_relro_for s now false = ok false := by
  obtain ⟨lazy,-,k,run,is⟩ := kept_exact s now
  have calm : s.flags.val &&& 1024 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and,show 1024 = 2^10 by rfl,Nat.testBit_two_pow]
    by_cases e : 10 = i
    · subst e; simp [own]
    · simp [e]
  have a : always.contains (str ".bss") = false := by decide
  have b : got.contains (str ".bss") = false := by decide
  have c : plts.contains (str ".bss") = false := by decide
  have d : ifuncs.contains (str ".bss") = false := by decide
  have e : others.contains (str ".bss") = false := by decide
  rw [run,is]
  unfold kept named
  rw [name_]
  simp only [calm,a,b,c,d,e]
  cases now <;> simp

#print axioms bss_free
#print axioms kept_exact
#print axioms header_exact
end RelroNames
