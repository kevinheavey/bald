import SystemLinkTlsLocal

/-! Code that a linker has put in place of a thread-local access. The replacements of
`LinkTlsForms` run from any registers and leave the address of the variable, or its offset, in the
register that the inputs expect. This says so for code in memory. -/
namespace SystemLink.Thread
open Relr Relr.Elf Relr.Store Relr.Dynamic
open LinkReference.TlsLower (Form Callee Regs set run operand gdForm ldForm subForm ieForm descForm loadTP loadEffect strip exec)
open Relr.Dynamic.Runtime (Call)
open Relr.Dynamic.Tls (Module Block)

/-- A signed 32-bit number as it is added to an address. -/
def widen (d : Nat) : Nat := if d < 2^31 then d else d+(2^64-2^32)

theorem operand_peek (m : File) (p : Nat) : operand (m p) (m (p+1)) (m (p+2)) (m (p+3)) = widen (peek 4 m p) := by
  simp only [operand,widen,peek,Store.read,List.range,List.range.loop,List.map_cons,List.map_nil,value,Nat.add_zero]
  generalize m p = a; generalize m (p+1) = b; generalize m (p+2) = c; generalize m (p+3) = d
  rw [show a+256*b+65536*c+16777216*d = a+256*(b+256*(c+256*(d+256*0))) by omega]

/-- The replacement is in memory at `a`, apart from its four-byte operand. -/
def Installed (m : File) (a : Nat) (f : Form) : Prop :=
  ∀ i (lt : i < f.code.length), (∀ n, f.imm = some n → i < n ∨ n+4 ≤ i) → m (a+i) = f.code[i]

theorem installed_read {m : File} {a : Nat} {f : Form} (h : Installed m a f) (fits : ∀ n, f.imm = some n → n+4 ≤ f.code.length) :
    Store.read m a f.code.length = f.install (match f.imm with
      | some n => [m (a+n),m (a+n+1),m (a+n+2),m (a+n+3)]
      | none => []) := by
  unfold Form.install
  apply List.ext_getElem?
  intro i
  cases e : f.imm with
  | none =>
    simp only
    by_cases lt : i < f.code.length
    · simp only [Store.read,List.getElem?_map,List.getElem?_range lt,Option.map_some,List.getElem?_eq_getElem lt]
      exact congrArg some (h i lt (by simp [e]))
    · rw [List.getElem?_eq_none (by simpa using lt),List.getElem?_eq_none (by omega)]
  | some n =>
    have room := fits n e
    simp only
    by_cases lt : i < f.code.length
    · simp only [Store.read,List.getElem?_map,List.getElem?_range lt,Option.map_some]
      by_cases low : i < n
      · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt low,List.getElem?_eq_getElem lt]
        exact congrArg some (h i lt (by simp [e]; omega))
      · by_cases high : n+4 ≤ i
        · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
          simp only [List.length_append,List.length_take,List.length_cons,List.length_nil]
          rw [show n+4+(i-(min n f.code.length+(0+1+1+1+1))) = i by omega,List.getElem?_eq_getElem lt]
          exact congrArg some (h i lt (by simp [e]; omega))
        · rw [List.append_assoc,List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
          simp only [List.length_take]
          rw [show min n f.code.length = n by omega]
          have : i = n ∨ i = n+1 ∨ i = n+2 ∨ i = n+3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp [Nat.add_assoc]
    · rw [List.getElem?_eq_none (by simpa using lt),List.getElem?_eq_none (by simp; omega)]

/-- The registers after a call that has returned this address. -/
def returned (s : Regs) (a : Nat) : Regs := set s 0 a

/-- In place of a general-dynamic call: the thread pointer plus the stored offset. -/
theorem general_runs {m : File} {a : Nat} {before after : List Nat} {f : Form} {c : Callee} (found : gdForm before after = some (f,c))
    (h : Installed m a f) (tp : Nat) (s : Regs) :
    run tp 3 s (Store.read m a f.code.length) = some (returned s (tp+widen (peek 4 m (a+12)))) := by
  have imm : f.imm = some 12 ∧ 16 ≤ f.code.length := by
    unfold gdForm at found
    dsimp only at found
    repeat' split at found
    all_goals first | contradiction | (cases found; exact ⟨rfl,by decide⟩)
  rw [installed_read h (by simp [imm.1]; exact imm.2)]
  simp only [imm.1]
  rw [LinkReference.TlsLower.gd_result found,operand_peek]
  exact congrArg some (funext fun i => by unfold returned LinkReference.TlsLower.set; split <;> omega)

/-- In place of a local-dynamic call: the thread pointer, from which later offsets count. -/
theorem local_runs {m : File} {a : Nat} {before after : List Nat} {f : Form} {c : Callee} (found : ldForm before after = some (f,c))
    (h : Installed m a f) (tp : Nat) (s : Regs) :
    run tp 3 s (Store.read m a f.code.length) = some (returned s tp) := by
  have imm : f.imm = none := by
    unfold ldForm at found
    repeat' split at found
    all_goals first | contradiction | (cases found; rfl)
  rw [installed_read h (by simp [imm])]
  simp only [imm]
  exact LinkReference.TlsLower.ld_result found tp s

/-- Bald's form subtracts the size of the block, so the result is the start of the block. -/
theorem start_runs {m : File} {a gap : Nat} {before after : List Nat} {f : Form} {c : Callee} (found : subForm gap before after = some (f,c))
    (h : Installed m a f) (tp : Nat) (s : Regs) :
    run tp 4 s (Store.read m a f.code.length) = some (returned s (tp % 2^64+2^64-gap)) := by
  have imm : f.imm = none := by
    unfold subForm at found
    dsimp only at found
    repeat' split at found
    all_goals first
      | contradiction
      | (cases found; rfl)
      | (unfold ldForm at found
         repeat' split at found
         all_goals first | contradiction | (cases found; rfl))
  rw [installed_read h (by simp [imm])]
  simp only [imm]
  exact LinkReference.TlsLower.sub_result found tp s

/-- In place of a load or an addition of the offset: the same with the stored offset. -/
theorem initial_runs {m : File} {a rex op r : Nat} {f : Form} (small : r < 256) (found : ieForm [rex,op,r] = some f)
    (h : Installed m a f) (tp : Nat) (s : Regs) :
    run tp 1 s (Store.read m a f.code.length) = some (loadEffect s rex op r (widen (peek 4 m (a+3)))) := by
  have imm : f.imm = some 3 ∧ f.code.length = 7 := by
    unfold ieForm at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at found
    obtain ⟨_,_,q,_,rest⟩ := found
    split at rest
    · simp only [pure,Option.some.injEq] at rest; subst rest; exact ⟨rfl,rfl⟩
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest <;> (simp only [pure,Option.some.injEq] at rest; subst rest; exact ⟨rfl,rfl⟩)
  rw [installed_read h (by simp [imm.1,imm.2])]
  simp only [imm.1]
  rw [LinkReference.TlsLower.ie_result small found,operand_peek]

/-- In place of the address of a descriptor: the offset that its call would return. The call is now a no-op. -/
theorem descriptor_runs {m : File} {a rex r : Nat} {f : Form} (small : r < 256) (found : descForm [rex,0x8d,r] = some f)
    (h : Installed m a f) (tp : Nat) (s : Regs) :
    run tp 1 s (Store.read m a f.code.length) = some (set s (r/8+8*(rex/4%2)) (widen (peek 4 m (a+3)))) ∧
      run tp 1 s [0x66,0x90] = some s := by
  have imm : f.imm = some 3 ∧ f.code.length = 7 := by
    unfold descForm at found
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at found
    obtain ⟨_,_,q,_,rest⟩ := found
    simp only [pure,Option.some.injEq] at rest; subst rest; exact ⟨rfl,rfl⟩
  refine ⟨?_,LinkReference.TlsLower.desc_call tp s⟩
  rw [installed_read h (by simp [imm.1,imm.2])]
  simp only [imm.1]
  rw [LinkReference.TlsLower.desc_result small found,operand_peek]

/-! ## Our own static programs -/

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {t : Modules}

theorem small_general {before after : List Nat} {f : Form} {c : Callee} (found : gdForm before after = some (f,c)) :
    ∀ n ∈ f.code, n < 256 := by
  unfold gdForm at found
  dsimp only at found
  repeat' split at found
  all_goals first | contradiction | (cases found; decide)

theorem small_local {before after : List Nat} {f : Form} {c : Callee} (found : ldForm before after = some (f,c)) :
    ∀ n ∈ f.code, n < 256 := by
  unfold ldForm at found
  repeat' split at found
  all_goals first | contradiction | (cases found; decide)

/-- The rewritten code of a program without a loader, in memory. Each relocation of the input is still
there or has a replacement, whose bytes are there apart from relocated fields. -/
theorem lowered_loaded (k : Linked x b v) {i : Nat} (hi : i < x.plan.atoms.size) {c : Contribution} {target : Nat → Lower.Target}
    (ran : Lower.run c target = .ok (x.plan.atoms[i]!).data) (stored : (x.plan.atoms[i]!).data.zero = false)
    (fixed : (x.plan.atoms[i]!).data.writes = false) (whole : (x.plan.atoms[i]!).data.size = (x.plan.atoms[i]!).data.data.size)
    (history : List Call) :
    ∃ cs, Lower.Accounted c target [] cs (x.plan.atoms[i]!).data.relocs ∧ ∀ y ∈ cs, ∀ j (lt : j < y.code.length),
      ¬Relocated x.machine (x.plan.atoms[i]!).data.relocs.toList (y.start+j) →
        v.memory b l history (l.bias+x.layout.atoms[i]!+y.start+j) = y.code[j] % 256 := by
  obtain ⟨cs,accounted,fits,inside,_⟩ := Lower.run_exact ran
  refine ⟨cs,accounted,fun y hy j lt out => ?_⟩
  have byte := inside y hy j lt
  have size := (Lower.run_shape ran).1
  have room := fits y hy
  rw [Nat.add_assoc,section_loaded k.usual k.facts k.read hi stored fixed (by omega) out byte history]
  simp

/-- So a replacement that has the form of a known one is installed. -/
theorem lowered_installed {m : File} {a : Nat} {f : Form} {r : Reloc} {base : Bool} (small : ∀ n ∈ f.code, n < 256)
    (bytes_ : ∀ j (lt : j < (Lower.Change.of f r base).code.length), (∀ n, f.imm = some n → j < n ∨ n+4 ≤ j) →
      m (a+j) = (Lower.Change.of f r base).code[j] % 256) : Installed m a f := by
  intro j lt out
  rw [bytes_ j lt out]
  exact Nat.mod_eq_of_lt (small _ (List.getElem_mem lt))

/-- What the replacement of a general-dynamic call returns in a static program: the address of the variable. -/
theorem program_general (k : Linked x b v) (placed : Placed x v t) (program : x.plan.shared = false) {before after : List Nat} {f : Form}
    {c : Callee} (found : gdForm before after = some (f,c)) {a : Nat} {history : List Call}
    (h : Installed (v.memory b l history) a f) {g : Image.Field} (o : Offset x v g .threadOffset 4 .signed) (at_ : l.bias+g.addr = a+12)
    (some_ : v.template.isSome = true) {off : Nat} (is : (off : Int) = (x.symbol (x.fieldKey g) : Int)+g.reloc.addend-x.layout.template)
    (sizes : t.own.segment.filesz ≤ t.own.segment.memsz) (inside : off < t.own.segment.memsz)
    {blocks : List Block} {tp : Nat} (valid : Tls.layout blocks) (live : t.own.block tp ∈ blocks) (s : Regs) :
    ∃ q, run tp 3 s (Store.read (v.memory b l history) a f.code.length) = some (returned s q) ∧
      Reaches blocks tp t.own off (some q) := by
  refine ⟨(tp+widen (peek 4 (v.memory b l history) (a+12))) % 2^64,?_,?_⟩
  · rw [general_runs found h]
    exact congrArg some (funext fun i => by unfold returned LinkReference.TlsLower.set; split <;> omega)
  · have := exec_reaches (l := l) k placed program o some_ is sizes inside history valid live
    rw [at_] at this
    simp only at this
    unfold widen
    split at this <;> rename_i low <;> simp only [low,ite_true,ite_false]
    · exact this
    · rwa [Nat.add_assoc] at this

end SystemLink.Thread
