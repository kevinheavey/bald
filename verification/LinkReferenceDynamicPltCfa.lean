import LinkReferenceDynamicCompareUnwind
import LinkReferenceFrameRules
import LinkReferenceDwarfProofs

/-! Read and execute both GNU x86-64 PLT frames. A five-byte push
follows a six-byte jump in an ordinary slot or a four-byte ENDBR64
in a split PLT. Its end selects the caller’s stack offset. -/
namespace LinkReference.Dynamic.Compare.Unwind
open Frames.Cfa
open Frames.Cfa.Dwarf

def pltCodeFor (cut : Nat) : Code :=
  #[.breg 7 8,.breg 16 0,.push 15,.binary .and,.push cut,
    .binary .ge,.push 3,.binary .shl,.binary .add]

def pltCode := pltCodeFor 11

theorem pltProgram : program pltRules =
    some [.adjust 16,.advance 6,.adjust 24,.advance 10,.defExpression pltCode] := by decide

theorem splitProgram : program (pltRulesFor true) =
    some [.adjust 16,.advance 6,.adjust 24,.advance 10,.defExpression (pltCodeFor 9)] := by decide

private theorem fits {n : Nat} (h : n < 2^64) : word n = n := by
  have h' : (n : Int) < 2^64 := by omega
  rw [word,Int.emod_eq_of_lt (Int.natCast_nonneg n) h',Int.toNat_natCast]

theorem pltExpression (cut : Nat) (small : cut < 9223372036854775808)
    (s : Snapshot) (init : s.cfa = none) {sp ip : Nat}
    (rsp : s.regs 7 = some sp) (rip : s.regs 16 = some ip)
    (stack : sp+16 < 2^64) (inst : ip < 2^64) :
    eval (pltCodeFor cut) s = some (sp + if ip%16 ≥ cut then 16 else 8) := by
  have base : word ((sp : Int)+8) = sp+8 := by
    rw [← show (↑(sp+8) : Int) = sp+8 by simp]
    exact fits (by omega)
  have mask : ip &&& 15 = ip % 16 := Nat.and_two_pow_sub_one_eq_mod ip 4
  have ge : binary (ip%16) cut .ge = some (if ip%16 ≥ cut then 1 else 0) := by
    have lo : ip%16 < 9223372036854775808 := by omega
    simp [binary,extend,lo,small,bit]
    split <;> split <;> omega
  have shift : binary (if ip%16 ≥ cut then 1 else 0) 3 .shl =
      some (if ip%16 ≥ cut then 8 else 0) := by split <;> rfl
  have add : binary (sp+8) (if ip%16 ≥ cut then 8 else 0) .add =
      some (sp + if ip%16 ≥ cut then 16 else 8) := by
    split <;> simp only [binary,Nat.mod_eq_of_lt (by omega : sp+8+8 < 2^64),
      Nat.mod_eq_of_lt (by omega : sp+8+0 < 2^64)] <;> congr 1 <;> omega
  apply evaluation.mpr
  refine ⟨9,by simp [pltCodeFor],?_⟩
  rw [Snapshot.initial,init]
  refine .more (op := .breg 7 8) (next := 1) (after := [sp+8]) (by decide) rfl
    (by simp [Dwarf.step,rsp,base]) ?_
  refine .more (op := .breg 16 0) (next := 2) (after := [ip,sp+8]) (by simp) rfl
    (by simp [Dwarf.step,rip,fits inst]) ?_
  refine .more (op := .push 15) (next := 3) (after := [15,ip,sp+8]) (by simp) rfl rfl ?_
  refine .more (op := .binary .and) (next := 4) (after := [ip%16,sp+8]) (by simp) rfl
    (by simp [Dwarf.step,binary,mask]) ?_
  refine .more (op := .push cut) (next := 5) (after := [cut,ip%16,sp+8]) (by simp) rfl rfl ?_
  refine .more (op := .binary .ge) (next := 6)
    (after := [if ip%16 ≥ cut then 1 else 0,sp+8]) (by simp) rfl (by simp [Dwarf.step,ge]) ?_
  refine .more (op := .push 3) (next := 7)
    (after := [3,if ip%16 ≥ cut then 1 else 0,sp+8]) (by simp) rfl rfl ?_
  refine .more (op := .binary .shl) (next := 8)
    (after := [if ip%16 ≥ cut then 8 else 0,sp+8]) (by simp) rfl (by simp [Dwarf.step,shift]) ?_
  refine .more (op := .binary .add) (next := 9)
    (after := [sp + if ip%16 ≥ cut then 16 else 8]) (by simp) rfl (by simp [Dwarf.step,add]) ?_
  exact .done (by simp) rfl

theorem pltRow {len i : Nat} (stub : 16 ≤ i) (inside : i < len) :
    (program pltRules).bind (fun ops => lookup ops len i) =
      some {initial with offset := 24, frame := some pltCode} := by
  have bound : 16 ≤ len := by omega
  rw [pltProgram]
  simp [initial,lookup,guard,interpret,Frames.Cfa.step,State.find,State.rows,stub,bound,inside]

theorem splitRow {len i : Nat} (stub : 16 ≤ i) (inside : i < len) :
    (program (pltRulesFor true)).bind (fun ops => lookup ops len i) =
      some {initial with offset := 24, frame := some (pltCodeFor 9)} := by
  have bound : 16 ≤ len := by omega
  rw [splitProgram]
  simp [initial,lookup,guard,interpret,Frames.Cfa.step,State.find,State.rows,stub,bound,inside]

/-- PLT0 is common to all lazy calls. At byte six the link-map
word joins the relocation index already on the stack. -/
theorem headerRow {len i : Nat} (header : i < 16) (room : 16 ≤ len) :
    (program (pltRulesFor true)).bind (fun ops => lookup ops len i) =
      some {initial with offset := if 6 ≤ i then 24 else 16} := by
  have inside : i < len := by omega
  rw [splitProgram]
  by_cases h : 6 ≤ i <;>
    simp [initial,lookup,guard,interpret,Frames.Cfa.step,State.find,State.rows,
      Nat.not_le.mpr header,room,inside,h]

private theorem extraCode {o : Relr.Dynamic.Dso} {f} (ok : plt o = .ok f) :
    f.instructions = pltRules := by
  dsimp only [plt] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
    obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
    obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
    exact congrArg Frames.Live.instructions (Except.ok.inj ok).symm
  · contradiction

theorem Scan.pltCfa {j : Job} {b : ByteArray} {g : Group j b}
    {fs : List Frames.Live} {base : Nat} (a : Scan g fs base) (classic : j.ibt = false)
    {f : Frames.Live} (extra : f ∈ a.extra) {i : Nat} (stub : 16 ≤ i) (inside : i < f.span.size)
    {sp ip : Nat} (regs mem : Words) (rsp : regs 7 = some sp) (rip : regs 16 = some ip)
    (stack : sp+16 < 2^64) (inst : ip < 2^64) :
    (Frames.Stream.rules b a.image.tables.index (f.span.start+i)).bind (·.cfa regs mem) =
      some (sp + if ip%16 ≥ 11 then 16 else 8) := by
  have live : f ∈ fs.map (move base) ++ a.extra :=
    List.mem_append_right _ extra
  rw [a.correct.rule live inside,extraCode (o := g.main) (f := f)
    (by simpa [Generated,classic] using a.generated f extra),pltRow stub inside]
  exact pltExpression 11 (by decide) ⟨regs,mem,none⟩ rfl rsp rip stack inst

/-- Use the actual lazy-stub PC and the word saved under the
optional push to recover both caller registers. -/
theorem Scan.pltCaller {j : Job} {b : ByteArray} {g : Group j b}
    {fs : List Frames.Live} {base : Nat} (a : Scan g fs base) (classic : j.ibt = false)
    {f : Frames.Live} (extra : f ∈ a.extra) {i bias : Nat} (stub : 16 ≤ i) (inside : i < f.span.size)
    {sp pc : Nat} (regs mem : Words) (rsp : regs 7 = some sp)
    (rip : regs 16 = some (bias+f.span.start+i))
    (stack : sp+16 < 2^64) (inst : bias+f.span.start+i < 2^64)
    (aligned : (bias+f.span.start)%16 = 0)
    (saved : mem (sp + if i%16 ≥ 11 then 8 else 0) = some pc) :
    (Frames.Stream.rules b a.image.tables.index (f.span.start+i)).bind (·.caller regs mem) =
      some (sp + if i%16 ≥ 11 then 16 else 8,pc) := by
  have live : f ∈ fs.map (move base) ++ a.extra :=
    List.mem_append_right _ extra
  have cfa := a.pltCfa classic extra stub inside regs mem rsp rip stack inst
  rw [a.correct.rule live inside,extraCode (o := g.main) (f := f)
    (by simpa [Generated,classic] using a.generated f extra),pltRow stub inside] at cfa ⊢
  rw [Nat.add_mod (bias+f.span.start) i,aligned,Nat.zero_add,Nat.mod_mod] at cfa
  apply return_slot (r := {initial with offset := 24, frame := some pltCode}) rfl cfa
  · split <;> omega
  · rw [show sp + (if i%16 ≥ 11 then 16 else 8) - 8 =
        sp + (if i%16 ≥ 11 then 8 else 0) by split <;> omega]
    exact saved

/-- Every extra frame in a protected helper describes a real table.
Use the header and cold entry offsets for .plt. A bound-only
table has the initial rule at every PC. -/
theorem Scan.splitRule {j : Job} {b : ByteArray} {g : Group j b}
    {fs : List Frames.Live} {base : Nat} (a : Scan g fs base) (ibt : j.ibt = true)
    {f : Frames.Live} (extra : f ∈ a.extra) {i : Nat} (inside : i < f.span.size) :
    let o := Provider.image g.main
    let row := Frames.Stream.rules b a.image.tables.index (f.span.start+i)
    ∃ rs ∈ (Relr.Dynamic.Runtime.records o).toOption,
      (Ibt.Cold o rs f.span.start ∧ f.span.size = 16*((Ibt.jumps rs).length+1) ∧
        row = some (if i < 16 then {initial with offset := if 6 ≤ i then 24 else 16}
                    else {initial with offset := 24, frame := some (pltCodeFor 9)})) ∨
      (Ibt.Bound o rs f.span.start f.span.size ∧ row = some initial) := by
  have live : f ∈ fs.map (move base) ++ a.extra := List.mem_append_right _ extra
  have ok : Protected g.main f := by simpa [Generated,ibt] using a.generated f extra
  obtain ⟨rs,h,cover⟩ := ok
  refine ⟨rs,h,?_⟩
  dsimp only
  rw [a.correct.rule live inside]
  rcases cover with ⟨_,cold,size,prog⟩ | ⟨bound,prog⟩
  · refine Or.inl ⟨cold,size,?_⟩
    rw [prog]
    split
    · exact headerRow (by assumption) (by omega)
    · exact splitRow (by omega) inside
  · refine Or.inr ⟨bound,?_⟩
    rw [prog,Option.bind_some]
    simp [lookup,guard,interpret,State.find,State.rows,inside]

end LinkReference.Dynamic.Compare.Unwind
