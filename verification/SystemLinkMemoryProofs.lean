import SystemLinkLoadedProofs
import SystemLinkProofs

/-! What a linked file does in memory. `Facts` speaks about the bytes of the file and the
loader's view of them. These results speak about the program after startup and after any
functions have been bound at their first call, in any order and at any load address. -/
namespace SystemLink
open Std Relr Relr.Elf Relr.Store Relr.Dynamic
open Relr.Dynamic.Runtime (Call)

variable {x : Image} {b : ByteArray} {v : View} {l : View.Loader} {address : Key → Nat}

private theorem word_eight (usual : v.Usual) (h : Facts x b v) : x.machine.word = 8 := h.machine ▸ View.written_eight usual

private theorem space_eight (usual : v.Usual) (h : Facts x b v) : x.machine.space = 2^64 := by
  unfold Machine.space
  rw [← h.machine,usual]
  rfl

private theorem usual_x86 (h : Facts x b v) (machine : x.machine = .x86) : v.Usual := by
  rw [View.Usual,h.machine,machine]
  rfl

private theorem byte_away {a n i : Nat} {w : Nat × Nat} (lt : i < n)
    (away : w.1+w.2 ≤ a ∨ a+n ≤ w.1) : a+i < w.1 ∨ w.1+w.2 ≤ a+i :=
  away.elim (fun low => .inr (Nat.le_trans low (Nat.le_add_right _ _)))
    (fun high => .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) high))

/-- Code, constants and the PLT keep the bytes of the file. -/
theorem constant_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {s : Nat × Nat} (mem : s ∈ x.constant) {p : Nat}
    (at_ : v.offset b s.1 s.2 = some p) (history : List Call) {i : Nat} (lt : i < s.2) :
    v.memory b l history (l.bias+s.1+i) = bytes b (p+i) :=
  View.memory_loads usual r.layout history s.1 s.2 p i at_ lt fun w hw => byte_away lt (h.constant s mem w hw)

theorem bytes_get {d : ByteArray} {i : Nat} {y : UInt8} (h : d.data[i]? = some y) : bytes d i = y.toNat := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
  unfold bytes
  rw [dite_eq_left (show i < d.size from lt),← eq]
  rfl

private theorem extract_get {d : ByteArray} {p n i : Nat} (fits : p+n ≤ d.size) (lt : i < n) :
    (d.extract p (p+n)).data[i]? = d.data[p+i]? := by
  have : d.data.size = d.size := rfl
  rw [ByteArray.data_extract,Array.getElem?_extract,ite_eq_left (by omega)]

private theorem section_constant {i : Nat} (hi : i < x.plan.atoms.size)
    (stored : (x.plan.atoms[i]!).data.zero = false) (fixed : (x.plan.atoms[i]!).data.writes = false)
    (some_ : (x.plan.atoms[i]!).data.size ≠ 0) : (x.layout.atoms[i]!,(x.plan.atoms[i]!).data.size) ∈ x.constant := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩))
  simp [fixed,stored,some_]

/-- The bytes of an input section that the program does not write reach memory
unchanged, apart from fields of relocations. -/
theorem section_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {i j : Nat} (hi : i < x.plan.atoms.size)
    (stored : (x.plan.atoms[i]!).data.zero = false) (fixed : (x.plan.atoms[i]!).data.writes = false)
    (lt : j < (x.plan.atoms[i]!).data.size) (out : ¬Relocated x.machine (x.plan.atoms[i]!).data.relocs.toList j)
    {y : UInt8} (input : (x.plan.atoms[i]!).data.data.data[j]? = some y) (history : List Call) :
    v.memory b l history (l.bias+x.layout.atoms[i]!+j) = y.toNat := by
  have nonempty := Nat.ne_of_gt (Nat.zero_lt_of_lt lt)
  obtain ⟨p,at_,same⟩ := byte_exact h hi stored nonempty out
  rw [constant_loaded usual h r (section_constant hi stored fixed nonempty) at_ history lt]
  rw [extract_get (Mapping.mapRange_sound at_).2 lt,input] at same
  exact bytes_get same

/-- The same for bytes of writable sections before the program changes them. -/
theorem data_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {i j : Nat} (hi : i < x.plan.atoms.size)
    (stored : (x.plan.atoms[i]!).data.zero = false) (lt : j < (x.plan.atoms[i]!).data.size)
    (out : ¬Relocated x.machine (x.plan.atoms[i]!).data.relocs.toList j)
    (away : ∀ w ∈ v.writes b, x.layout.atoms[i]!+j < w.1 ∨ w.1+w.2 ≤ x.layout.atoms[i]!+j)
    {y : UInt8} (input : (x.plan.atoms[i]!).data.data.data[j]? = some y) (history : List Call) :
    v.memory b l history (l.bias+x.layout.atoms[i]!+j) = y.toNat := by
  obtain ⟨p,at_,same⟩ := byte_exact h hi stored (Nat.ne_of_gt (Nat.zero_lt_of_lt lt)) out
  rw [View.memory_loads usual r.layout history _ _ p j at_ lt away]
  rw [extract_get (Mapping.mapRange_sound at_).2 lt,input] at same
  exact bytes_get same

/-- Zero-filled storage starts out as zero, except where the loader writes. For thread-local storage this is
about each thread's copy, which the loader makes. -/
theorem zero_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {i j : Nat} (hi : i < x.plan.atoms.size)
    (empty : (x.plan.atoms[i]!).data.zero = true) (plain : (x.plan.atoms[i]!).data.tls = false) (lt : j < (x.plan.atoms[i]!).data.size)
    (away : ∀ w ∈ v.writes b, x.layout.atoms[i]!+j < w.1 ∨ w.1+w.2 ≤ x.layout.atoms[i]!+j) (history : List Call) :
    v.memory b l history (l.bias+x.layout.atoms[i]!+j) = 0 := by
  have zeros := h.copied i (List.mem_range.mpr hi)
  simp only [empty,plain,Bool.false_and,Bool.false_eq_true,ite_false,Bool.true_or,ite_true] at zeros
  unfold View.zeros at zeros
  rcases Bool.or_eq_true_iff.mp zeros with bss | stored
  · obtain ⟨⟨s,_,_⟩,mem,ok⟩ := List.any_eq_true.mp bss
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have hs : s ∈ v.segments := by rw [h.headers]; exact List.mem_map.mpr ⟨_,mem,rfl⟩
    rw [Nat.add_assoc,View.untouched usual away]
    unfold View.mapped Mapping.loadedByte
    simp only [Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
    cases found : v.segments.find? (Mapping.resident (x.layout.atoms[i]!+j)) with
    | none => rfl
    | some t =>
      have here := List.find?_some found
      have row := List.all_eq_true.mp r.layout s hs
      simp only [ok.1.1,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at row
      have other := row.2 t (List.mem_of_find?_eq_some found)
      simp only [Mapping.resident,decide_eq_true_eq] at here
      have same : s = t := by
        rcases other with a | a | ⟨a,_⟩
        · exact absurd here.1 a
        · exact a
        · omega
      subst same
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.getD_some]
      rw [ite_eq_right (by omega)]
  · split at stored
    · rename_i p at_
      rw [View.memory_loads usual r.layout history _ _ p j at_ lt away]
      have fits := (Mapping.mapRange_sound at_).2
      have size : (b.extract p (p+(x.plan.atoms[i]!).data.size)).data.size = (x.plan.atoms[i]!).data.size := by
        simp only [ByteArray.data_extract,Array.size_extract]
        have : b.data.size = b.size := rfl
        omega
      have zero := Array.all_eq_true.mp stored j (by omega)
      have byte := extract_get (d := b) fits lt
      rw [Array.getElem?_eq_getElem (by omega),eq_of_beq zero] at byte
      exact bytes_get byte.symm
    · simp only [beq_iff_eq] at stored
      omega

private theorem peek_file (usual : v.Usual) {a n p : Nat} (ok : Mapping.layoutOk v.segments b.size = true) (at_ : v.offset b a n = some p)
    (away : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1) (history : List Call) :
    peek n (v.memory b l history) (l.bias+a) = number b p n := by
  unfold peek number
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  exact View.memory_loads usual ok history a n p i at_ hi fun w hw => byte_away hi (away w hw)

/-- A relocated field of code or constants holds its ABI value for as long as the program
runs. In other sections this is so unless the loader has a relocation for the field. -/
theorem field_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {f : Image.Field} (mem : f ∈ x.fields) (solid : f.rule.width ≠ 0)
    (own : (x.plan.atoms[f.atom]!).data.writes = true → v.sites[f.addr]? = none) (history : List Call) :
    f.rule.shows (peek f.rule.width (v.memory b l history) (l.bias+f.addr)) f.value = true ∧ f.rule.holds f.value = true := by
  have mem := Array.mem_toList_iff.mpr mem
  obtain ⟨fits,p,at_,shows_⟩ := h.fields f mem
  refine ⟨?_,fits⟩
  obtain ⟨lt,stored,low,high⟩ := h.inside f mem
  rw [peek_file usual r.layout at_ ?_ history]
  · rwa [← h.machine,View.number_usual usual] at shows_
  cases w : (x.plan.atoms[f.atom]!).data.writes with
  | false =>
    have := h.constant _ (section_constant lt stored w (by omega))
    intro w hw
    have := this w hw
    simp only at this
    omega
  | true =>
    apply h.quiet (f.addr,f.rule.width) _ (own w)
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨f,mem,by simp [w,solid]⟩)

private theorem denotes_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) {a : Nat} {k : Key} {n : Int}
    (means : x.denotes (v.word b a) k n) (history : List Call) (ready : View.Ready v l history a)
    (alone : v.sites[a]? = none → ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+8 ≤ w.1) :
    (peek 8 (v.memory b l history) (l.bias+a) : Int) = (address k+n) % 2^64 := by
  obtain ⟨w,hw,value⟩ := denotes_exact ok means
  rw [View.word_loaded usual r hw history ready alone]
  have := View.Word.eval_lt l.toChoice w
  rw [space_eight usual h] at value
  omega

/-- Each pointer in the inputs holds the run-time address of its symbol plus the addend,
whichever functions have been bound. -/
theorem pointer_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) {f : Image.Field}
    (mem : f ∈ x.fields) (whole : f.rule.pointer x.machine.word = true) (present : ¬x.absent f)
    (history : List Call) (ready : View.Ready v l history f.addr) :
    (peek 8 (v.memory b l history) (l.bias+f.addr) : Int) = (address (x.fieldKey f)+f.reloc.addend) % 2^64 := by
  have mem := Array.mem_toList_iff.mpr mem
  have wide : f.rule.width = 8 := by
    unfold Rule.pointer at whole
    simp only [Bool.and_eq_true,beq_iff_eq] at whole
    exact whole.1.2.trans (word_eight usual h)
  refine denotes_loaded usual h r ok ((h.words f mem whole).resolve_right fun a => present a.1) history ready fun none_ => ?_
  obtain ⟨lt,stored,low,high⟩ := h.inside f mem
  cases w : (x.plan.atoms[f.atom]!).data.writes with
  | false =>
    have := h.constant _ (section_constant lt stored w (by omega))
    intro w hw
    have := this w hw
    simp only at this
    omega
  | true => exact h.quiet (f.addr,8) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨f,mem,by simp [w,wide]⟩)) none_

private theorem slot_quiet (usual : v.Usual) (h : Facts x b v) {k : Key} {s : Slot} {n i : Nat} (mem : (s,k,n) ∈ x.plan.slots)
    (inside : i < if s = .address then 1 else (x.threadWords s k).length) (none_ : v.sites[x.word (n+i)]? = none) :
    ∀ w ∈ v.writes b, w.1+w.2 ≤ x.word (n+i) ∨ x.word (n+i)+8 ≤ w.1 := by
  have eight := word_eight usual h
  apply h.quiet (x.word (n+i),8) _ none_
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Array.mem_toList_iff.mpr mem,?_⟩)
  by_cases a : s = .address
  · simp only [a,ite_true] at inside
    have : i = 0 := by omega
    simp [a,this,eight]
  · simp only [a,ite_false] at inside
    simp only [beq_iff_eq,a,ite_false,List.mem_map,List.mem_range]
    exact ⟨i,inside,by rw [eight]⟩

/-- An address in the GOT is the run-time address of its symbol. -/
theorem slot_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) {k : Key} {n : Nat}
    (mem : (Slot.address,k,n) ∈ x.plan.slots) (history : List Call) (ready : View.Ready v l history (x.word n)) :
    peek 8 (v.memory b l history) (l.bias+x.word n) = address k % 2^64 := by
  have := denotes_loaded usual h r ok (h.slots _ (Array.mem_toList_iff.mpr mem) rfl) history ready
    (slot_quiet usual h (i := 0) mem (by simp))
  simp only at this
  omega

/-- After its first call, or at startup without lazy binding, the slot of a PLT entry holds
the address of the loader's choice of function. -/
theorem call_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) {k : Key} {n : Nat}
    (mem : (k,n) ∈ x.plan.calls.toList.zipIdx) (history : List Call) (ready : View.Ready v l history (x.jumpSlot n)) :
    peek 8 (v.memory b l history) (l.bias+x.jumpSlot n) = address k % 2^64 := by
  obtain ⟨dynamic,row,eq⟩ := h.jumps _ mem
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp row
  have near : x.plan.distant k = false := by
    have := View.whole_usual usual
    rw [h.machine] at this
    simp [Plan.distant,show x.plan.machine.distant = false from this]
  have value : v.word b (x.jumpSlot n) = some (.found i 0) := by simpa [Image.bound,near,Image.target,dynamic,hi] using eq
  have := ok.found k i dynamic hi
  rw [View.word_loaded usual r value history ready ?_,View.Word.eval,this,Nat.add_zero]
  intro none_
  simp only [View.word,none_,Option.map_eq_some_iff,reduceCtorEq,and_false,exists_false] at value

private theorem stub_byte (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {n : Nat} (inside : n < x.plan.calls.size+x.plan.resolvers.size)
    (history : List Call) {i : Nat} (lt : i < x.machine.stubSize) {y : UInt8}
    (code : (Plt.entry x.plt x.machine (x.stub n) (x.jumpSlot n) ((x.plan.calls[n]?).any x.plan.distant)).data[i]? = some y) :
    v.memory b l history (l.bias+x.stub n+i) = y.toNat := by
  obtain ⟨_,p,at_,same⟩ := h.stubs n (List.mem_range.mpr inside)
  have mem : (x.stub n,x.machine.stubSize) ∈ x.constant :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨n,List.mem_range.mpr inside,rfl⟩))
  rw [constant_loaded usual h r mem at_ history lt]
  apply bytes_get
  rw [← extract_get (Mapping.mapRange_sound at_).2 lt,same,code]

private theorem four_value {m : File} {a d : Nat} (small : d < 2^32) (at_ : ∀ j < 4, m (a+j) = ((Plt.four d)[j]!).toNat) :
    value (Store.read m a 4) = d := by
  have b0 := at_ 0 (by decide)
  have b1 := at_ 1 (by decide)
  have b2 := at_ 2 (by decide)
  have b3 := at_ 3 (by decide)
  simp only [Plt.four,List.getElem!_cons_zero,List.getElem!_cons_succ] at b0 b1 b2 b3
  simp only [Store.read,List.range,List.range.loop,List.map_cons,List.map_nil,value,b0,b1,b2,b3]
  simp only [Nat.toUInt8,UInt8.toNat_ofNat']
  omega

private theorem gap_small (t f : Nat) : Plt.gap t f < 2^32 := by unfold Plt.gap; omega

-- The stub, lazy entry and resolver all use signed PC-relative displacements.
private theorem jump_gap {bias a t d : Nat}
    (gap : Plt.gap t (a+1) = d)
    (near : -(2^32 : Int) ≤ 2*((t : Int)-(a+5)) ∧ 2*((t : Int)-(a+5)) < 2^32)
    (small : bias+t < 2^64) :
    Compare.jumpTarget (bias+a) d = bias+t := by
  unfold Plt.gap at gap
  unfold Compare.jumpTarget
  split <;> omega

/-- Running a PLT entry on x86-64 leads to the address in its slot, with registers and
memory unchanged. -/
theorem stub_goes (h : Facts x b v) (r : v.Read b) (machine : x.machine = .x86) {n : Nat}
    (inside : n < x.plan.calls.size+x.plan.resolvers.size) (history : List Call)
    (small : l.bias+x.jumpSlot n < 2^64) :
    let memory := v.memory b l history
    Compare.Goes memory (l.bias+x.stub n) (peek 8 memory (l.bias+x.jumpSlot n)) := by
  intro memory
  have usual := usual_x86 h machine
  have size : x.machine.stubSize = 16 := by rw [machine]; rfl
  have at_ := fun {i : Nat} (lt : i < 16) {y : UInt8} code => stub_byte (l := l) usual h r inside history (i := i) (size.symm ▸ lt) (y := y) code
  rw [machine] at at_
  have near := (h.stubs n (List.mem_range.mpr inside)).1 machine
  simp only [CoreLink.Patch.Fit.within,decide_eq_true_eq] at near
  generalize eq : (((x.jumpSlot n : Int) - ((x.stub n+6 : Nat)+4)) % 2^32).toNat = d
  simp only [Plt.entry_x86 _ _ _ _ eq] at at_
  refine .land (fun i hi => ?_) ?_
  · have hi := List.mem_range.mp hi
    match i, hi with
    | 0, _ => exact at_ (i := 0) (by decide) rfl
    | 1, _ => exact at_ (i := 1) (by decide) rfl
    | 2, _ => exact at_ (i := 2) (by decide) rfl
    | 3, _ => exact at_ (i := 3) (by decide) rfl
  refine .through (at_ (i := 4) (by decide) rfl) (at_ (i := 5) (by decide) rfl) ?_
  have disp : value (Store.read memory (l.bias+x.stub n+4+2) 4) = d := by
    refine four_value (show d < 2^32 from eq ▸ gap_small (x.jumpSlot n) (x.stub n+6)) fun j hj => ?_
    rw [Nat.add_assoc (l.bias+x.stub n) 6 j]
    match j, hj with
    | 0, _ => exact at_ (i := 6) (by decide) rfl
    | 1, _ => exact at_ (i := 7) (by decide) rfl
    | 2, _ => exact at_ (i := 8) (by decide) rfl
    | 3, _ => exact at_ (i := 9) (by decide) rfl
  rw [disp]
  have target : Compare.jumpTarget (l.bias+x.stub n+4+1) d = l.bias+x.jumpSlot n := by
    exact jump_gap (bias := l.bias) (a := x.stub n+5) eq (by omega) small
  rw [target]
  exact .stay _

/-- A call through the PLT continues in the loader's choice of function. -/
theorem call_goes (h : Facts x b v) (r : v.Read b) (ok : Bound x l.toChoice address) (machine : x.machine = .x86)
    {k : Key} {n : Nat} (mem : (k,n) ∈ x.plan.calls.toList.zipIdx) (history : List Call)
    (ready : View.Ready v l history (x.jumpSlot n)) (small : l.bias+x.jumpSlot n < 2^64) :
    Compare.Goes (v.memory b l history) (l.bias+x.stub n) (address k % 2^64) := by
  have usual := usual_x86 h machine
  have lt := List.snd_lt_of_mem_zipIdx mem
  have := stub_goes (l := l) h r machine (n := n) (by simp at lt; omega) history small
  simp only [call_loaded usual h r ok mem history ready] at this
  exact this

/-! ## The first call of a function -/

/-- Running code from an address with a stack, by way of instructions that change no
register. Pushes go to the stack, given as a list. -/
inductive Enters (memory : Nat → Nat) : Nat → List Nat → Nat → List Nat → Prop where
  | goes {a c st} : Compare.Goes memory a c → Enters memory a st c st
  /-- `push` of a number below 2^31. -/
  | number {a c st out} : memory a = 0x68 → value (Store.read memory (a+1) 4) < 2^31 →
      Enters memory (a+5) (value (Store.read memory (a+1) 4)::st) c out → Enters memory a st c out
  /-- `push` of a word in memory, whose displacement counts from the end of the instruction. -/
  | word {a c st out} : memory a = 0xff → memory (a+1) = 0x35 →
      Enters memory (a+6) (value (Store.read memory (Compare.jumpTarget (a+1) (value (Store.read memory (a+2) 4))) 8)::st) c out →
      Enters memory a st c out
  | trans {a d c st mid out} : Enters memory a st d mid → Enters memory d mid c out → Enters memory a st c out

private theorem lazy_byte (usual : v.Usual) (h : Facts x b v) (r : v.Read b) (late : x.machine.eager = false) (some_ : x.plan.calls.isEmpty = false) (history : List Call)
    {i : Nat} (lt : i < x.machine.lazySize x.plan.calls.size) {y : UInt8}
    (code : (Plt.lazy x.plt x.machine).data[i]? = some y) :
    v.memory b l history (l.bias+x.plt.start+i) = y.toNat := by
  obtain ⟨⟨p,at_,same⟩,_⟩ := h.resolver late some_
  have mem : (x.plt.start,x.machine.lazySize x.plan.calls.size) ∈ x.constant :=
    List.mem_append_right _ (by simp [some_])
  rw [constant_loaded usual h r mem at_ history lt]
  apply bytes_get
  rw [← extract_get (Mapping.mapRange_sound at_).2 lt,same,code]

/-- Before a function is bound, its PLT entry leads to the code of the loader named by the
third word of the GOT, with the number of the entry and the second word on the stack. -/
theorem first_call (h : Facts x b v) (r : v.Read b) (machine : x.machine = .x86) {k : Key} {n : Nat}
    (mem : (k,n) ∈ x.plan.calls.toList.zipIdx) (history : List Call) (stack : List Nat)
    (cold : peek 8 (v.memory b l history) (l.bias+x.jumpSlot n) = l.bias+Plt.unbound x.plt x.machine n)
    (small : l.bias+x.jumpSlot n < 2^64) (low : l.bias+x.plt.start+16*(x.plan.calls.size+1) < 2^64)
    (table : l.bias+x.plt.slots+24 < 2^64) :
    let memory := v.memory b l history
    Enters memory (l.bias+x.stub n) stack (peek 8 memory (l.bias+x.plt.slots+16))
      (peek 8 memory (l.bias+x.plt.slots+8)::n::stack) := by
  intro memory
  have usual := usual_x86 h machine
  have lt : n < x.plan.calls.size := by have := List.snd_lt_of_mem_zipIdx mem; simpa using this
  have some_ : x.plan.calls.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff]; intro e; simp [e] at lt
  obtain ⟨near,one,two⟩ := h.reach machine some_
  simp only [CoreLink.Patch.Fit.within,decide_eq_true_eq] at one two
  have size : x.machine.lazySize x.plan.calls.size = 16*(x.plan.calls.size+1) := by rw [machine]; rfl
  have at_ := fun {i : Nat} (lt : i < 16*(x.plan.calls.size+1)) {y : UInt8} code =>
    lazy_byte (l := l) usual h r (by rw [machine]; rfl) some_ history (i := i) (size.symm ▸ lt) (y := y) code
  rw [machine] at at_ cold
  simp only [Plt.unbound] at cold
  have entry := fun {j : Nat} (small : j < 16) {y : UInt8} code =>
    at_ (i := 16*(n+1)+j) (by omega) (y := y) ((Plt.lazy_x86 x.plt (i := n) (by simpa [Image.plt] using lt) small).trans code)
  have head := fun {j : Nat} (small : j < 16) {y : UInt8} code =>
    at_ (i := j) (by omega) (y := y) ((Plt.lazy_x86_start x.plt small).trans code)
  generalize back : Plt.gap x.plt.start (x.plt.start+16*(n+1)+10) = d at entry
  generalize first : Plt.gap (x.plt.slots+8) (x.plt.start+2) = d1 at head
  generalize second : Plt.gap (x.plt.slots+16) (x.plt.start+8) = d2 at head
  have dl : d < 2^32 := back ▸ gap_small _ _
  have d1l : d1 < 2^32 := first ▸ gap_small _ _
  have d2l : d2 < 2^32 := second ▸ gap_small _ _
  simp only [← Nat.add_assoc (l.bias+x.plt.start) (16*(n+1))] at entry
  have start := stub_goes (l := l) h r machine (n := n) (by omega) history small
  simp only at start
  rw [cold,← Nat.add_assoc l.bias x.plt.start] at start
  refine .trans (.goes start) (.trans (.goes (.land (fun i hi => ?_) (.stay _))) ?_)
  · match i, List.mem_range.mp hi with
    | 0, _ => exact entry (j := 0) (by decide) rfl
    | 1, _ => exact entry (j := 1) (by decide) rfl
    | 2, _ => exact entry (j := 2) (by decide) rfl
    | 3, _ => exact entry (j := 3) (by decide) rfl
  have number : value (Store.read memory (l.bias+x.plt.start+16*(n+1)+4+1) 4) = n := by
    refine four_value (by omega) fun j hj => ?_
    rw [Nat.add_assoc (l.bias+x.plt.start+16*(n+1)) 5 j]
    match j, hj with
    | 0, _ => exact entry (j := 5) (by decide) rfl
    | 1, _ => exact entry (j := 6) (by decide) rfl
    | 2, _ => exact entry (j := 7) (by decide) rfl
    | 3, _ => exact entry (j := 8) (by decide) rfl
  refine .number (entry (j := 4) (by decide) rfl) (by rw [number]; omega) ?_
  rw [number]
  have leap : value (Store.read memory (l.bias+x.plt.start+16*(n+1)+4+5+1) 4) = d := by
    refine four_value dl fun j hj => ?_
    rw [Nat.add_assoc (l.bias+x.plt.start+16*(n+1)) 10 j]
    match j, hj with
    | 0, _ => exact entry (j := 10) (by decide) rfl
    | 1, _ => exact entry (j := 11) (by decide) rfl
    | 2, _ => exact entry (j := 12) (by decide) rfl
    | 3, _ => exact entry (j := 13) (by decide) rfl
  refine .trans (.goes (.jump (entry (j := 9) (by decide) rfl) (.stay _))) ?_
  rw [leap]
  have to : Compare.jumpTarget (l.bias+x.plt.start+16*(n+1)+4+5) d = l.bias+x.plt.start := by
    rw [Nat.add_assoc l.bias x.plt.start (16*(n+1))]
    exact jump_gap (bias := l.bias) (a := x.plt.start+16*(n+1)+9) (t := x.plt.start) back (by omega) (by omega)
  rw [to]
  have disp : value (Store.read memory (l.bias+x.plt.start+2) 4) = d1 := by
    refine four_value d1l fun j hj => ?_
    rw [Nat.add_assoc]
    match j, hj with
    | 0, _ => exact head (j := 2) (by decide) rfl
    | 1, _ => exact head (j := 3) (by decide) rfl
    | 2, _ => exact head (j := 4) (by decide) rfl
    | 3, _ => exact head (j := 5) (by decide) rfl
  refine .word (head (j := 0) (by decide) rfl) (head (j := 1) (by decide) rfl) ?_
  rw [disp]
  have link : Compare.jumpTarget (l.bias+x.plt.start+1) d1 = l.bias+x.plt.slots+8 := by
    exact jump_gap (bias := l.bias) (a := x.plt.start+1) (t := x.plt.slots+8) first (by omega) (by omega)
  rw [link]
  have disp : value (Store.read memory (l.bias+x.plt.start+6+2) 4) = d2 := by
    refine four_value d2l fun j hj => ?_
    rw [Nat.add_assoc (l.bias+x.plt.start) 8 j]
    match j, hj with
    | 0, _ => exact head (j := 8) (by decide) rfl
    | 1, _ => exact head (j := 9) (by decide) rfl
    | 2, _ => exact head (j := 10) (by decide) rfl
    | 3, _ => exact head (j := 11) (by decide) rfl
  refine .goes (.through (head (j := 6) (by decide) rfl) (head (j := 7) (by decide) rfl) ?_)
  rw [disp]
  have loader : Compare.jumpTarget (l.bias+x.plt.start+6+1) d2 = l.bias+x.plt.slots+16 := by
    exact jump_gap (bias := l.bias) (a := x.plt.start+7) (t := x.plt.slots+16) second (by omega) (by omega)
  rw [loader]
  exact .stay _

/-! ## Binding at the first call -/

private theorem queue_same {m : File} {cs : List Runtime.Cell} {src : File} {h k : List Call} {p : Nat}
    (same : ∀ c ∈ cs, c.site ≤ p → p < c.site+c.size → Runtime.content src h c = Runtime.content src k c) :
    queue m (cs.map (Runtime.write src h)) p = queue m (cs.map (Runtime.write src k)) p := by
  suffices ∀ (f g : File), f p = g p → queue f (cs.map (Runtime.write src h)) p = queue g (cs.map (Runtime.write src k)) p from
    this m m rfl
  induction cs with
  | nil => exact fun _ _ eq => eq
  | cons c cs ih =>
    intro f g eq
    simp only [List.map_cons,queue_cons]
    apply ih fun d hd => same d (List.mem_cons_of_mem _ hd)
    by_cases inside : c.site ≤ p ∧ p < c.site+c.size
    · have := same c List.mem_cons_self inside.1 inside.2
      rw [changed _ _ _ (by simpa [Runtime.write] using inside),changed _ _ _ (by simpa [Runtime.write] using inside)]
      simp only [Runtime.write,this]
    · rw [unchanged _ _ _ (by simp only [Runtime.write,Runtime.content_size]; omega),
        unchanged _ _ _ (by simp only [Runtime.write,Runtime.content_size]; omega)]
      exact eq

/-- Calls change nothing but the slots of functions that are bound late. In particular
the memory that the loader protects after startup never changes again. -/
theorem View.settled (usual : v.Usual) (history : List Call) {p : Nat}
    (away : ∀ e ∈ v.entries, v.machine.request e.code = some .jump → v.eager = true ∨ p < e.site ∨ e.site+8 ≤ p) :
    v.memory b l history (l.bias+p) = v.memory b l [] (l.bias+p) := by
  apply queue_same
  intro c hc low high
  rcases List.mem_append.mp (List.mem_filter.mp hc).1 with hc | hc
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    rw [View.cell_size usual] at high
    simp only [View.cell] at low high
    unfold Runtime.content View.cell View.action
    cases r : v.machine.request e.code with
    | none => rfl
    | some r' =>
      cases r' <;> try rfl
      rcases away e he r with now | out
      · simp only [now,ite_true]
        cases Runtime.first (l.bias+e.site) history <;> simp [Ifunc.Plan.value,Runtime.first]
      · simp only [View.written,r,Machine.written,View.written_eight usual] at high
        omega
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
    rfl

/-- The loader protects the RELRO range after startup, and nothing would change it later. -/
theorem relro_stable (usual : v.Usual) (h : Facts x b v) {s : Mapping.Segment} (mem : s ∈ v.segments) (kind : s.kind = 0x6474e552)
    (history : List Call) {p : Nat} (low : s.vaddr ≤ p) (high : p < s.vaddr+s.memsz) :
    v.memory b l history (l.bias+p) = v.memory b l [] (l.bias+p) :=
  View.settled usual history fun e he jump => by
    have := h.sealed s mem kind e he jump
    rw [View.written_eight usual] at this
    rcases this with now | out | out
    · exact .inl now
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega))

/-! ## Thread-local storage -/

/-- The pair in the GOT is the module and offset of the variable, for `__tls_get_addr`. -/
theorem general_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {module block thread : Key → Nat}
    (ok : Threaded x l.toChoice module block thread) {k : Key} {n : Nat}
    (mem : (Slot.general,k,n) ∈ x.plan.slots) (history : List Call)
    (one : View.Ready v l history (x.word n)) (two : View.Ready v l history (x.word (n+1))) :
    peek 8 (v.memory b l history) (l.bias+x.word n) = module k % 2^64 ∧
      peek 8 (v.memory b l history) (l.bias+x.word (n+1)) = block k % 2^64 := by
  obtain ⟨m,o,hm,ho,em,eo⟩ := general_exact h ok mem
  have size : (x.threadWords .general k).length = 2 := by
    cases d : x.plan.dynamic k <;> simp [Image.threadWords,d]
  rw [View.word_loaded usual r hm history one (slot_quiet usual h (i := 0) mem (by simp [size])),
    View.word_loaded usual r ho history two (slot_quiet usual h (i := 1) mem (by simp [size]))]
  have := View.Word.eval_lt l.toChoice m
  have := View.Word.eval_lt l.toChoice o
  rw [space_eight usual h] at em eo
  constructor <;> omega

/-- An initial-exec entry holds the distance of the variable from the thread pointer. -/
theorem thread_loaded (usual : v.Usual) (h : Facts x b v) (r : v.Read b) {module block thread : Key → Nat}
    (ok : Threaded x l.toChoice module block thread) {k : Key} {n : Nat}
    (mem : (Slot.threadOffset,k,n) ∈ x.plan.slots) (history : List Call) (ready : View.Ready v l history (x.word n)) :
    peek 8 (v.memory b l history) (l.bias+x.word n) = thread k % 2^64 := by
  obtain ⟨w,hw,value⟩ := thread_exact h ok mem
  rw [View.word_loaded usual r hw history ready (slot_quiet usual h (i := 0) mem (by simp [Image.threadWords]))]
  have := View.Word.eval_lt l.toChoice w
  rw [space_eight usual h] at value
  omega

/-! ## Files of other linkers -/

namespace Compare

/-- What a reference through a word finds at run time: the definition that the loader chose
for this name and version. -/
def Reference.target {x : Image} {v : View} {b : ByteArray} (l : View.Loader) (r : Reference x v b) : Nat → Nat :=
  match r.use with
  | .address => fun row => (l.find row+(r.addend % 2^64).toNat) % 2^64
  | .module => fun row => l.module row % 2^64
  | .block => fun row => (l.block row+(r.addend % 2^64).toNat) % 2^64
  | .thread => fun row => (l.thread row+(r.addend % 2^64).toNat) % 2^64
  | .descriptor => fun _ => 0

/-- The word of each reference has this value in memory. -/
theorem Reference.loaded {b : ByteArray} {v : View} (usual : v.Usual) (f : Reference x v b) (r : v.Read b) (word : f.use ≠ .descriptor)
    (history : List Call) (ready : View.Ready v l history f.site) :
    ∃ row s, rowAt v b f.use f.addend f.site = some row ∧ v.symbol b row = some s ∧ s.name = (x.wantedSymbol f.key).name ∧ s.version = (x.wantedSymbol f.key).version ∧
      peek 8 (v.memory b l history) (l.bias+f.site) = f.target l row := by
  obtain ⟨row,hrow,s,hs,name,version⟩ := f.bound
  refine ⟨row,s,hrow,hs,name,version,?_⟩
  simp only [rowAt,word,ite_false,Option.mem_def,Option.bind_eq_some_iff] at hrow
  obtain ⟨w,hw,use⟩ := hrow
  rw [View.word_loaded usual r hw history ready]
  · unfold Reference.target
    cases u : f.use <;> cases w <;> simp_all [Use.row,View.Word.eval]
  · intro none_
    simp only [View.word,none_,Option.map_eq_some_iff] at hw
    obtain ⟨_,_,rfl⟩ := hw
    cases u : f.use <;> simp [u,Use.row] at use

/-- Two files that compare equal to one plan have the same value in memory for each
reference. Each has its own load address, layout and sequence of first calls. -/
theorem same_memory {a b : ByteArray} {w v : View} {k l : View.Loader} (i : Reference x w a) (j : Reference x v b)
    (usual : w.Usual) (usual' : v.Usual) (one : w.Read a) (two : v.Read b) (key : i.key = j.key) (use : i.use = j.use) (addend : i.addend = j.addend)
    (word : j.use ≠ .descriptor) (agree : Agree w v a b k.toChoice l.toChoice) (before after : List Call)
    (left : View.Ready w k before i.site) (right : View.Ready v l after j.site) :
    peek 8 (w.memory a k before) (k.bias+i.site) = peek 8 (v.memory b l after) (l.bias+j.site) := by
  obtain ⟨m,s,_,hs,ns,vs,p⟩ := i.loaded usual one (use ▸ word) before left
  obtain ⟨n,t,_,ht,nt,vt,q⟩ := j.loaded usual' two word after right
  rw [key] at ns vs
  have same := agree m n s t hs ht (ns.trans nt.symm) (vs.trans vt.symm)
  rw [p,q]
  unfold Reference.target
  rw [use,addend]
  cases j.use <;> simp [same]

/-- Each comparison is about a file that `read` accepts. -/
theorem Agreement.reads {b : ByteArray} {f : Option Folding} (a : Agreement x b f) : a.view.Read b :=
  (View.read_sound a.read).1

/-- The bytes of a compared section are those of the inputs in memory, except near
relocations, after any calls. -/
theorem Agreement.section_loaded {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (usual : a.view.Usual)
    {s : Contents x a.view b} (solid : (origin x s.atom).zero = false) {q : Nat} (inside : q < (origin x s.atom).size)
    (away : touched s.loose q = false) (history : List Call) :
    a.view.memory b l history (l.bias+s.base+q) = bytes (origin x s.atom).data q :=
  loaded_byte s (View.memory_loads usual a.reads.layout history) solid inside away

end Compare

end SystemLink
