import WasmLinkMeaningMemory

/-! Decide `Preserves` for given numbers. `check_sound` says that a module
which passes does preserve its inputs. -/
namespace WasmLink.Meaning
open CoreLink

def checkAll (test : α → Result Unit) : List α → Result Unit
  | [] => .ok ()
  | a :: rest => test a >>= fun _ => checkAll test rest

theorem checkAll_sound {test : α → Result Unit} {l : List α} (h : checkAll test l = .ok ()) :
    ∀ a ∈ l, test a = .ok () := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨_, hb, hr⟩ := bind_ok.mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact ih hr a ha

theorem require_iff {p : Prop} {_ : Decidable p} {reason u} (h : require (decide p) reason = .ok u) : p := by
  simpa using require_ok.mp h

theorem mem_place {im : Image} {t n} (h : im.at t = some n) : (t, n) ∈ im.place.toList :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h

def checkGlobal (out : Module) (n value : Nat) (mutable : Bool) : Result Unit := do
  let g ← must (defined? out isGlobal out.globals n) s!"no global {n}"
  require (g.type = ⟨pointerType out, mutable⟩ ∧ constant? g.init = some value) s!"global {n} does not start at {value}"

theorem checkGlobal_sound {out n value mutable} (h : checkGlobal out n value mutable = .ok ()) :
    StartsAt out n value mutable := by
  obtain ⟨g, hg, h⟩ := bind_ok.mp h
  exact ⟨g, must_ok hg, require_iff h⟩

def checkAddress (out : Module) (s : Startup) (n : Nat) (a : Address) : Result Unit := do
  require (s.global? out n = some a) s!"global {n} holds {repr (s.global? out n)} instead of {repr a}"
  let g ← must (defined? out isGlobal out.globals n) s!"no global {n}"
  require (g.type.type = pointerType out) s!"global {n} is not as wide as an address"

theorem checkAddress_sound {out n a} (h : checkAddress out (startup out) n a = .ok ()) :
    HoldsAddress out n a := by
  obtain ⟨_, ha, h⟩ := bind_ok.mp h
  obtain ⟨g, hg, h⟩ := bind_ok.mp h
  exact ⟨require_iff ha, g, must_ok hg, require_iff h⟩

def checkChanges (out : Module) (n : Nat) : Result Unit := do
  let g ← must (defined? out isGlobal out.globals n) s!"no global {n}"
  require (g.type = ⟨pointerType out, true⟩) s!"global {n} has the wrong type"

theorem checkChanges_sound {out n} (h : checkChanges out n = .ok ()) : Changes out n := by
  obtain ⟨g, hg, h⟩ := bind_ok.mp h
  exact ⟨g, must_ok hg, require_iff h⟩

def checkTrap (out : Module) (n : Nat) (type : FuncType) : Result Unit := do
  let (found, body) ← must (functionAt out n) s!"no function {n}"
  require (found = type) s!"function {n} should trap but has the wrong type"
  require (ops? body = some [.unreachable]) s!"function {n} should trap"

theorem checkTrap_sound {out n type} (h : checkTrap out n type = .ok ()) : Traps out n type := by
  obtain ⟨⟨found, body⟩, hb, h⟩ := bind_ok.mp h
  obtain ⟨_, hf, h⟩ := bind_ok.mp h
  have hf : found = type := require_iff hf
  exact ⟨body, hf ▸ must_ok hb, require_iff h⟩

/-! ## Contents -/

/-- `s` is `preparation out im`, which the caller works out once. -/
def Claim.check (out : Module) (s : Preparation) (im : Image) (bits value : Nat) : Claim → Result Unit
  | .thing t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    require ((value : Int) = ((n : Int)+offset) % 2^bits)
      s!"holds {value} instead of {n}+{offset}, for {repr t}"
  | .number n => require ((value : Int) = n % 2^bits) s!"holds {value} instead of {n}"
  | .storable here n => match s.storedAt? out im here with
    | some a => require (a = (bits/8, .from (addressBits out) .fixed n)) s!"the relocator stores {repr a} at {here} instead of {n}"
    | none => require ((value : Int) = n % 2^bits) s!"holds {value} instead of {n}"
  | .type t => require (typeAt out value = some t) s!"type {value} is not {repr t}"
  | .pointer t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    checkGlobal out value (n+offset) false
  | .fixedPointer n => checkAddress out s.toStartup value ⟨.fixed, n⟩
  | .loaded t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    checkAddress out s.toStartup value (addressOf out t n offset)
  | .stored here t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    require (s.storedAt? out im here = some (bits/8, addressOf out t n offset))
      s!"the relocator stores {repr (s.storedAt? out im here)} at {here} instead of {repr (addressOf out t n offset)}, for {repr t}"
  | .threadPointer t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    require (im.threadBase ≤ n+offset) "outside the thread-local block"
    checkChanges out value
    let new := (im.at (.made threadName)).isSome
    require (firstValue? out value = some ⟨homeBase out, n+offset⟩ ∨ (dylink? out).isSome = true ∧ new = true)
      s!"global {value} is {repr (firstValue? out value)} instead of {n+offset}"
    require (new = true → s.thread.bind (·.sets.lookup value) = some ⟨.argument, n+offset-im.threadBase⟩)
      s!"new threads do not set global {value}"
  | .threadOffset t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    require (im.threadBase ≤ n+offset) "outside the thread-local block"
    checkGlobal out value (n+offset-im.threadBase) false
  | .trap t => checkTrap out value t
  | .trapAddress t base weak => if weak = true ∧ (value : Int) = -(base : Int) % 2^bits then .ok () else do
    require (0 < value+base) "null address"
    let i ← must (entryAt out im.table (value+base)) s!"table entry {value+base} is empty"
    checkTrap out i t

theorem Claim.check_sound {out im bits value} {c : Claim} (h : c.check out (preparation out im) im bits value = .ok ()) :
    c.Holds out im bits value := by
  cases c with
  | thing t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, require_iff h⟩
  | number n => exact require_iff h
  | type t => exact require_iff h
  | storable here n =>
    simp only [Claim.check] at h
    simp only [Claim.Holds, storedAt?]
    split at h <;> rename_i found <;> simp only [found] <;> exact require_iff h
  | pointer t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, checkGlobal_sound h⟩
  | fixedPointer n => exact checkAddress_sound h
  | loaded t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, checkAddress_sound h⟩
  | stored here t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, require_iff h⟩
  | threadPointer t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    obtain ⟨_, hb, h⟩ := bind_ok.mp h
    obtain ⟨_, hv, h⟩ := bind_ok.mp h
    obtain ⟨_, hf, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, require_iff hb, checkChanges_sound hv, require_iff hf, require_iff h⟩
  | threadOffset t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    obtain ⟨_, hb, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, require_iff hb, checkGlobal_sound h⟩
  | trap t => exact checkTrap_sound h
  | trapAddress t base weak =>
    simp only [Claim.check] at h
    split at h
    · next null => exact .inl null
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_ok.mp h
    exact .inr ⟨i, require_iff h1, must_ok hi, checkTrap_sound h⟩

def Claim.checkExact (im : Image) (value : Nat) : Claim → Result Unit
  | .thing t offset => do
    let n ← must (im.at t) s!"{repr t} has no number"
    require ((value : Int) = n+offset) s!"holds {value}, as {n}+{offset} is no unsigned address"
  | .number n => require ((value : Int) = n) s!"holds {value}, as {n} is no unsigned address"
  | _ => .ok ()

theorem Claim.checkExact_sound {im value} {c : Claim} (h : c.checkExact im value = .ok ()) : c.Exact im value := by
  cases c with
  | thing t offset =>
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    exact ⟨n, must_ok hn, require_iff h⟩
  | number n => exact require_iff h
  | _ => trivial

def Link.checkField (l : Link) (out : Module) (s : Preparation) (im : Image) (f : Nat) (here : Option Nat) (p : Fixup × Nat) : Result Unit :=
  label s!"field at {p.1.offset}" do
    let (format, role) ← must (field? p.1.kind) "unknown relocation"
    let c ← l.claim im f here p.1
    c.check out s im format.bits p.2
    if format.encoding = .uleb ∧ role = .address then c.checkExact im p.2 else .ok ()

def Link.checkContents (l : Link) (out : Module) (s : Preparation) (im : Image) (code : Bool) (f here : Nat)
    (input : Bytes) (fixups : List Fixup) (output : Bytes) : Result Unit := do
  let values ← same code 0 input fixups output
  checkAll (l.checkField out s im f (if code then none else some here)) values

theorem label_ok {path : String} {r : Result α} {a} (h : label path r = .ok a) : r = .ok a := by
  cases r with
  | error e => cases h
  | ok b => exact h

theorem Link.checkContents_sound {l : Link} {out im code f here input fixups output}
    (h : l.checkContents out (preparation out im) im code f here input fixups output = .ok ()) :
    l.Contents out im code f here input fixups output := by
  obtain ⟨values, hv, h⟩ := bind_ok.mp h
  refine ⟨values, same_sound hv, fun p hp => ?_⟩
  obtain ⟨⟨format, role⟩, hf, h⟩ := bind_ok.mp (label_ok (checkAll_sound h p hp))
  obtain ⟨c, hc, h⟩ := bind_ok.mp h
  obtain ⟨⟨⟩, held, h⟩ := bind_ok.mp h
  refine ⟨c, format, role, must_ok hf, hc, Claim.check_sound held, fun unsigned address => ?_⟩
  rw [ite_eq_left ⟨unsigned, address⟩] at h
  exact Claim.checkExact_sound h

/-! ## Placed things -/

/-- The memory of read-only data. -/
def Link.readOnlySpans (l : Link) (im : Image) : List Span :=
  im.place.toList.filterMap fun (t, n) => if l.readOnly t then l.span? t n else none

theorem Link.mem_readOnlySpans {l : Link} {im : Image} {t a x} (h : im.at t = some a)
    (hr : l.readOnly t = true) (hs : l.span? t a = some x) : x ∈ l.readOnlySpans im :=
  List.mem_filterMap.mpr ⟨(t, a), mem_place h, by simp [hr, hs]⟩

/-- The memory of everything placed. -/
def Link.spans (l : Link) (im : Image) : List Span :=
  im.place.toList.filterMap fun (t, n) => l.span? t n

theorem Link.mem_spans {l : Link} {im : Image} {t a x} (h : im.at t = some a) (hs : l.span? t a = some x) :
    x ∈ l.spans im :=
  List.mem_filterMap.mpr ⟨(t, a), mem_place h, hs⟩

def Link.checkWalk (l : Link) (im : Image) : Nat → List (Nat × Nat) → Nat → Result Unit
  | a, [], b => require (a = b) s!"ends at {a} instead of {b}"
  | a, (f, s) :: rest, b => do
    let (info, bytes, _) ← must (l.segment? f s) "missing segment"
    let n ← must (im.at (.data f s 0)) s!"segment {s} of file {f} has no address"
    require (n = (a+2^info.align-1)/2^info.align*2^info.align) s!"a gap at {n} after {a}"
    l.checkWalk im (n+bytes.size) rest b

theorem Link.checkWalk_sound {l : Link} {im a segments b}
    (h : l.checkWalk im a segments b = .ok ()) : Walk l im a segments b := by
  induction segments generalizing a with
  | nil =>
    have : a = b := require_iff h
    exact this ▸ .done
  | cons p rest ih =>
    obtain ⟨f, s⟩ := p
    obtain ⟨⟨info, bytes, fixups⟩, hs, h⟩ := bind_ok.mp h
    obtain ⟨n, hn, h⟩ := bind_ok.mp h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    exact .next (must_ok hs) (must_ok hn) (require_iff ha) (ih h)

def Link.checkBounds (l : Link) (im : Image) (name : String) (a b : Nat) : Result Unit := do
  require ((l.section_ name).all fun p => !l.retains im.live p || im.places p) s!"a segment of {name} is missing"
  l.checkWalk im a ((l.section_ name).filter im.places) b

theorem Link.checkBounds_sound {l : Link} {im name a b}
    (h : l.checkBounds im name a b = .ok ()) : l.Bounds im name a b := by
  obtain ⟨_, hr, h⟩ := bind_ok.mp h
  refine ⟨fun p hp hk => ?_, Link.checkWalk_sound h⟩
  have := List.all_eq_true.mp (require_ok.mp hr) p hp
  simpa [hk] using this

/-- The addresses that code stores to for the fields of a thing at `n`. -/
def Link.storedBy (l : Link) (im : Image) (t : Thing) (n : Nat) : List Nat :=
  match t with
  | .data f s _ => match l.segment? f s with
    | some (_, _, fixups) => fixups.filterMap fun fx => match l.claim im f (some n) fx with
      | .ok c => c.at?
      | _ => none
    | none => []
  | _ => []

/-- Addresses that code stores to, for all data that `only` picks. -/
def Link.storedAt (l : Link) (im : Image) (only : Thing → Bool := fun _ => true) : List Nat :=
  im.place.toList.flatMap fun (t, n) => if only t then l.storedBy im t n else []

theorem Link.storedAt_sound {l : Link} {im a only} (h : a ∈ l.storedAt im only) : l.StoredIn im a := by
  obtain ⟨⟨t, n⟩, hm, h⟩ := List.mem_flatMap.mp h
  have hn : im.at t = some n := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm
  dsimp only at h
  split at h
  case isFalse => cases h
  cases t <;> try contradiction
  rename_i f s p _
  dsimp only [Link.storedBy] at h
  split at h
  · rename_i info bytes fixups hs
    obtain ⟨fx, hx, h⟩ := List.mem_filterMap.mp h
    split at h
    · rename_i c hc
      exact ⟨f, s, p, n, info, bytes, fixups, fx, c, hn, hs, hx, hc, h⟩
    · cases h
  · cases h

/-- `memory` is `startMemory out`. -/
def Link.checkSetup (l : Link) (out : Module) (memory : ByteArray) (im : Image) (n : Nat) : Result Unit := do
  let e ← must (setup? out im n) "unexpected code"
  require (im.threadSize = 0 ∨ (im.at (.made "__tls_base")).any fun g => e.sets.lookup g == some ⟨.argument, 0⟩)
    "does not set __tls_base"
  let known := if e.fields.isEmpty then [] else l.storedAt im l.threadLocal
  require (e.fields.all fun f => known.contains (im.threadBase+f.1.offset)) "stores more than addresses"
  require (im.threadBase+im.threadSize ≤ memorySize out) "the block is outside memory"
  require ((List.range im.threadSize).all fun i => e.byte? i == some (readByte memory (im.threadBase+i)))
    "copies the wrong thread-locals"

theorem Link.checkSetup_sound {l : Link} {out im n} (h : l.checkSetup out (startMemory out) im n = .ok ()) : l.SetsUp out im n := by
  obtain ⟨e, he, h⟩ := bind_ok.mp h
  obtain ⟨_, hb, h⟩ := bind_ok.mp h
  obtain ⟨_, hf, h⟩ := bind_ok.mp h
  obtain ⟨_, hs, h⟩ := bind_ok.mp h
  have hs : im.threadBase+im.threadSize ≤ memorySize out := require_iff hs
  refine ⟨e, must_ok he, fun pos => ?_, fun f mem => ?_, fun i hi => ?_⟩
  · rcases require_iff hb with hb | hb
    · omega
    · obtain ⟨g, hg, hb⟩ := (Option.any_eq_true _ _).mp hb
      exact ⟨g, hg, by simpa using hb⟩
  · have hf := List.contains_iff_mem.mp (List.all_eq_true.mp (require_ok.mp hf) f mem)
    split at hf
    · cases hf
    · exact Link.storedAt_sound hf
  · have := List.all_eq_true.mp (require_ok.mp h) i (List.mem_range.mpr hi)
    rw [startMemory_read (by omega)] at this
    simpa using this

def checkLeads (out : Module) (n m : Nat) : Result Unit := do
  if n = m then .ok () else
    let (_, body) ← must (functionAt out n) s!"no function {n}"
    let code ← must (ops? body) "unexpected code"
    require (.call m ∈ code) s!"function {n} does not call {m}"

theorem checkLeads_sound {out n m} (h : checkLeads out n m = .ok ()) : Leads out n m := by
  unfold checkLeads at h
  split at h
  · next e => exact .inl e
  · obtain ⟨⟨type, body⟩, hb, h⟩ := bind_ok.mp h
    obtain ⟨code, hc, h⟩ := bind_ok.mp h
    exact .inr ⟨type, body, code, must_ok hb, must_ok hc, require_iff h⟩

def Op.callee? : Op → Option Nat
  | .call n => some n
  | _ => none

def Link.checkMade (l : Link) (out : Module) (memory : ByteArray) (im : Image) (n : Nat) (name : String) : Result Unit :=
  match name with
  | "__wasm_call_ctors" => do
    let (type, body) ← must (functionAt out n) s!"no function {n}"
    require (type = ⟨[], []⟩) "wrong type"
    let code ← must (ops? body) "unexpected code"
    -- The calls say which functions trap in place of missing constructors.
    let stub (r : Row) := List.lookup r ((l.running im.live im.has).zip (code.filterMap Op.callee?))
    require (l.construction im stub = some code) s!"constructors {repr (l.construction im stub)} are not {repr code}"
    checkAll (fun r => match l.callee r.1 r.2, stub r with
      | .ok (.trap t), some n => do
        require (n < 2^32) "a number is too large"
        checkTrap out n t
      | _, _ => .ok ()) (l.running im.live im.has)
  | "__stack_pointer" => do
    let top ← must im.stackTop "no stack"
    checkGlobal out n top true
    require (top%16 = 0 ∧ l.options.stackSize ≤ top ∧ top ≤ memorySize out) s!"no room for a stack below {top}"
  | "__memory_base" => checkGlobal out n 0 false
  | "__table_base" => checkGlobal out n im.tableBase false
  | "__tls_base" =>
    if l.options.shared then do
      checkChanges out n
      require (im.threadSize = 0 ∨ firstValue? out n = some ⟨homeBase out, im.threadBase⟩) "does not lead to the thread-locals"
    else if l.options.movable then
      if im.threadSize = 0 then .ok () else checkAddress out (startup out) n ⟨.memory, im.threadBase⟩
    else match checkGlobal out n im.threadBase false with
    | .ok () => .ok ()
    | .error _ => checkGlobal out n im.threadBase true
  | "__tls_size" => checkGlobal out n im.threadSize false
  | "__tls_align" => checkGlobal out n im.threadAlign false
  | "__wasm_init_tls" => l.checkSetup out memory im n
  | "__wasm_init_memory" => do
    let start ← must out.start "no start function"
    checkLeads out start n
  | "__wasm_init_memory_flag" => require ((boot? out).map (·.flag) = some (some ⟨homeBase out, n⟩)) "not used by the start function"
  | "__indirect_function_table" => require (n = im.table) s!"table {n} is not {im.table}"
  | "__heap_base" => do
    require (n ≤ memorySize out) "outside memory"
    require (im.stackTop.all (· ≤ n)) "inside the stack"
    require ((l.spans im).all fun s => s.start+s.size ≤ n) "inside data"
  | "__heap_end" => require (n = memorySize out) s!"{n} is not the end of memory"
  | "__data_end" => require ((l.spans im).all fun s => s.start+s.size ≤ n) "inside data"
  | "__global_base" => require ((l.spans im).all fun s => n ≤ s.start) "after data"
  | "__rodata_start" => require ((l.readOnlySpans im).all fun s => n ≤ s.start) "after read-only data"
  | "__rodata_end" => require ((l.readOnlySpans im).all fun s => s.start+s.size ≤ n) "inside read-only data"
  | "__stack_high" => require (im.stackTop = some n) "not the start of the stack"
  | "__stack_low" => require (im.stackTop = some (n+l.options.stackSize)) "not the end of the stack"
  | "__dso_handle" => require (n ≤ memorySize out) "outside memory"
  | "__wasm_first_page_end" =>
    require (some n = (memory? out).map fun l => 2^(l.page.getD 16)) "not the page size"
  | _ =>
    if name.startsWith "__start_" then do
      let stop ← must (im.at (.made ("__stop_" ++ name.drop 8))) "the section has no end"
      l.checkBounds im (name.drop 8).toString n stop
    else if name.startsWith "__stop_" then do
      let start ← must (im.at (.made ("__start_" ++ name.drop 7))) "the section has no start"
      l.checkBounds im (name.drop 7).toString start n
    else .error s!"unknown symbol {name}"

theorem Link.checkMade_sound {l : Link} {out im n name}
    (h : l.checkMade out (startMemory out) im n name = .ok ()) : l.Made out im n name := by
  unfold Link.checkMade at h
  unfold Link.Made
  split at h
  · obtain ⟨⟨type, body⟩, hb, h⟩ := bind_ok.mp h
    obtain ⟨_, ht, h⟩ := bind_ok.mp h
    obtain ⟨code, hc, h⟩ := bind_ok.mp h
    have ht : type = ⟨[], []⟩ := require_iff ht
    obtain ⟨_, made, h⟩ := bind_ok.mp h
    refine ⟨body, code, _, ht ▸ must_ok hb, must_ok hc, fun r m t n callee found => ?_, require_iff made⟩
    have h := checkAll_sound h r m
    simp only [callee, found] at h
    obtain ⟨_, few, h⟩ := bind_ok.mp h
    exact ⟨require_iff few, checkTrap_sound h⟩
  · obtain ⟨top, ht, h⟩ := bind_ok.mp h
    obtain ⟨_, hg, h⟩ := bind_ok.mp h
    exact ⟨top, must_ok ht, checkGlobal_sound hg, require_iff h⟩
  · exact checkGlobal_sound h
  · exact checkGlobal_sound h
  · split at h
    · rename_i hs
      simp only [hs, ite_true]
      obtain ⟨_, hc, h⟩ := bind_ok.mp h
      exact ⟨checkChanges_sound hc, require_iff h⟩
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ite_false]
      split at h
      · rename_i hm
        simp only [hm, ite_true]
        split at h
        · next h0 => exact .inl h0
        · exact .inr (checkAddress_sound h)
      · rename_i hm
        simp only [hm, Bool.false_eq_true, ite_false]
        split at h
        · rename_i hc; exact .inl (checkGlobal_sound hc)
        · exact .inr (checkGlobal_sound h)
  · exact checkGlobal_sound h
  · exact checkGlobal_sound h
  · exact Link.checkSetup_sound h
  · obtain ⟨start, hs, h⟩ := bind_ok.mp h
    exact ⟨start, must_ok hs, checkLeads_sound h⟩
  · exact require_iff h
  · exact require_iff h
  · obtain ⟨_, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, h2, h⟩ := bind_ok.mp h
    refine ⟨require_iff h1, fun top ht => ?_, fun t a s ha hs => ?_⟩
    · simpa [ht] using require_ok.mp h2
    · simpa using List.all_eq_true.mp (require_ok.mp h) s (Link.mem_spans ha hs)
  · exact require_iff h
  · refine fun t a s ha hs => ?_
    simpa using List.all_eq_true.mp (require_ok.mp h) s (Link.mem_spans ha hs)
  · refine fun t a s ha hs => ?_
    simpa using List.all_eq_true.mp (require_ok.mp h) s (Link.mem_spans ha hs)
  · refine fun t a s ha hr hs => ?_
    simpa using List.all_eq_true.mp (require_ok.mp h) s (Link.mem_readOnlySpans ha hr hs)
  · refine fun t a s ha hr hs => ?_
    simpa using List.all_eq_true.mp (require_ok.mp h) s (Link.mem_readOnlySpans ha hr hs)
  · exact require_iff h
  · exact require_iff h
  · exact require_iff h
  · exact require_iff h
  · split at h
    · rename_i hs
      obtain ⟨stop, h1, h⟩ := bind_ok.mp h
      simp only [hs, ite_true]
      exact ⟨stop, must_ok h1, Link.checkBounds_sound h⟩
    · rename_i hs
      split at h
      · rename_i hp
        obtain ⟨start, h1, h⟩ := bind_ok.mp h
        simp only [hs, hp, ite_true]
        exact ⟨start, must_ok h1, Link.checkBounds_sound h⟩
      · cases h

def Link.before (im : Image) : Bool → Option (List Op)
  | true => (im.at (.made "__wasm_call_ctors")).map fun n => [Op.call n]
  | false => some []

def Link.after (l : Link) (im : Image) : Option (List Op) :=
  match l.destructors with
  | some d => (im.at d).map fun n => [Op.call n]
  | none => some []

/-- The code that an exported command should have. -/
def Link.commandCode (l : Link) (im : Image) (t : Thing) (type : FuncType) (constructs : Bool) :
    Option (List Op) :=
  match Link.before im constructs, im.at t, l.after im with
  | some before, some run, some after =>
    some (before ++ (List.range type.params.length).map Op.localGet ++ [.call run] ++ after)
  | _, _, _ => none

theorem Link.commandCode_sound {l : Link} {im t type constructs code}
    (h : l.commandCode im t type constructs = some code)
    (hc : constructs = true ∨ l.running im.live im.has = []) : l.IsCommand im t type code := by
  unfold Link.commandCode at h
  split at h
  case h_2 => cases h
  rename_i before run after hb hr ha
  cases h
  refine ⟨before, .call run, after, rfl, ?_, ⟨run, hr, rfl⟩, ?_⟩
  · cases constructs with
    | true =>
      simp only [Link.before, Option.map_eq_some_iff] at hb
      obtain ⟨n, hn, hb⟩ := hb
      exact .inr ⟨n, hn, hb.symm⟩
    | false => exact .inl ⟨by simpa using hc, by simpa [Link.before] using hb.symm⟩
  · unfold Link.after at ha
    revert ha
    cases l.destructors with
    | none => intro ha; simpa using ha.symm
    | some d =>
      intro ha
      obtain ⟨n, hn, ha⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨n, hn, ha.symm⟩

/-- The function that `n` forwards its calls to. -/
def forwarded? (out : Module) (n : Nat) : Option Nat := do
  let (type, body) ← functionAt out n
  let code ← ops? body
  match code.getLast? with
  | some (.call m) => if code = (List.range type.params.length).map Op.localGet ++ [.call m] then some m else none
  | _ => none

theorem forwarded?_sound {out n m type body} (h : forwarded? out n = some m)
    (hn : functionAt out n = some (type, body)) : Forwards out type n m := by
  simp only [forwarded?, hn, bind, Option.bind] at h
  split at h <;> try contradiction
  rename_i code hc
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hm
  cases h
  exact ⟨body, hn, hc.trans (congrArg some hm)⟩

/-- `memory` is `startMemory out`, and `s` is `preparation out im`. The caller makes both once. -/
def Link.checkPlaced (l : Link) (out : Module) (s : Preparation) (memory : ByteArray) (im : Image) (t : Thing) (n : Nat) : Result Unit :=
  match t with
  | .func f i => do
    let o ← must l.files[f]? "no such file"
    label s!"function {i} of {o.path}, at {n}" do
      require (l.keeps f (.func i)) "in a discarded group"
      let g ← must (defined? o.module isFunc o.module.functions i) "not defined"
      let fixups ← must (defined? o.module isFunc o.code i) "no fixups"
      let type ← must (typeAt o.module g.type) "unsupported type"
      let (found, body) ← must (functionAt out n) "missing"
      require (found = type) "wrong type"
      match l.checkContents out s im true f 0 g.body.toList fixups.toList body with
      | .ok () => .ok ()
      | .error e =>
        let m ← must (forwarded? out n) e
        let (found, body) ← must (functionAt out m) "missing"
        require (found = type) "wrong type"
        l.checkContents out s im true f 0 g.body.toList fixups.toList body
  | .data f i p => do
    let (info, bytes, fixups) ← must (l.segment? f i) "discarded segment"
    label s!"{info.name}+{p} of file {f}, at {n}" do
      let size := pieceSize (Segment.strings info) bytes p
      require (0 < n ∨ isMovable out = true) "at the null address"
      require (n+size ≤ memorySize out) "outside memory"
      require (p = 0 → n%2^info.align = 0) "misaligned"
      require (isMovable out = true → info.align ≤ memoryAlign out) "more aligned than the module"
      require (Segment.strings info = true → fixups = []) "string with relocations"
      l.checkContents out s im false f n (bytes.toList.drop p |>.take size) fixups
        (readBytes memory n size)
  | .global f i => do
    let o ← must l.files[f]? "no such file"
    let g ← must (defined? o.module isGlobal o.module.globals i) "not defined"
    let h ← must (defined? out isGlobal out.globals n) s!"no global {n}"
    require (h.type = g.type) "wrong type"
    require (SameStart g.init h.init) "wrong initial value"
  | .table f i => do
    let o ← must l.files[f]? "no such file"
    let t ← must (defined? o.module isTable o.module.tables i) "not defined"
    require (defined? out isTable out.tables n = some t) s!"wrong table {n}"
  | .tag f i => do
    let o ← must l.files[f]? "no such file"
    let t ← must (defined? o.module isTag o.module.tags i) "not defined"
    let type ← must (typeAt o.module t) "unsupported type"
    let u ← must (defined? out isTag out.tags n) s!"no tag {n}"
    require (typeAt out u = some type) "wrong type"
  | .outside module name shape =>
    let test := match shape with
      | .func _ => isFunc | .table _ => isTable | .memory _ => isMemory
      | .global _ => isGlobal | .tag _ => isTag
    label s!"import {module}.{name}, at {n}" do
      let i ← must (importsOf out test)[n]? "missing"
      require (i.module = module ∧ i.name = name) s!"found {i.module}.{i.name}"
      require (shape? out i.item = some shape) "wrong type"
  | .slot t => do
    require (0 < n ∨ isMovable out = true) s!"{repr t} has the null address"
    let i ← must (im.at t) s!"{repr t} has no number"
    require (entryAt out im.table n = some i)
      s!"table entry {n} is {repr (entryAt out im.table n)} instead of {repr t} at {i}"
  | .command t => label s!"command {repr t} at {n}" do
    let type ← must (l.typeOf t) "no type"
    let (found, body) ← must (functionAt out n) "missing"
    require (found = type) "wrong type"
    let code ← must (ops? body) "unexpected code"
    require (l.commandCode im t type true = some code ∨
      l.running im.live im.has = [] ∧ l.commandCode im t type false = some code) s!"wrong code {repr code}"
  | .made name => label s!"{name} at {n}" (l.checkMade out memory im n name)

theorem Link.checkPlaced_sound {l : Link} {out im t n}
    (h : l.checkPlaced out (preparation out im) (startMemory out) im t n = .ok ()) : l.Placed out im n t := by
  cases t with
  | func f i =>
    obtain ⟨o, ho, h⟩ := bind_ok.mp h
    obtain ⟨_, hk, h⟩ := bind_ok.mp (label_ok h)
    obtain ⟨g, hg, h⟩ := bind_ok.mp h
    obtain ⟨fixups, hx, h⟩ := bind_ok.mp h
    obtain ⟨type, ht, h⟩ := bind_ok.mp h
    obtain ⟨⟨found, body⟩, hb, h⟩ := bind_ok.mp h
    obtain ⟨_, hf, h⟩ := bind_ok.mp h
    have hf : found = type := require_iff hf
    have hb := hf ▸ must_ok hb
    split at h
    · rename_i hc
      exact ⟨o, g, type, fixups, n, body, must_ok ho, require_ok.mp hk, must_ok hg, must_ok hx,
        must_ok ht, .inl rfl, hb, Link.checkContents_sound hc⟩
    · obtain ⟨m, hm, h⟩ := bind_ok.mp h
      obtain ⟨⟨found', body'⟩, hb', h⟩ := bind_ok.mp h
      obtain ⟨_, hf', h⟩ := bind_ok.mp h
      have hf' : found' = type := require_iff hf'
      exact ⟨o, g, type, fixups, m, body', must_ok ho, require_ok.mp hk, must_ok hg, must_ok hx,
        must_ok ht, .inr (forwarded?_sound (must_ok hm) hb), hf' ▸ must_ok hb', Link.checkContents_sound h⟩
  | data f s p =>
    obtain ⟨⟨info, bytes, fixups⟩, hs, h⟩ := bind_ok.mp h
    obtain ⟨_, h1, h⟩ := bind_ok.mp (label_ok h)
    obtain ⟨_, h2, h⟩ := bind_ok.mp h
    obtain ⟨_, h3, h⟩ := bind_ok.mp h
    obtain ⟨_, ha, h⟩ := bind_ok.mp h
    obtain ⟨_, h4, h⟩ := bind_ok.mp h
    rw [startMemory_bytes (require_iff h2)] at h
    exact ⟨info, bytes, fixups, must_ok hs, require_iff h1, require_iff h2, require_iff h3,
      require_iff ha, require_iff h4, Link.checkContents_sound h⟩
  | global f i =>
    obtain ⟨o, ho, h⟩ := bind_ok.mp h
    obtain ⟨g, hg, h⟩ := bind_ok.mp h
    obtain ⟨k, hk, h⟩ := bind_ok.mp h
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    exact ⟨o, g, k, must_ok ho, must_ok hg, must_ok hk, require_iff h1, require_iff h⟩
  | table f i =>
    obtain ⟨o, ho, h⟩ := bind_ok.mp h
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    exact ⟨o, t, must_ok ho, must_ok ht, require_iff h⟩
  | tag f i =>
    obtain ⟨o, ho, h⟩ := bind_ok.mp h
    obtain ⟨t, ht, h⟩ := bind_ok.mp h
    obtain ⟨type, hy, h⟩ := bind_ok.mp h
    obtain ⟨u, hu, h⟩ := bind_ok.mp h
    exact ⟨o, t, u, type, must_ok ho, must_ok ht, must_ok hy, must_ok hu, require_iff h⟩
  | outside module name shape =>
    obtain ⟨i, hi, h⟩ := bind_ok.mp (label_ok h)
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    have h1 := require_iff h1
    exact ⟨i, must_ok hi, h1.1, h1.2, require_iff h⟩
  | slot t =>
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_ok.mp h
    exact ⟨require_iff h1, i, must_ok hi, require_iff h⟩
  | command t =>
    obtain ⟨type, ht, h⟩ := bind_ok.mp (label_ok h)
    obtain ⟨⟨found, body⟩, hb, h⟩ := bind_ok.mp h
    obtain ⟨_, hf, h⟩ := bind_ok.mp h
    obtain ⟨code, hc, h⟩ := bind_ok.mp h
    have hf : found = type := require_iff hf
    refine ⟨type, body, code, must_ok ht, hf ▸ must_ok hb, must_ok hc, ?_⟩
    rcases require_iff h with h | ⟨h1, h⟩
    · exact Link.commandCode_sound h (.inl rfl)
    · exact Link.commandCode_sound h (.inr h1)
  | made name => exact Link.checkMade_sound (label_ok h)

/-! ## Memory and identity -/

/-- Compare each range with the end of the ones before it. `hard` is where
ordinary data has reached and `soft` where strings have. -/
def sweep : Nat → Nat → List Span → Bool
  | _, _, [] => true
  | hard, soft, s :: rest =>
    if s.size = 0 then sweep hard soft rest
    else if hard ≤ s.start then
      if s.shared then sweep hard (max soft (s.start+s.size)) rest
      else soft ≤ s.start && sweep (max hard (s.start+s.size)) soft rest
    else false

theorem sweep_after {hard soft spans} (h : sweep hard soft spans = true) :
    ∀ s ∈ spans, s.size ≠ 0 → hard ≤ s.start ∧ (s.shared = true ∨ soft ≤ s.start) := by
  induction spans generalizing hard soft with
  | nil => simp
  | cons a rest ih =>
    intro s hs hz
    simp only [sweep] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [hz, ite_false] at h
      split at h
      · rename_i hh
        cases hb : s.shared with
        | true => exact ⟨hh, .inl rfl⟩
        | false => simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
                   exact ⟨hh, .inr h.1⟩
      · cases h
    · split at h
      · exact ih h s hs hz
      split at h
      · split at h
        · have := ih h s hs hz
          exact ⟨this.1, this.2.imp id fun h => by omega⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have := ih h.2 s hs hz
          exact ⟨by omega, this.2⟩
      · cases h

theorem Apart.symm {a b} (h : Apart a b) : Apart b a := by
  rcases h with h | h | h | h | ⟨h, k⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr ⟨k, h⟩)))

theorem sweep_apart {hard soft spans} (h : sweep hard soft spans = true) :
    spans.Pairwise Apart := by
  induction spans generalizing hard soft with
  | nil => exact .nil
  | cons a rest ih =>
    simp only [sweep] at h
    split at h
    · rename_i hz
      exact .cons (fun b _ => by unfold Apart; omega) (ih h)
    split at h
    · split at h
      · rename_i hs
        refine .cons (fun b hb => ?_) (ih h)
        by_cases hz : b.size = 0
        · unfold Apart; omega
        rcases (sweep_after h b hb hz).2 with hb | hb
        · exact .inr (.inr (.inr (.inr ⟨hs, hb⟩)))
        · exact .inl (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine .cons (fun b hb => ?_) (ih h.2)
        by_cases hz : b.size = 0
        · unfold Apart; omega
        have := (sweep_after h.2 b hb hz).1
        unfold Apart; omega
    · cases h

theorem pairwise_of_mem {spans : List Span} (h : spans.Pairwise Apart) {a b}
    (ha : a ∈ spans) (hb : b ∈ spans) (hab : a ≠ b) : Apart a b := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact h1 b hb'
    · exact (h1 a ha').symm
    · exact ih ha' hb'

def Link.checkApart (l : Link) (im : Image) : Result Unit :=
  let spans := (l.spans im ++ (l.stack im).toList).mergeSort fun a b => a.start ≤ b.start
  require (sweep 0 0 spans) "data overlaps other data or the stack"

theorem Link.checkApart_sound {l : Link} {im} (h : l.checkApart im = .ok ()) {a b}
    (ha : a ∈ l.spans im ++ (l.stack im).toList) (hb : b ∈ l.spans im ++ (l.stack im).toList)
    (hab : a ≠ b) : Apart a b :=
  pairwise_of_mem (sweep_apart (require_ok.mp h)) (List.mem_mergeSort.mpr ha) (List.mem_mergeSort.mpr hb) hab

theorem Link.span_thing {l : Link} {t n x} (h : l.span? t n = some x) : x.thing = some t := by
  cases t <;> simp only [Link.span?, reduceCtorEq] at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · split at h
    · cases h; rfl
    · cases h

deriving instance Hashable for Space

def checkDistinct (im : Image) : Result Unit :=
  let inverse : Std.HashMap (Space × Nat) Thing := im.place.fold (fun m t n =>
    match t.space? with
    | some s => m.insert (s, n) t
    | none => m) {}
  checkAll (fun (t, n) => match t.space? with
    | some s => require (inverse[(s, n)]? = some t) s!"{repr t} shares number {n} with another"
    | none => .ok ()) im.place.toList

theorem checkDistinct_sound {im} (h : checkDistinct im = .ok ()) {t u n s}
    (ht : im.at t = some n) (hu : im.at u = some n) (hts : t.space? = some s) (hus : u.space? = some s) :
    t = u := by
  have h1 := checkAll_sound h _ (mem_place ht)
  have h2 := checkAll_sound h _ (mem_place hu)
  simp only [hts] at h1
  simp only [hus] at h2
  have h1 := require_iff h1
  rw [require_iff h2] at h1
  exact (Option.some.inj h1).symm

/-! ## Loading -/

def checkBased (out : Module) : Result Unit := do
  require (out.data.all fun d => match d.placement with
    | .active _ e => (value? out e).map (·.base) = some (homeBase out)
    | _ => true) "a data segment counts from the wrong base"
  require (out.elements.all fun s => match s.placement with
    | .active _ e => (value? out e).map (·.base) = some (if isMovable out then .table else .fixed)
    | _ => true) "a table segment counts from the wrong base"

theorem checkBased_sound {out} (h : checkBased out = .ok ()) : Based out := by
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  have h1 := require_ok.mp h1
  have h := require_ok.mp h
  rw [Array.all_eq_true_iff_forall_mem] at h1 h
  constructor
  · intro d hd i e he
    simpa [he] using h1 d hd
  · intro s hs i e he
    simpa [he] using h s hs

def Link.free (l : Link) (im : Image) (a size : Nat) : Bool :=
  (l.spans im).all fun x => a+size ≤ x.start ∨ x.start+x.size ≤ a

theorem Link.free_sound {l : Link} {im a size} (h : l.free im a size = true) : l.Free im a size :=
  fun _ _ x ht hx => by simpa using List.all_eq_true.mp h x (Link.mem_spans ht hx)

def Link.checkLoads (l : Link) (out : Module) (s : Startup) (im : Image) : Result Unit := do
  let e ← must s.start "the start function does more than set addresses"
  let imported := (importsOf out isGlobal).size
  checkAll (fun (n, _) => require (imported ≤ n) s!"the start function sets import {n}") e.globals.toList
  checkAll (fun (t, n) => match t with
    | .global .. => require (!e.globals.contains n) s!"the start function sets {repr t}"
    | _ => .ok ()) im.place.toList
  checkAll (fun name => require (name = "__tls_base" ∨ (im.at (.made name)).all (!e.globals.contains ·) = true)
    s!"the start function sets {name}") madeGlobals
  let known := if s.loaded.all (·.stores.isEmpty) then ∅ else Std.HashSet.ofList (l.storedAt im)
  -- Data that nothing reaches may be there too.
  checkAll (fun (a, s) => require (known.contains a || decide (a+s.1 ≤ memorySize out) && l.free im a s.1)
    s!"the relocator changes data at {a}")
    ((s.loaded.map (·.stores.toList)).getD [])
  checkAll (fun (a, n) => require (a+n ≤ memorySize out) "the start function writes outside memory") e.zeros

theorem Link.checkLoads_sound {l : Link} {out im} (h : l.checkLoads out (startup out) im = .ok ()) :
    Loads l out im := by
  obtain ⟨e, he, h⟩ := bind_ok.mp h
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, h2', h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  refine ⟨⟨e, must_ok he, fun n hn => ⟨?_, fun f i hf => ?_, fun name hm hx hf => ?_⟩⟩, fun e' he' r hr => ?_, fun e' he' a s ha => ?_⟩
  · exact require_iff (checkAll_sound h1 (n, e.globals[n]) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
      (Std.HashMap.getElem?_eq_some_getElem hn)))
  · have := require_ok.mp (checkAll_sound h2 _ (mem_place hf))
    simp [Std.HashMap.contains_iff_mem.mpr hn] at this
  · have := require_ok.mp (checkAll_sound h2' name hm)
    simp [hx, hf, Std.HashMap.contains_iff_mem.mpr hn] at this
  · cases (must_ok he).symm.trans he'
    exact require_iff (checkAll_sound h r hr)
  · have hs := checkAll_sound h3 (a, s) (by
      simpa [he'] using Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ha)
    have hs := require_ok.mp hs
    have some_ : ¬ (startup out).loaded.all (·.stores.isEmpty) = true := by
      simp only [he', Option.all_some, Bool.not_eq_true]
      exact Std.HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨a, Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [ha])⟩
    simp only [some_, Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | ⟨h5, h6⟩
    · rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hs
      exact .inl (Link.storedAt_sound hs)
    · exact .inr ⟨h5, Link.free_sound h6⟩

/-! ## Starting -/

def Link.checkBlocks (l : Link) (out : Module) (im : Image) : Result Unit := do
  require ((memory? out).map (·.shared) = some l.options.shared) "memory is not shared as the options say"
  let set := touched out im
  checkAll (fun (t, n) => require (!(set.contains n && t.variable)) s!"start-up code changes {repr t}") im.place.toList
  let all := writes out
  let imported := !isMovable out && !(importsOf out isMemory).isEmpty
  checkAll (fun (t, n) => match l.span? t n with
    | none => .ok ()
    | some x => do
      require (!(imported && t.file?.isSome) || x.size = 0 ||
        all.any fun w => w.start ≤ x.start ∧ x.start+x.size ≤ w.start+w.size) s!"{repr t} is not written to imported memory"
      if l.threadLocal t then
        require (im.threadBase ≤ x.start) s!"{repr t} is before the thread-local block"
        require (x.start+x.size ≤ im.threadBase+im.threadSize) s!"{repr t} is after the thread-local block"
        require (!l.options.shared || im.threadAlign == 2^im.threadAlign.log2) "alignment of thread-locals is not a power of two"
        require (!l.options.shared || (l.alignment? t).all fun a => im.threadBase % a = 0 ∧ im.threadAlign % a = 0)
          s!"{repr t} would be misaligned in other threads"
      else .ok ()) im.place.toList

def Link.checkBegins (l : Link) (out : Module) (im : Image) : Result Unit := do
  if l.options.shared then
    let b ← must (boot? out) "unexpected code in the start function"
    require (out.data.all fun d => match d.placement with
      | .active .. => false
      | _ => true) "every thread writes initial data to shared memory"
    require (match b.flag with
      | some a => im.at (.made flagName) == some a.offset
      | none => b.first.stores.isEmpty) "every thread initializes shared memory"
  l.checkBlocks out im

theorem Link.checkBegins_sound {l : Link} {out im} (h : l.checkBegins out im = .ok ()) : l.Begins out im := by
  have ⟨hboot, h⟩ : (l.options.shared = true → ∃ b, boot? out = some b ∧ (∀ d ∈ out.data, ∀ i e, d.placement ≠ .active i e) ∧
      match b.flag with
      | some a => im.at (.made flagName) = some a.offset
      | none => b.first.stores = []) ∧ l.checkBlocks out im = .ok () := by
    unfold Link.checkBegins at h
    split at h
    next =>
      obtain ⟨b, hb, h⟩ := bind_ok.mp h
      obtain ⟨_, h1, h⟩ := bind_ok.mp h
      obtain ⟨_, h2, h⟩ := bind_ok.mp h
      have h1 := require_ok.mp h1
      have h2 := require_ok.mp h2
      rw [Array.all_eq_true_iff_forall_mem] at h1
      refine ⟨fun _ => ⟨b, must_ok hb, fun d hd i e hp => ?_, ?_⟩, h⟩
      · have := h1 d hd
        simp [hp] at this
      · split at h2 <;> simp_all
    next hs => exact ⟨fun h => absurd h hs, h⟩
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h5⟩ := bind_ok.mp h
  refine ⟨hboot, require_iff h3, fun g hg t ht => ?_, fun hv hi t n x ht hf hx => ?_, fun t n x ht hl hx => ?_⟩
  · have := require_ok.mp (checkAll_sound h4 _ (mem_place ht))
    simpa [hg] using this
  · have h := checkAll_sound h5 _ (mem_place ht)
    simp only [hx] at h
    obtain ⟨_, h, _⟩ := bind_ok.mp h
    have h := require_ok.mp h
    simpa [hv, hi, hf] using h
  · have h := checkAll_sound h5 _ (mem_place ht)
    simp only [hx, hl, ite_true] at h
    obtain ⟨_, _, h⟩ := bind_ok.mp h
    obtain ⟨_, h1, h⟩ := bind_ok.mp h
    obtain ⟨_, h2, h⟩ := bind_ok.mp h
    obtain ⟨_, h3, h⟩ := bind_ok.mp h
    refine ⟨require_iff h1, require_iff h2, fun hs => ⟨?_, fun a ha => ?_⟩⟩
    · simpa [hs] using require_ok.mp h3
    · simpa [hs, ha] using require_ok.mp h

/-! ## The whole module -/

/-- The first claim that holds is enough. -/
def Link.checkExport (l : Link) (out : Module) (s : Preparation) (im : Image) (wraps : Bool) (e : Export) : Result Unit :=
  require ((e.space = .memory ∧ e.index = 0 ∧ e.name ∈ l.options.memoryNames) ∨
      (e.space = .func ∧ e.name = relocator ∧ s.loaded.isSome = true) ∨ l.Internal e ∨
      (l.exportClaims wraps e).any fun c => (c.check out s im 32 e.index).isOk)
    s!"export {e.name} is not what the inputs define"

def check (l : Link) (out : Module) (im : Image) : Result Unit := do
  require l.chosenOk "wrong choice of definitions"
  require (isMovable out = l.options.movable) "a fixed address, or the lack of one, was not asked for"
  l.checkBegins out im
  require ((memory? out).map (·.wide) = some l.options.wide) "not one memory of the right width"
  let memory := startMemory out
  let s := preparation out im
  checkAll (fun (t, n) => l.checkPlaced out s memory im t n) im.place.toList
  checkDistinct im
  l.checkApart im
  require (l.direct.all im.live.contains) "a file's constructors do not run"
  checkAll (fun (t, _) => require (t.file?.all im.live.contains) s!"{repr t} is in a file without constructors")
    im.place.toList
  checkAll (l.checkExport out s im (l.wrapsCommands im.live im.has)) out.exports.toList
  let names := Std.HashSet.ofList (out.exports.toList.map (·.name))
  checkAll (fun name => require (names.contains name) s!"{name} is not exported") l.required
  checkAll (fun o => require (o.symbols.all (·.kind != .table) → im.table = 0)
    s!"{o.path} needs function addresses in table 0") l.files.toList
  checkBased out
  l.checkLoads out s.toStartup im

/-- A module that passes preserves the program in its inputs. -/
theorem check_sound {l : Link} {out im} (h : check l out im = .ok ()) : Preserves l out im := by
  obtain ⟨_, h1, h⟩ := bind_ok.mp h
  obtain ⟨_, h2, h⟩ := bind_ok.mp h
  obtain ⟨_, hbg, h⟩ := bind_ok.mp h
  obtain ⟨_, h3, h⟩ := bind_ok.mp h
  obtain ⟨_, h4, h⟩ := bind_ok.mp h
  obtain ⟨_, h5, h⟩ := bind_ok.mp h
  obtain ⟨_, h6, h⟩ := bind_ok.mp h
  obtain ⟨_, h0, h⟩ := bind_ok.mp h
  obtain ⟨_, h7, h⟩ := bind_ok.mp h
  obtain ⟨_, h8, h⟩ := bind_ok.mp h
  obtain ⟨_, h9, h⟩ := bind_ok.mp h
  obtain ⟨_, h10, h⟩ := bind_ok.mp h
  obtain ⟨_, h11, h⟩ := bind_ok.mp h
  constructor
  · exact Link.chosen_sound (require_ok.mp h1)
  · exact fun t n ht => Link.checkPlaced_sound (checkAll_sound h4 _ (mem_place ht))
  · exact fun t u n s ht hu hts hus => checkDistinct_sound h5 ht hu hts hus
  · intro t u a b x y ht hu htu hx hy
    refine Link.checkApart_sound h6 (List.mem_append_left _ (Link.mem_spans ht hx))
      (List.mem_append_left _ (Link.mem_spans hu hy)) fun hxy => htu ?_
    have := Link.span_thing hx
    rw [hxy, Link.span_thing hy] at this
    exact (Option.some.inj this).symm
  · intro t a x s ht hx hs
    refine Link.checkApart_sound h6 (List.mem_append_left _ (Link.mem_spans ht hx))
      (List.mem_append_right _ (by simp [hs])) fun hxs => ?_
    have h1 := Link.span_thing hx
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    rw [hxs] at h1
    cases h1
  · exact fun f hf => by simpa using List.all_eq_true.mp (require_ok.mp h0) f hf
  · intro t n f ht hf
    have := require_ok.mp (checkAll_sound h7 _ (mem_place ht))
    simpa [hf] using this
  · intro e he
    rcases require_iff (checkAll_sound h8 e (Array.mem_toList_iff.mpr he)) with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
      refine .inr (.inr (.inr ⟨c, hc, Claim.check_sound ?_⟩))
      cases hk : c.check out (preparation out im) im 32 e.index with
      | ok u => rfl
      | error _ => simp [hk, Except.isOk, Except.toBool] at h
  · intro name hn
    have h := require_ok.mp (checkAll_sound h9 name hn)
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at h
    obtain ⟨e, he, h⟩ := List.mem_map.mp h
    exact ⟨e, Array.mem_toList_iff.mp he, h⟩
  · exact require_iff h3
  · exact fun o ho => require_iff (checkAll_sound h10 o (Array.mem_toList_iff.mpr ho))
  · exact require_iff h2
  · exact checkBased_sound h11
  · exact Link.checkLoads_sound h
  · exact Link.checkBegins_sound hbg

end WasmLink.Meaning
