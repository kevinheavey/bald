import IndexedList
import DynPltX86

namespace Relr.Dynamic.PltX86
open Store

structure Bundle where
  headerBytes : List Nat
  entryBytes : List Nat
  tailBytes : List Nat
  lazyWord : List Nat
  rela : List Nat
  initial : List Nat
  deriving DecidableEq, Repr

def emitted (v : Bases) (i sym dynamic : Nat) (ibt marked : Bool) : Bundle :=
  ⟨Mir.header v ibt,Mir.entry v i ibt,if ibt then Mir.tailCode v i else [],
    octets 8 (Mir.cold v i ibt),serialize 8 false (Mir.fields v i sym marked ibt),
    octets 8 dynamic ++ List.replicate 16 0⟩

def atFile (f : Bases) (m : File) (i : Nat) (ibt : Bool) : Bundle :=
  ⟨read m f.plt 16,read m (entryPC f i ibt) 16,
    if ibt then read m (landing f i ibt) 16 else [],
    read m (slot f i) 8,read m (f.rel+24*i) 24,read m f.got 24⟩

/-- A branch to a bound target keeps the caller's stack. The cold
path executes the decoded landing instructions, follows the decoded
relative jump and reads the two loader words through PLT0. -/
def dispatch (b : Bundle) (bias pc : Nat) (ibt : Bool) (mem : Nat → Nat)
    (stack : List Nat) : Option (Nat × List Nat) := do
  let (p,rest) ← callable pc b.entryBytes
  let target := mem p
  if target != bias + value b.lazyWord then return (target,stack)
  let (i,back) ← lazyPath target (if ibt then b.tailBytes else rest)
  let (link,resolve) ← header back b.headerBytes
  return (mem resolve, mem link :: i :: stack)

def accept (v f : Bases) (m : File) (dynamic : Nat) (ibt marked : Bool)
    (symbols : List Nat) : Bool :=
  symbols.indexed.all fun (i,sym) => decide (atFile f m i ibt = emitted v i sym dynamic ibt marked)

variable {v f : Bases} {i n sym dynamic : Nat} {ibt marked : Bool}
  {m : File} {symbols : List Nat}

theorem physical (ok : accept v f m dynamic ibt marked symbols)
    (indexed : symbols[i]? = some sym) :
    atFile f m i ibt = emitted v i sym dynamic ibt marked := by
  have h : (i,sym) ∈ symbols.indexed := by
    exact List.mk_mem_indexed_iff_getElem?.mpr indexed
  exact of_decide_eq_true (List.all_eq_true.mp ok _ h)

theorem initialWord (h : Layout v n ibt) (hi : i < n) :
    value (emitted v i sym dynamic ibt marked).lazyWord = landing v i ibt := by
  simp only [emitted,(row v i sym ibt marked).2]
  have size := h.limit
  have fit : landing v i ibt < 256^8 := by
    cases ibt <;> simp [landing] <;> omega
  have r := readSerialized 8 false [landing v i ibt] (by simpa using fit)
  have len : (octets 8 (landing v i ibt)).length = 8 := rfl
  simpa [serialize,order,readWords,List.take_of_length_le (Nat.le_of_eq len)] using r

private theorem dispatch_known (b : Bundle) (bias pc p cold i back link resolve : Nat)
    (ibt : Bool) (mem : Nat → Nat) (rest stack : List Nat)
    (direct : callable pc b.entryBytes = some (p,rest))
    (word : value b.lazyWord = cold)
    (tail : lazyPath (bias+cold) (if ibt then b.tailBytes else rest) = some (i,back))
    (base : header back b.headerBytes = some (link,resolve)) :
    dispatch b bias pc ibt mem stack =
      if mem p == bias+cold then some (mem resolve,mem link::i::stack) else some (mem p,stack) := by
  by_cases hot : mem p = bias+cold <;> simp [dispatch,direct,word,hot,tail,base]

theorem binding (h : Layout v n ibt) (hi : i < n) (bias : Nat) (mem : Nat → Nat)
    (stack : List Nat) :
    let target := mem (bias+slot v i)
    dispatch (emitted v i sym dynamic ibt marked) bias (bias+entryPC v i ibt) ibt mem stack =
      if target == bias+landing v i ibt then
        some (mem (bias+v.got+16), mem (bias+v.got+8) :: i :: stack)
      else some (target,stack) := by
  refine dispatch_known _ _ _ _ _ _ (bias+v.plt) _ _ _ _ (continuation v i ibt) _
    (jump h hi bias).1 (initialWord h hi) ?_ (plt0 h bias)
  have tail := push h hi bias
  cases ibt <;> exact tail

/-- An arbitrary row in a verified physical image simultaneously
determines both possible dispatch paths and the ELF64 Rela fields. -/
theorem dispatch_exact (h : Layout v symbols.length ibt)
    (ok : accept v f m dynamic ibt marked symbols) (indexed : symbols[i]? = some sym)
    (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let target := mem (bias+slot v i)
    read m (f.rel+24*i) 24 =
      serialize 8 false [slot v i,sym*2^32+7,if marked then mark v i ibt else 0] ∧
    dispatch (atFile f m i ibt) bias (bias+entryPC v i ibt) ibt mem stack =
      if target == bias+landing v i ibt then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::i::stack)
      else some (target,stack) := by
  have actual := physical ok indexed
  have limit : i < symbols.length := by
    by_cases miss : i < symbols.length
    · exact miss
    rw [List.getElem?_eq_none (by omega)] at indexed
    cases indexed
  constructor
  · simpa [atFile,emitted,(row v i sym ibt marked).1] using congrArg Bundle.rela actual
  · rw [actual]
    exact binding h limit bias mem stack

def stores (v f : Bases) (i sym : Nat) (ibt marked : Bool) : List Write :=
  [⟨entryPC f i ibt,Mir.entry v i ibt⟩] ++
    (if ibt then [⟨landing f i ibt,Mir.tailCode v i⟩] else []) ++
    [⟨slot f i,octets 8 (Mir.cold v i ibt)⟩,
     ⟨f.rel+24*i,serialize 8 false (Mir.fields v i sym marked ibt)⟩]

theorem offsets (v f : Bases) (i sym : Nat) (ibt marked : Bool) :
    f.plt :: (stores v f i sym ibt marked).map Write.offset = Mir.locations f i ibt := by
  rw [locations]
  cases ibt <;> rfl

def program (v f : Bases) (dynamic : Nat) (ibt marked : Bool) (symbols : List Nat) :
    List Write :=
  ⟨f.got,octets 8 dynamic⟩ :: ⟨f.plt,Mir.header v ibt⟩ ::
    symbols.indexed.flatMap (fun p => stores v f p.1 p.2 ibt marked)

def safe (size got : Nat) (ws : List Write) :=
  ws.all fun a =>
    a.offset+a.bytes.length ≤ size &&
    (a.offset+a.bytes.length ≤ got+8 || got+24 ≤ a.offset) &&
    ws.all fun b =>
      a.offset+a.bytes.length ≤ b.offset || b.offset+b.bytes.length ≤ a.offset || a == b

private theorem exactWord {ws : List Write} {size got : Nat} (ok : safe size got ws)
    (m : File) {a : Write} (ha : a ∈ ws) :
    read (queue m ws) a.offset a.bytes.length = a.bytes := by
  induction ws generalizing m with
  | nil => cases ha
  | cons b bs ih =>
    have safeAll := List.all_eq_true.mp ok
    by_cases later : a ∈ bs
    · rw [queue_cons]
      apply ih _ _ later
      apply List.all_eq_true.mpr
      intro c hc
      have good := Bool.and_eq_true _ _ |>.mp (safeAll c (List.mem_cons_of_mem b hc))
      exact Bool.and_eq_true _ _ |>.mpr ⟨good.1,List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp good.2 x (List.mem_cons_of_mem _ hx))⟩
    · have head := (List.mem_cons.mp ha).resolve_right later
      subst b
      apply read_last m [] bs
      intro c hc
      have good := Bool.and_eq_true _ _ |>.mp (safeAll c (List.mem_cons_of_mem _ hc))
      have sep := List.all_eq_true.mp good.2 a (by simp)
      have ne : c ≠ a := by intro eq; subst c; contradiction
      simpa [ne] using sep

/-- Execute the complete writer on a backing file. The preflight
requires bounded, nonconflicting output and zero loader words. -/
theorem emission {size : Nat}
    (safeOut : safe size f.got (program v f dynamic ibt marked symbols))
    (empty : read m (f.got+8) 16 = List.replicate 16 0) :
    let ws := program v f dynamic ibt marked symbols
    commit size m ws = (queue m ws,true) ∧
    accept v f (queue m ws) dynamic ibt marked symbols ∧
    ∀ p, (∀ a ∈ ws, p < a.offset ∨ a.offset + a.bytes.length ≤ p) → queue m ws p = m p := by
  let ws := program v f dynamic ibt marked symbols
  have ok : ∀ a ∈ ws, a.offset+a.bytes.length ≤ size ∧
      (a.offset+a.bytes.length ≤ f.got+8 ∨ f.got+24 ≤ a.offset) := by
    intro a ha
    simpa using (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp safeOut a ha)).1
  refine ⟨commit_ok _ (fun a ha => (ok a ha).1),?_,frame _ _⟩
  have got : read (queue m ws) f.got 24 = octets 8 dynamic ++ List.replicate 16 0 := by
    have first := exactWord safeOut m (a := ⟨f.got,octets 8 dynamic⟩) (by simp [program])
    have split : read (queue m ws) f.got 24 =
        read (queue m ws) f.got 8 ++ read (queue m ws) (f.got+8) 16 := by
      rw [show 24 = 8+16 by rfl,Store.read,List.range_add]
      simp [Store.read,List.map_map,Function.comp_def,Nat.add_assoc]
    rw [split,read_frame _ _ _ 16 (by intro a ha; exact (ok a ha).2),empty]
    exact congrArg (· ++ List.replicate 16 0) first
  have hdr : read (queue m ws) f.plt 16 = Mir.header v ibt := by
    have first := exactWord safeOut m (a := ⟨f.plt,Mir.header v ibt⟩) (by simp [program])
    cases ibt <;> exact first
  apply List.all_eq_true.mpr
  rintro ⟨k,s⟩ member
  have wrote : ∀ a ∈ stores v f k s ibt marked,
      read (queue m ws) a.offset a.bytes.length = a.bytes := by
    intro a ha
    apply exactWord safeOut
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨(k,s),member,ha⟩))
  have entry : read (queue m ws) (entryPC f k ibt) 16 = Mir.entry v k ibt := by
    have hw := wrote ⟨entryPC f k ibt,Mir.entry v k ibt⟩ (by simp [stores])
    cases ibt <;> exact hw
  have word : read (queue m ws) (slot f k) 8 = octets 8 (Mir.cold v k ibt) :=
    wrote ⟨slot f k,octets 8 (Mir.cold v k ibt)⟩ (by simp [stores])
  have rel : read (queue m ws) (f.rel+24*k) 24 =
      serialize 8 false (Mir.fields v k s marked ibt) := by
    have hw := wrote ⟨f.rel+24*k,serialize 8 false (Mir.fields v k s marked ibt)⟩ (by simp [stores])
    simpa [byteSize,(row v k s ibt marked).1] using hw
  have tail : ibt → read (queue m ws) (landing f k ibt) 16 = Mir.tailCode v k := by
    intro yes
    subst ibt
    exact wrote ⟨landing f k true,Mir.tailCode v k⟩ (by simp [stores])
  apply decide_eq_true
  change atFile f (queue m ws) k ibt = emitted v k s dynamic ibt marked
  simp only [atFile,emitted,entry,hdr,word,rel,got]
  by_cases yes : ibt = true
  · rw [ite_eq_left yes,tail yes,ite_eq_left yes]
  · rw [ite_eq_right yes,ite_eq_right yes]

end Relr.Dynamic.PltX86
