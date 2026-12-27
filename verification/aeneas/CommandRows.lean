import CommandLetters
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings CommandSpelled
open LinkReference.Equivalence (unshared plugins)
namespace CommandComplete

/-- A word that the tables have as it is, without a value. -/
def direct (w : String) : Bool := isFile w || (scopes.lookup w).isSome || (sections.lookup w).isSome || (removals.lookup w).isSome ||
  (kinds.lookup w).isSome || (settings.lookup w).isSome || (requests.lookup w).isSome

theorem of_direct {w : String} (h : direct w = true) {raw ws : List String} (rest : Spelled raw ws) : Spelled (w::raw) (w::ws) := by
  have get {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a := Option.isSome_iff_exists.mp h
  simp only [direct,Bool.or_eq_true] at h
  obtain (((((h | h) | h) | h) | h) | h) | h := h
  · exact .file h rest
  · obtain ⟨_,e⟩ := get h; exact .scope e rest
  · obtain ⟨_,e⟩ := get h; exact .kept e rest
  · obtain ⟨_,e⟩ := get h; exact .removal e rest
  · obtain ⟨_,e⟩ := get h; exact .kind e rest
  · obtain ⟨_,e⟩ := get h; exact .setting e rest
  · obtain ⟨_,e⟩ := get h; exact .request e rest

/-- The claim leaves this option out. -/
def left (n : String) : Bool := unshared.contains ("--" ++ n)

/-- The words that the tables have as they are. -/
def words : List String := scopes.map (·.1) ++ sections.map (·.1) ++ removals.map (·.1) ++ kinds.map (·.1) ++ settings.map (·.1) ++ requests.map (·.1)

theorem found {α : Type} {l : List (String × α)} {w : String} (h : w ∈ l.map (·.1)) : (l.lookup w).isSome = true := by
  induction l with
  | nil => cases h
  | cons r l ih =>
    obtain ⟨k,v⟩ := r
    rw [List.lookup_cons]
    split
    · rfl
    · rename_i ne
      rcases List.mem_cons.mp h with rfl | h
      · simp at ne
      · exact ih h

theorem direct_of {w : String} (h : words.contains w = true) : direct w = true := by
  have h := List.contains_iff_mem.mp h
  simp only [words,List.mem_append] at h
  simp only [direct,Bool.or_eq_true]
  obtain ((((h | h) | h) | h) | h) | h := h <;> simp [found h]

/-- The names without a value that have a row for one dash. -/
def single : List String := firstSingles ++ negativeSingles ++ lastSingles

theorem twice_row {ns : List String} {n : String} (m : n ∈ ns) : (twice ns).lookup ("-" ++ n) = some ("--" ++ n) := by
  induction ns with
  | nil => cases m
  | cons k ns ih =>
    rw [twice,List.map_cons,List.lookup_cons]
    split
    · rename_i e
      have e := congrArg String.toList (beq_iff_eq.mp e)
      simp only [String.toList_append,List.append_cancel_left_eq] at e
      rw [String.toList_inj.mp e]
    · rename_i ne
      rcases List.mem_cons.mp m with rfl | m
      · simp at ne
      · exact ih m

theorem single_row {n : String} (m : n ∈ single) : dashes.lookup ("-" ++ n) = some ("--" ++ n) := by
  have := twice_row m
  rw [dashes,List.append_assoc,List.lookup_append,show twice (firstSingles ++ negativeSingles ++ lastSingles) = twice single from rfl,this]
  rfl

/-- All the earlier keys have a single dash. Check their second byte once. -/
private theorem long_lookup (n : String) : dashes.lookup ("--" ++ n) = flipped.lookup ("--" ++ n) := by
  let earlier := twice single ++ (aliases ++ twice valuedSingles)
  have once : ∀ r ∈ earlier, r.1.toByteArray.data.toList[1]? ≠ some '-'.toUInt8 := by
    unfold earlier
    decide +kernel
  have miss : earlier.lookup ("--" ++ n) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro r mem
    apply bne_iff_ne.mpr
    intro eq
    exact once r mem (by rw [← eq]; rfl)
  change (earlier ++ flipped).lookup _ = _
  rw [List.lookup_append,miss]
  rfl

theorem flip_rows : ∀ n ∈ flips, dashes.lookup ("--" ++ n) = some ("-" ++ n) := by
  simp only [long_lookup]
  decide +kernel

/- For positive membership checks, let the elaborator suggest indices instead
of comparing each name with every earlier string. The kernel checks the
entry at each index and the lengths, since zipWith truncates. -/
private def hit (xs : List String) (i : Nat) (s : String) : Bool :=
  xs[i]? == some s

private theorem hit_contains {xs : List String} {i : Nat} {s : String}
    (h : hit xs i s = true) : xs.contains s = true :=
  List.contains_iff_mem.mpr (List.mem_of_getElem? (beq_iff_eq.mp h))

private theorem checkRows {α β : Type} {xs : List α} {p : α → Bool}
    (positions : List β) (check : α → β → Bool)
    (valid : ∀ x i, check x i = true → p x = true)
    (size : xs.length = positions.length)
    (rows : (xs.zipWith check positions).all id = true) : xs.all p = true := by
  induction xs generalizing positions with
  | nil => rfl
  | cons x xs ih =>
    cases positions with
    | nil => cases size
    | cons i tail =>
      have both := Bool.and_eq_true_iff.mp rows
      exact Bool.and_eq_true_iff.mpr ⟨valid x i both.1, ih tail (Nat.succ.inj size) both.2⟩

/-- Every option without a value that the claim is about has its rows. -/
theorem lone_table : (lone.all fun n => n.length < 2 || n == "icf" || flips.contains n && words.contains ("-" ++ n) ||
    single.contains n && (words.contains ("--" ++ n) || left n) ||
    words.contains ("--" ++ n) && (split n || words.contains ("-" ++ n)) || left n) = true := by
  -- The two positions locate a spelling and its corresponding word,
  -- or the two direct spellings. An excluded name needs only the first.
  refine checkRows (β := Nat × Nat) (by_elab
    return Lean.toExpr <| lone.map fun n =>
      let long := "--" ++ n
      let short := "-" ++ n
      if left n then (unshared.idxOf long,0)
      else if flips.contains n then (flips.idxOf n,words.idxOf short)
      else if single.contains n then (single.idxOf n,words.idxOf long)
      else (words.idxOf long,words.idxOf short))
    (fun n ij =>
      hit single ij.1 n && hit words ij.2 ("--" ++ n) ||
      hit unshared ij.1 ("--" ++ n) ||
      hit flips ij.1 n && hit words ij.2 ("-" ++ n) ||
      hit words ij.1 ("--" ++ n) && (split n || hit words ij.2 ("-" ++ n)) ||
      n == "icf" || n.length < 2)
    ?_ (by decide +kernel) (by decide +kernel)
  intro n ij h
  delta left
  simp only [Bool.or_eq_true,Bool.and_eq_true] at h ⊢
  grind only [hit_contains]

theorem of_lone {n arg : String} {f} (m : n ∈ lone) (long : ¬ n.length < 2) (known : nullary n = some f) (fold : n ≠ "icf")
    (bare : ((valued n).isSome && !optionalValue.contains n) = false) (in_ : left n = false) (text : arg = "--" ++ n ∨ split n = false ∧ arg = "-" ++ n)
    {raw ws : List String} (rest : Spelled raw ws) : ∃ ws, Spelled (arg::raw) ws := by
  have row := List.all_eq_true.mp lone_table n m
  have flagged : flag ("--" ++ n) = true := by
    unfold flag
    rw [long_two]
    simp only [known,Option.isSome_some,Bool.true_and]
    cases v : valued n with
    | none => rfl
    | some _ => simpa [v] using bare
  simp only [in_,long,fold,decide_false,Bool.false_or,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,false_or] at row
  rcases row with (⟨a,b⟩ | ⟨a,b⟩) | ⟨a,b⟩
  · have a := List.contains_iff_mem.mp a
    have one := of_direct (direct_of b) rest
    rcases text with rfl | ⟨_,rfl⟩
    · exact ⟨_,.dashed (flip_rows n a) (fun _ => (flips_alike n a).2.1.trans flagged) one⟩
    · exact ⟨_,one⟩
  · have two := of_direct (direct_of b) rest
    rcases text with rfl | ⟨_,rfl⟩
    · exact ⟨_,two⟩
    · exact ⟨_,.dashed (single_row (List.contains_iff_mem.mp a)) (fun _ => flagged) two⟩
  · rcases text with rfl | ⟨free,rfl⟩
    · exact ⟨_,of_direct (direct_of a) rest⟩
    · rw [free,Bool.false_eq_true,false_or] at b
      exact ⟨_,of_direct (direct_of b) rest⟩

theorem letter_table : (shortNullary.all fun r => left r.2 || words.contains r.1) = true := by
  refine checkRows (β := Nat) (by_elab
    return Lean.toExpr <| shortNullary.map fun r =>
      if left r.2 then unshared.idxOf ("--" ++ r.2) else words.idxOf r.1)
    (fun r i => hit unshared i ("--" ++ r.2) || hit words i r.1)
    ?_ (by decide +kernel) (by decide +kernel)
  intro r i h
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp hit_contains hit_contains)

/-- Words that take any value from the next word. -/
def free (w : String) : Bool := (operands.lookup w).isSome || (names.lookup w).isSome || w == "-plugin" || runpaths.lookup w == some "--rpath"

theorem of_free {w : String} (h : free w = true) (x : String) {raw ws : List String} (rest : Spelled raw ws) : ∃ ws, Spelled (w::x::raw) ws := by
  simp only [free,Bool.or_eq_true,beq_iff_eq] at h
  obtain ((h | h) | h) | h := h
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h; exact ⟨_,.value e rest⟩
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h; exact ⟨_,.named e rest⟩
  · subst h; exact ⟨_,.plugin rest⟩
  · exact ⟨_,.runpath h rest⟩

/-- What a value has to be for the tables, if the reference takes it. -/
structure Fits (n x : String) : Prop where
  address : n ∈ ["image-base","Ttext-segment"] → ∃ a, hexadecimal x = .ok a
  asked : "--" ++ n ∈ askers → CommandRequests.fine ("--" ++ n) x
  chosen : (choices.lookup ("--" ++ n)).isSome = true → (choice ("--" ++ n) x).isSome = true ∨
    n = "build-id" ∧ ∃ y id, x = "0x" ++ y ∧ LinkFinish.hexBytes y = .ok id

/-- The names without a covered value: they need no case, because the reference refuses them (`--chroot` for GNU ld), or the claim has a condition about them. -/
def apart : List String := ["plugin-opt","Tldata-segment","Trodata-segment","chroot"]

/-- A word of the tables that takes the value of `n` from the next word. -/
def takes (n w : String) : Bool := free w || w == "--" ++ n && (askers.contains w || separate.contains w || bases.contains w) ||
  bases.contains w && ["image-base","Ttext-segment"].contains n

theorem of_takes {n w x : String} (h : takes n w = true) (fits : Fits n x) (plain : n ∈ ["image-base","Ttext-segment"] ∨ bases.contains w = false)
    (whole : separate.contains w = true → n ≠ "build-id")
    {raw ws : List String} (rest : Spelled raw ws) : ∃ ws, Spelled (w::x::raw) ws := by
  simp only [takes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  have base (is : bases.contains w = true) : ∃ ws, Spelled (w::x::raw) ws := by
    obtain ⟨a,read⟩ := fits.address (plain.resolve_right (by rw [is]; simp))
    exact ⟨_,.away (List.contains_iff_mem.mp is) read rest⟩
  obtain (h | ⟨rfl,(h | h) | h⟩) | ⟨h,_⟩ := h
  · exact of_free h x rest
  · have m := List.contains_iff_mem.mp h
    exact ⟨_,.asked m (fits.asked m) rest⟩
  · have m := List.contains_iff_mem.mp h
    have some_ : ∀ w ∈ separate, (choices.lookup w).isSome = true := by decide +kernel
    rcases fits.chosen (some_ _ m) with some_ | ⟨no,_⟩
    · obtain ⟨c,made⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨_,.divided made m rest⟩
    · exact (whole h no).elim
  · exact base h
  · exact base h

/-- The same for words with other dashes. -/
def next (n w : String) : Bool :=
  let c := (dashes.lookup w).getD w
  takes n c && (["image-base","Ttext-segment"].contains n || !bases.contains c) && (!separate.contains c || n != "build-id")

theorem of_next {n w x : String} (h : next n w = true) (fits : Fits n x) {raw ws : List String} (rest : Spelled raw ws) :
    ∃ ws, Spelled (w::x::raw) ws := by
  simp only [next,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  have main := of_takes h.1.1 fits (h.1.2.imp_left List.contains_iff_mem.mp) (fun e => h.2.resolve_left (by rw [e]; simp)) rest
  cases row : dashes.lookup w with
  | none => simpa only [row,Option.getD_none] using main
  | some v =>
    simp only [row,Option.getD_some] at main
    obtain ⟨ws,main⟩ := main
    exact ⟨ws,.dashed row nofun main⟩

/-- The options with a value that the claim is about. -/
def kept : List String :=
  ["gpsize","max-cache-size","hash-size","flto-partition","demangle","output","entry","undefined",
   "require-defined","defsym","unresolved-symbols","ignore-unresolved-symbol","filter","auxiliary","audit",
   "depaudit","image-base","Ttext-segment","architecture","format","oformat","init","fini","sysroot",
   "library-path","library","orphan-handling","z","m","dynamic-linker","I","rpath-link","soname",
   "just-symbols","rpath","version-script","dynamic-list","export-dynamic-symbol-list","export-dynamic-symbol",
   "hash-style","pack-dyn-relocs","build-id","sort-common","compress-debug-sections","wrap","exclude-libs","Map",
   "icf","keep-unique","trace-symbol","dependency-file","plugin"]

theorem kept_table : (valuing.all fun n => kept.contains n || apart.contains n || n == "script" || left n) = true := by
  refine checkRows (β := Nat) (by_elab
    return Lean.toExpr <| valuing.map fun n =>
      if left n then unshared.idxOf ("--" ++ n) else kept.idxOf n)
    (fun n i => hit kept i n || hit unshared i ("--" ++ n) || apart.contains n || n == "script")
    ?_ (by decide +kernel) (by decide +kernel)
  intro n i h
  delta left
  simp only [Bool.or_eq_true] at h ⊢
  grind only [hit_contains]

/-- A word of the tables that can have the value of `n` behind `=`. -/
def equal (n w : String) : Bool := joining.contains w || ["--just-symbols","-just-symbols","-plugin"].contains w ||
  w == "--" ++ n && (askers.contains w || (choices.lookup w).isSome) || bases.contains w && ["image-base","Ttext-segment"].contains n

theorem of_equal {n w x : String} (h : equal n w = true) (fits : Fits n x) (few : (w ++ "=" ++ x).toByteArray.size < 2^31)
    {raw ws : List String} (rest : Spelled raw ws) : ∃ ws, Spelled ((w ++ "=" ++ x)::raw) ws := by
  simp only [equal,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ((h | h) | ⟨rfl,h | h⟩) | ⟨h,k⟩ := h
  · have all : ∀ n ∈ joining, (names.lookup n).isSome = true ∨ (operands.lookup n).isSome = true ∧
        n ∈ ["--undefined","--output","--entry","--library-path","--library","--dynamic-linker","-dynamic-linker"] := by
      decide +kernel
    have m := List.contains_iff_mem.mp h
    rcases all _ m with some_ | ⟨some_,long⟩
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨_,.apart look m rest⟩
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨_,.long look long rest⟩
  · have m := List.contains_iff_mem.mp h
    by_cases p : w = "-plugin"
    · subst p; exact ⟨_,.plugged rest⟩
    · exact ⟨_,.running (by simpa [p] using m) few rest⟩
  · have m := List.contains_iff_mem.mp h
    exact ⟨_,.equal m (fits.asked m) rest⟩
  · rcases fits.chosen h with some_ | ⟨rfl,y,id,rfl,made⟩
    · obtain ⟨c,made⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨_,.choice made rest⟩
    · exact ⟨_,.identity made rest⟩
  · obtain ⟨a,read⟩ := fits.address (List.contains_iff_mem.mp k)
    exact ⟨_,.base (List.contains_iff_mem.mp h) read rest⟩

def joins (n w : String) : Bool := match dashes.lookup w with
  | none => equal n w
  | some v => equal n w || equal n v && (aliases.lookup w).isNone && pairs v

theorem of_joins {n w x : String} (h : joins n w = true) (fits : Fits n x) (few : x.toByteArray.size + 64 < 2^31) (short : w.toByteArray.size ≤ 60)
    {raw ws : List String} (rest : Spelled raw ws) : ∃ ws, Spelled ((w ++ "=" ++ x)::raw) ws := by
  have size {w : String} (short : w.toByteArray.size ≤ 60) : (w ++ "=" ++ x).toByteArray.size < 2^31 := by
    simp only [String.toByteArray_append,ByteArray.size_append,show "=".toByteArray.size = 1 by decide +kernel]
    omega
  unfold joins at h
  split at h
  · exact of_equal h fits (size short) rest
  · rename_i v row
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    rcases h with h | ⟨⟨h,none_⟩,pair⟩
    · exact of_equal h fits (size short) rest
    have all : ∀ r ∈ dashes, r.2.toByteArray.size ≤ 60 := by decide +kernel
    have few := size (all _ (lookup_mem row))
    obtain ⟨ws,main⟩ := of_equal h fits few rest
    exact ⟨ws,.joined row none_ pair few main⟩

-- The two checks follow the same dash lookups on the same list of options.
private theorem value_tables :
    (kept.all fun n => n.length < 2 || optionalValue.contains n || next n ("--" ++ n) && (split n || next n ("-" ++ n))) = true ∧
    (kept.all fun n => n.length < 2 || joins n ("--" ++ n) && (split n || joins n ("-" ++ n))) = true := by
  delta joins
  simp only [next,long_lookup]
  decide +kernel

theorem next_table : (kept.all fun n => n.length < 2 || optionalValue.contains n || next n ("--" ++ n) && (split n || next n ("-" ++ n))) = true :=
  value_tables.1

theorem joins_table : (kept.all fun n => n.length < 2 || joins n ("--" ++ n) && (split n || joins n ("-" ++ n))) = true :=
  value_tables.2

#print axioms of_lone
#print axioms of_next
#print axioms of_joins
end CommandComplete
