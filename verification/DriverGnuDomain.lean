import LinkReferenceSystemEquivalence

/-! A raw `on` for SystemEquivalentIfFor. Only the named files matter.
The byte checks bound a small ELF subset. They do not certify every
index or demand that parsing, resolution or the link succeed. -/
namespace LinkReference.Equivalence.DriverGnuDomain
open CoreLink Relr.Elf

abbrev inv := Invocation.driver "ld.bfd"

/-- A single ASCII filename. No leading dash, response marker or directory. -/
def path (p : String) : Bool :=
  p.utf8ByteSize ≤ 255 && p.endsWith ".o" && p.toList.head?.any Char.isAlphanum &&
    p.toList.all (fun c => c.isAlphanum || ['.', '_', '-'].contains c)

def argv (strip : Bool) (paths : List String) : List String :=
  ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"] ++ paths

private def named (b : ByteArray) (start size index : Nat) (s : String) : Bool :=
  index + s.length < size && bytes b (start + index + s.length) == 0 &&
    s.toList.zipIdx.all fun (c,i) => bytes b (start + index + i) == c.toNat

/-- Bound NOBITS too. Allow only ordinary code/data, ELF tables and
explicit-addend x86-64 PC32 relocations. Exclude TLS and IFUNC symbols. -/
def smallSection (b : ByteArray) (names length pos : Nat) : Bool :=
  let kind := number b (pos+4) 4
  let flags := number b (pos+8) 8
  let start := number b (pos+24) 8
  let size := number b (pos+32) 8
  let stride := number b (pos+56) 8
  let name := named b names length (number b pos 4)
  let records := size / 24
  size ≤ 65536 && number b (pos+48) 8 ≤ 4096 &&
    (kind == 8 || start + size ≤ b.size) &&
    match kind with
    | 0 => flags == 0 && size == 0
    | 1 => (flags == 6 && name ".text") || (flags == 3 && name ".data") ||
        (flags == 2 && name ".rodata")
    | 8 => flags == 3 && name ".bss"
    | 3 => flags == 0 && (name ".strtab" || name ".shstrtab")
    | 2 => size ≥ 24 && flags == 0 && name ".symtab" && stride == 24 && size % 24 == 0 &&
        records ≤ 256 && (List.range records).all fun i =>
          let p := start + 24*i
          bytes b (p+4) / 16 ≤ 2 && bytes b (p+4) % 16 ≤ 4 &&
            number b (p+6) 2 < 0xff00 && number b (p+16) 8 ≤ 65536
    | 4 => flags == 64 && name ".rela.text" && stride == 24 && size % 24 == 0 &&
        records ≤ 256 && (List.range records).all fun i => number b (start+24*i+8) 4 == 2
    | _ => false

def header (b : ByteArray) : Bool :=
  SystemLink.isElf b && bytes b 4 == 2 && bytes b 5 == 1 && bytes b 6 == 1 &&
    bytes b 7 == 0 && number b 16 2 == 1 && number b 18 2 == 62 && number b 20 4 == 1 &&
    !LinkReference.Command.slim b

/-- ELF64 little-endian ET_REL, EM_X86_64, no program headers.
Use the raw section directory even for a link that cannot resolve names. -/
def regular (b : ByteArray) : Bool :=
  let base := number b 40 8
  let count := number b 60 2
  let index := number b 62 2
  let table := base + 64*index
  let names := number b (table+24) 8
  let length := number b (table+32) 8
  64 ≤ b.size && b.size ≤ 1048576 && count ≤ 64 && header b && number b 32 8 == 0 &&
    number b 52 2 == 64 && number b 56 2 == 0 && number b 58 2 == 64 &&
    64 ≤ base && base + 64*count ≤ b.size && index < count &&
    number b (table+4) 4 == 3 && names + length ≤ b.size &&
    (List.range count).any (fun i => number b (base + 64*i + 4) 4 == 2) &&
    (List.range count).any (fun i => number b (base + 64*i + 4) 4 == 1) &&
    (List.range count).all fun i => smallSection b names length (base + 64*i)

def Direct (files : Files) (p : String) : Prop :=
  path p = true ∧ p.startsWith "@" = false ∧ files.known p = true ∧
    ∃ b, files.read p = some b ∧ regular b = true

/-- One to 64 file occurrences. No uniqueness condition on names or
definitions, and no premise on any output or on the selected job. -/
def Domain (files : Files) (args : List String) : Prop :=
  ∃ strip paths, args = argv strip paths ∧ paths ≠ [] ∧ paths.length ≤ 64 ∧
    ∀ p ∈ paths, Direct files p

variable {files : Files} {args : List String}

theorem profile (h : Domain files args) :
    inv.select args = .ok (⟨.bfd,false⟩,args) := by
  obtain ⟨s,ps,rfl,_⟩ := h
  rfl

theorem responseFree (h : Domain files args) : ∀ p ∈ args, p.startsWith "@" = false := by
  obtain ⟨s,ps,rfl,_,_,direct⟩ := h
  intro p hp
  rcases List.mem_append.mp hp with flag | file
  · have clean : (["-static"] ++ (if s then ["-s"] else []) ++
        ["-z","noexecstack","-o","out"]).all (fun w => !w.startsWith "@") = true := by
      cases s <;> decide +kernel
    simpa using List.all_eq_true.mp clean p flag
  · exact (direct p file).2.1

theorem bounded (h : Domain files args) : args.length ≤ 70 := by
  obtain ⟨s,ps,rfl,_,few,_⟩ := h
  cases s <;> simp [argv] <;> omega

theorem Direct.read {p : String} (h : Direct files p) :
    ∃ b, (Disk.read p : Snapshot _).run files = .ok b ∧ files.read p = some b ∧ regular b = true := by
  obtain ⟨_,_,known,b,read,small⟩ := h
  refine ⟨b,?_,read,small⟩
  change (if files.known p then (match files.read p with | some x => Except.ok x | none => _) else _) = _
  rw [ite_eq_left known,read]

private theorem runBind {α β : Type} (x : Snapshot α) (f : α → Snapshot β) (disk : Files) :
    (x >>= f).run disk = (x.run disk).bind (fun a => (f a).run disk) := rfl

/-- Direct input dispatch is independent of search flags. Preserve any
error from editing the object, even on a malformed section or symbol. -/
theorem dispatch {p : String} {b : ByteArray} (r : System.Reader) (mode : ScriptSource.Flags)
    (read : (Disk.read p : Snapshot _).run files = .ok b) (small : regular b = true) :
    (System.openInput r (.file p mode) : Snapshot _).run files =
      (SystemLink.Finish.edit r.finish r.options p false b).map SystemLink.Input.object := by
  have raw : header b = true := by
    simp only [regular,Bool.and_eq_true,and_assoc] at small
    exact small.2.2.2.1
  simp only [header,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',and_assoc] at raw
  obtain ⟨elf,_,little,_,_,kind,_,_,plain⟩ := raw
  have magic : number b 0 4 = 0x464c457f := eq_of_beq elf
  have compiled : (LinkReference.Command.compiled p b : Snapshot _).run files = .ok () := by
    unfold LinkReference.Command.compiled LinkReference.Command.isBitcode
    rw [magic,plain]
    rfl
  have ty : (Format.of b).number b 16 2 = 1 := by
    rw [Format.number_little,kind]
    simp [Format.of,little]
  unfold System.openInput System.Reader.object
  simp only [runBind,read,Except.bind,compiled,elf,ite_true,ty]
  cases e : SystemLink.Finish.edit r.finish r.options p false b <;> rfl

theorem Direct.openFile {p : String} (h : Direct files p) :
    ∃ b, b.size ≤ 1048576 ∧ number b 18 2 = 62 ∧ files.read p = some b ∧
      ∀ r mode, (System.openInput r (.file p mode) : Snapshot _).run files =
        (SystemLink.Finish.edit r.finish r.options p false b).map SystemLink.Input.object := by
  obtain ⟨b,disk,read,small⟩ := h.read
  have raw := small
  simp only [regular,header,Bool.and_eq_true,and_assoc,decide_eq_true_eq,beq_iff_eq] at raw
  obtain ⟨_,size,_,_,_,_,_,_,_,machine,_⟩ := raw
  exact ⟨b,size,machine,read,fun r mode => dispatch r mode disk small⟩

#print axioms Direct.openFile

/-- A response-free command has the same expansion on *any* snapshot,
including snapshots where every disk operation would fail. -/
theorem expandPlain (style : CoreLink.Command.Style) (fuel : Nat)
    (plain : ∀ p ∈ args, p.startsWith "@" = false) :
    (CoreLink.Command.expand style (fuel+1) args : Snapshot _) = pure args := by
  have chunks (f : String → Snapshot (List String))
      (single : ∀ p ∈ args, f p = pure [p]) (acc : List (List String)) :
      List.mapM.loop f args acc = pure (acc.reverse ++ args.map (fun p => [p])) := by
    clear plain
    induction args generalizing acc with
    | nil => simp [List.mapM.loop]
    | cons p ps ih =>
      rw [List.mapM.loop, single p (by simp)]
      change List.mapM.loop f ps ([p] :: acc) = _
      rw [ih (fun q h => single q (by simp [h]))]
      simp
  rw [CoreLink.Command.expand]
  unfold List.mapM
  rw [chunks]
  · simp only [List.reverse_nil, List.nil_append]
    change pure (f := Snapshot) (args.map (fun p => [p])).flatten = _
    rw [← List.flatMap_def, List.flatMap_singleton']
  · intro p hp
    rw [plain p hp]
    rfl

theorem expansion (h : Domain files args) :
    (inv.expand args : Snapshot _) = pure args := by
  unfold Invocation.expand
  rw [profile h]
  exact expandPlain .gnu 15 (responseFree h)

theorem gnuMatches (h : Domain files args) (j : LinkReference.Command.Job) :
    inv.Matches args j ↔ j.options.flavor = some .gnu := by
  rw [Invocation.matches_iff]
  unfold Invocation.agrees
  rw [profile h]
  change (j.options.flavor == some .gnu) = true ↔ _
  cases j.options.flavor with
  | none => decide
  | some f => cases f <;> decide

open LinkReference.Command in
/-- Retain the driver's post-parse guard and separate-file checks.
The parser receives exactly the original raw words with GNU defaults. -/
theorem interpret (h : Domain files args) :
    (inv.interpret args : Snapshot _) = (do
      let s ← Disk.lift (parse defaults args >>= State.finish)
      if s.job.given.contains "--flavor" then
        Disk.fail "--flavor must be the first option and may only be specified once"
      absent s.separate
      return s) := by
  rw [Invocation.interpret, profile h]
  change (do
    let words ← (CoreLink.Command.expand .gnu 16 args : Snapshot _)
    let s ← Disk.lift (parse defaults words >>= State.finish)
    if s.job.given.contains "--flavor" then
      Disk.fail "--flavor must be the first option and may only be specified once"
    absent s.separate
    return s) = _
  rw [expandPlain .gnu 15 (responseFree h)]
  rfl

#print axioms profile
#print axioms expansion
#print axioms interpret

end LinkReference.Equivalence.DriverGnuDomain
