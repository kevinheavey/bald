import LinkFinishPackage
import LinkFinishRelocs
import LinkEditNames
import LinkHash

/-! The finishing stage: take the image of either linker, replace its tables
and metadata, and name the result. The loaded bytes are those of the linker,
with the build ID as the only exception. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

/-! ## Build ID -/

/-- A static link carries the note in under a name that starts like this, because
its readers drop the build IDs of inputs. -/
def idCarrier := ".note.bald.build-id"

/-- An input can use such a name as well, so the note gets a longer one. -/
def carrierName (longest : Nat) : Name := ascii (idCarrier.pushn '.' (longest+1-idCarrier.length))

def idName := ".note.gnu.build-id"

/-- Like GNU ld and LLD, without padding behind an ID of another size than a multiple of four. -/
def idNote (n : Nat) : ByteArray :=
  .empty |> push 4 4 |> push 4 n |> push 4 3 |> push 4 0x554e47 |> (· ++ ⟨Array.replicate n 0⟩)

def BuildId.size : BuildId → Nat
  | .sha1 => 20
  | .md5 | .uuid => 16
  | .fast => 8
  | .bytes b => b.size

/-- An input object that holds only the note. -/
def idObject (name : Name) (machine flags n : Nat) : Object :=
  let b := idNote n
  {machine, flags, ident := 0,
   sections := #[{name, kind := 7, flags := 2, align := 4, stride := 0, size := b.size, data := b}],
   symbols := #[default]}

/-- The linker reads the note from this object. No relocation table is for it, and it has no names. -/
def noteReads (b : ByteArray) (n : Nat) : Bool :=
  match Objects.readInfoAs 8 1 b with
  | .error _ => false
  | .ok f => (f.symbols.all (·.sect == 0) && f.sections.all fun s => decide (s.index ≤ 1) || s.flags &&& 2 == 0 && s.kind != 17) &&
      (f.sections[1]?).any fun s => s.kind == 7 && s.flags == 2 && s.size == (idNote n).size && (tablesFor f s).isEmpty &&
      (List.range s.size).all fun i => bytes b (s.start+i) == bytes (idNote n) i

/-- Replace `new.size` bytes at `p`. -/
def stamp (b : ByteArray) (p : Nat) (new : ByteArray) : ByteArray :=
  b.extract 0 p ++ (new ++ b.extract (p+new.size) b.size)

theorem stamp_bytes {b new : ByteArray} {p i : Nat} (fits : p+new.size ≤ b.size)
    (apart : i < p ∨ p+new.size ≤ i) : (stamp b p new).data[i]? = b.data[i]? := by
  have size : b.size = b.data.size := rfl
  have width : new.size = new.data.size := rfl
  simp only [stamp,ByteArray.data_append,ByteArray.data_extract,Array.getElem?_append,Array.size_extract,
    Array.getElem?_extract]
  rw [size,width] at fits
  rw [width] at apart
  simp only [width,size]
  repeat' split
  all_goals first
    | omega
    | (congr 1; omega)
    | (rw [Array.getElem?_eq_none]; omega)
    | (symm; rw [Array.getElem?_eq_none]; omega)

/-- The position of the last note between `p` and `stop` for a build ID that is
still zero. The linker's own one comes after those of the inputs. -/
def noteIn (f : Format) (b : ByteArray) (stop : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, p =>
    if p+16 > stop then none else
    let owner := f.number b p 4
    let n := f.number b (p+4) 4
    -- Zeros can align the note of the next input.
    let later := noteIn f b stop fuel (if owner = 0 then p+4 else p+12+(owner+3)/4*4+(n+3)/4*4)
    -- The name is text, whatever the order of numbers.
    later <|> if owner == 4 && f.number b (p+8) 4 == 3 && number b (p+12) 4 == 0x554e47 && p+16+n ≤ stop &&
      (List.range n).all (fun i => bytes b (p+16+i) == 0) then some p else none

def Image.blank (x : Image) (r : Row) : Option Nat := noteIn x.format x.file (r.start+r.size) r.size r.start

/-- The section with the note under its official name. Neither linker copies the one of an input. -/
def Image.official (x : Image) : Option Row := x.rows.find? fun r => r.allocated && r.name == ascii idName

/-- The section that carries the note through a static link has the longest name of its kind. -/
def Image.carrier (x : Image) : Option Row :=
  x.rows.foldl (init := none) fun best r =>
    if r.allocated && hasPrefix r.name idCarrier && best.all (·.name.size < r.name.size) && (x.blank r).isSome then some r else best

/-- The descriptor of the build ID note. A script can put the note into a
section with others. -/
def Image.identity (x : Image) : Option (Nat × Nat) := do
  let r ← x.official <|> x.carrier <|> x.rows.find? fun r => r.allocated && r.kind == 7 && (x.blank r).isSome
  let p := (x.blank r).getD r.start
  let n := x.format.number x.file (p+4) 4
  guard (r.kind == 7 && p+16+n ≤ r.start+r.size)
  return (p+16,n)

/-- Other styles name the contents. A UUID has to come from the caller. -/
def BuildId.value (id : BuildId) (random b : ByteArray) : ByteArray :=
  match id with
  | .sha1 => LinkHash.sha1 b
  | .md5 => LinkHash.md5 b
  | .fast => (LinkHash.sha1 b).extract 0 8
  | .uuid =>
    let r := random.extract 0 16
    (r.set! 6 (r.get! 6 &&& 0x0f ||| 0x40)).set! 8 (r.get! 8 &&& 0x3f ||| 0x80)
  | .bytes b => b

/-! ## Sections -/

/-- Debug sections compress only if that makes them smaller. -/
def compressed (e : Extra) (f : Format := {}) : ResultOf Extra := do
  if !hasPrefix e.name ".debug" then return e
  let small ← LinkZlib.deflate e.data
  if small.size+f.compression ≥ e.data.size then return e
  let push := pushAs f
  let head := if f.word == 4 then .empty |> push 4 1 |> push 4 e.data.size |> push 4 (max 1 e.align)
    else .empty |> push 4 1 |> push 4 0 |> push 8 e.data.size |> push 8 (max 1 e.align)
  return {e with flags := e.flags+0x800, align := f.word, data := head ++ small}

/-- Labels that an assembler makes up. The second form is LoongArch's. -/
def temporary (n : Name) : Bool := hasPrefix n ".L" || hasPrefix n "L0\x01"

def keepSymbol (d : Discard) (s : Symbol) : Bool :=
  !s.isLocal || s.kind == 4 || (match d with
    | .nothing | .merged => true
    | .temporaries => !temporary s.name
    | .all => false)

/-- The null symbol always stays. -/
def Options.keeps (o : Options) (s : Symbol) : Bool :=
  keepSymbol o.discard s && o.retained.all fun names => s.name.isEmpty || names.contains s.name

/-- No other module can refer to a hidden definition. -/
def localized (s : Symbol) : Symbol :=
  if !s.isLocal && s.sect != 0 && s.hidden then {s with info := s.info%16} else s

/-- The name that has to become the official one. -/
def Image.renamed (x : Image) (o : Options) : Option Name :=
  if o.buildId.isNone || x.official.isSome then none else x.carrier.map (·.name)

def Row.rename (old : Option Name) (r : Row) : Row := if r.allocated && old.any (· == r.name) then {r with name := ascii idName} else r

structure Result where
  file : ByteArray
  /-- The end of the loaded part, and the build ID descriptor in it. -/
  cut : Nat
  identity : Option (Nat × Nat)

/-- The new sections, the first of which gets section index `first`. -/
def sections (x : Image) (o : Options) (inputs : Linked) (symbols : Array Symbol) (first : Nat) :
    ResultOf (List Extra) := do
  let debug ← if o.strip == .all then
      pure ((combine (← inputs.units.mapM Input.expanded) true).outputs.toList.map fun c =>
        ⟨c.name,c.kind,c.flags,c.align,if c.flags == 0 then 0 else c.stride,0,0,c.data⟩)
    else (·.map Prod.fst) <$> debugSections inputs (o.strip != .nothing)
  let debug ← if o.compress then debug.mapM (compressed · x.format) else pure debug
  if o.strip == .all then return debug
  let table := first+debug.length
  let kept := (symbols.filter o.keeps).map localized
  if !o.emitRelocs then return debug ++ symbolTables table (arrange kept) x.format
  -- The null symbol stays first. The section symbols follow it.
  let symbols := arrange (kept.extract 0 1 ++ sectionSymbols x first debug.length ++ kept.extract 1 kept.size)
  let rows ← emitted x inputs (·.wrap o.wrap) (o.strip != .nothing) symbols first
  let nameOf := fun i => if i < first then ((x.rows[i]?).map (·.name)).getD .empty else ((debug[i-first]?).map (·.name)).getD .empty
  return debug ++ symbolTables table symbols x.format ++ relocationTables nameOf table rows

/-- Fill in the build ID, which names every other byte of the file. -/
def Image.sealWith (x : Image) (id : Option BuildId) (random b : ByteArray) : ResultOf Result :=
  match id with
  | none => return ⟨b,x.cut,none⟩
  | some id => do
    let some (p,n) := x.identity | throw "missing build ID note"
    let value := id.value random b
    need (value.size == n && p+n ≤ x.cut && x.cut ≤ b.size) "invalid build ID note"
    return ⟨stamp b p value,x.cut,some (p,n)⟩

/-- With nothing to add, remove or name, the linker's own file stays as it is. -/
def Image.renew (x : Image) (old : Option Name) (extras : List Extra) : ResultOf ByteArray :=
  if extras.isEmpty && !x.rows.any (·.kind == 2) && old.isNone then .ok x.file
  else ({x with rows := x.rows.map (Row.rename old)} : Image).rebuild extras

theorem renew_loaded {x : Image} {old : Option Name} {es : List Extra} {b : ByteArray} (ok : x.renew old es = .ok b) :
    SameLoaded x.file b x.cut := by
  unfold Image.renew at ok
  split at ok
  · cases ok
    exact fun _ _ _ => rfl
  · exact rebuild_loaded (x := {x with rows := x.rows.map (Row.rename old)}) ok

/-- `linked` describes the placement of the inputs, as found by `recover`
or `recorded`, together with the symbols to publish. -/
def Image.finish (x : Image) (o : Options) (random : ByteArray)
    (linked : Linked × Array Symbol) : ResultOf Result := do
  let kept ← x.kept
  let extras ← sections x o linked.1 linked.2 kept.size
  let b ← x.renew (x.renamed o) extras
  x.sealWith o.buildId random b

/-- Everything the linker laid out is still in place. Only the location of
the section directory and the build ID differ. -/
theorem finish_loaded {x : Image} {o : Options} {random : ByteArray} {l : Linked × Array Symbol}
    {r : Result} (ok : x.finish o random l = .ok r) :
    r.cut = x.cut ∧ ∀ i < x.cut, ¬ directoryField x.format i →
      (∀ p n, r.identity = some (p,n) → i < p ∨ p+n ≤ i) → r.file.data[i]? = x.file.data[i]? := by
  unfold Image.finish at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨b,built,ok⟩ := bind_read ok
  have same := renew_loaded built
  unfold Image.sealWith at ok
  split at ok
  · simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst r
    exact ⟨rfl,fun i here other _ => same i here other⟩
  · split at ok
    · obtain ⟨_,fits,ok⟩ := bind_read ok
      have fits := checked fits
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fits
      simp only [pure,Except.pure,Except.ok.injEq] at ok
      subst r
      refine ⟨rfl,fun i here other apart => ?_⟩
      have away := apart _ _ rfl
      rw [stamp_bytes (by omega) (by omega)]
      exact same i here other
    · cases ok

/-! ## Checking a finished file -/

/-- Addresses and sizes of the loaded sections. -/
def placed (x : Image) : Array (Nat × Nat × Nat) :=
  (x.rows.filter (·.allocated)).map fun r => (r.addr,r.start,r.size)

/-- The candidate as the linker's own checks understand it: its loaded bytes
with our unfinished tables. A build ID that names our output reads as the
zeros which the linker reserved. A file with another layout stays as it is,
for the checks to say what is wrong with it. -/
def Result.reopen (r : Result) (original candidate : ByteArray) : ByteArray :=
  let same := match Image.read original, Image.read candidate with
    | .ok x, .ok y => y.cut == r.cut && placed x == placed y
    | _, _ => false
  if candidate.size < r.cut || r.cut < (Format.of candidate).header || !same then candidate else
  let b := restore original candidate r.cut
  match r.identity with
  | none => b
  | some (p,n) => if candidate.extract p (p+n) == r.file.extract p (p+n) then stamp b p ⟨Array.replicate n 0⟩ else b

/-- The same for a file without a build ID, given the linker's own image. -/
def unfinished (original candidate : ByteArray) : ByteArray :=
  match Image.read original with
  | .ok x => (⟨original,x.cut,none⟩ : Result).reopen original candidate
  | .error _ => candidate

/-- The rest of a finished file is a function of the inputs and options. -/
def Result.sameMetadata (r : Result) (candidate : ByteArray) : Bool :=
  let f := Format.of r.file
  let same := fun p q => candidate.extract p q == r.file.extract p q
  candidate.extract r.cut candidate.size == r.file.extract r.cut r.file.size &&
    same f.tableField (f.tableField+f.word) && same (f.header-4) f.header &&
    r.identity.all fun (p,n) => candidate.extract p (p+n) == r.file.extract p (p+n)

end LinkFinish
