import PeLinkThreaded
import PeLinkImported
import PeLinkPieces

/-! Imports from libraries of the older kind, whose members are objects with pieces of the import table (`.idata$N`), as `dlltool` makes them for MinGW.
If the pieces of each DLL lie next to each other, the loader reads what the claim wants. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr
open Std (HashMap)

/-! ## Fields -/

private theorem computed {g : Reloc.Formula} (near : g = .rva ∨ g = .offset) {p : Reloc.Place} {t : Reloc.Target} {a : Int} {v : Nat} (h : t.rva+a = v) : Reloc.Formula.compute g p t a = .ok (v : Int) := by
  have : (0 : Int) ≤ v := by omega
  rcases near with rfl | rfl <;> simp [Reloc.Formula.compute,h,require,this,bind,Except.bind,pure,Except.pure]

/-- An address relative to the image that a 32-bit field asks for. Relocations of i386 have the second formula. -/
theorem holds_rva {x : Output} {a w v : Nat} {F : Field} {g : Reloc.Formula} {fit : Reloc.Fit} (near : g = .rva ∨ g = .offset) (rule : F.rule = ⟨g,.bytes 4 fit⟩)
    (h : F.Holds x a w) (value : F.target.rva+(F.rule.field.read F.old+F.addend) = v) (low : v < 2^32) : w = v := by
  have calls : F.calls? x a = none := by
    unfold Field.calls?
    rw [rule]
    rcases near with rfl | rfl <;> simp
  rcases h with h | ⟨h,_⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h,_⟩
  · unfold Reloc.Rule.apply Reloc.Rule.value at h
    rw [rule] at h value
    simp only [computed near (p := ⟨x.view.base,a+F.offset⟩) (t := F.target) (v := v) value,bind,Except.bind,Reloc.Field.write] at h
    split at h
    · rename_i out e
      split at e
      · cases e
      · cases e
        cases h
        unfold Reloc.low
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast low)]
        rfl
    · unfold Reloc.Rule.constant at h
      simp [Except.toOption] at h
  · rw [h] at rule; cases rule
  · rw [calls] at h; cases h
  · rw [calls] at h; cases h

private theorem value_append (xs ys : List Nat) : value (xs ++ ys) = value xs+256^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ]; rw [Nat.mul_add,Nat.add_assoc,Nat.mul_comm (256^xs.length) 256,Nat.mul_assoc]

theorem number_split (m : Mapped) (a n k : Nat) : m.number a (n+k) = m.number a n+256^n*m.number (a+n) k := by
  unfold Mapped.number
  have : Store.read m.byte a (n+k) = Store.read m.byte a n ++ Store.read m.byte (a+n) k := by
    simp [Store.read,List.range_add,Nat.add_assoc,Function.comp_def]
  rw [this,value_append]
  simp [Store.read]

section
variable {l : Link} {x : Output} {im : Image} {b : ByteArray}

/-- What the loader reads of the contents of a part. -/
theorem shown_mapped (sound : Sound b x.view) (bytes : x.bytes = b) {a size p n : Nat} {d : ByteArray} {r : Region} (h : x.Shows a size d r)
    (pos : 0 < n) (inside : p+n ≤ d.size) : (x.view.mapped b).Covers (a+p) n ∧ (x.view.mapped b).number (a+p) n = Elf.number d p n := by
  have whole : (x.view.mapped b).Covers a size := by
    have := h.region
    unfold Output.mapped at this
    rw [bytes] at this
    unfold Mapped.Covers
    rw [this]; rfl
  have fits := h.fits
  have part := covers_part whole (c := a+p) (k := n) (by omega) (by omega)
  refine ⟨part,?_⟩
  have := shown_number sound bytes h pos inside
  rw [PeLink.Memory.number_ok,number_agrees sound part] at this
  exact Option.some.inj this

/-- The field at `off` of section `s` asks for the address `v`, relative to the image. -/
structure Asks (l : Link) (im : Image) (f : Nat) (s : Section) (off v : Nat) (q : Fixup) (t : Thing) (o a w : Nat) (g : Reloc.Formula) (fit : Reloc.Fit) : Prop where
  near : g = .rva ∨ g = .offset
  field : q ∈ s.fixups.toList
  offset : q.offset = off
  does : l.rule? q = .ok (some ⟨g,.bytes 4 fit⟩)
  to : l.referent f q.target = .ok (.place t o)
  at_ : im.at t = some a
  free : l.lists f q = false
  old : CoreLink.field s.data off 4 = .ok w
  value : ((a+o : Nat) : Int)+q.addend+(Reloc.Field.bytes 4 fit).read w = v

/-- Section `n` of file `f` is at `a`, and `d` is what the file has there. -/
structure Stands (l : Link) (x : Output) (im : Image) (f n : Nat) (s : Section) (a : Nat) (d : ByteArray) : Prop where
  shows : ∃ r, x.Shows a s.size d r
  copied : Copied l x im f n s a d

theorem stands (contents : Contents l x im) {f n a : Nat} {s : Section} (hs : l.section? f n = some s) (ha : im.at (.part f n) = some a)
    (part : ((l.pointer? f n).any fun slot => im.at slot == some a) = false) (full : s.size ≠ 0) : ∃ d, Stands l x im f n s a d := by
  obtain ⟨s',hs',here,_⟩ := (contents f n a ha).resolve_left (by rw [part]; simp)
  cases hs.symm.trans hs'
  obtain ⟨r,d,shows,_,copied⟩ := here full
  exact ⟨d,⟨r,shows⟩,copied⟩

/-- **The loader finds the address there.** -/
theorem asked_number (sound : Sound b x.view) (bytes : x.bytes = b) (fresh : im.routes = {}) {f n a off v : Nat} {s : Section} {d : ByteArray} (h : Stands l x im f n s a d)
    {q : Fixup} {t : Thing} {o a' w : Nat} {g : Reloc.Formula} {fit : Reloc.Fit} (asks : Asks l im f s off v q t o a' w g fit) (low : v < 2^32) :
    (x.view.mapped b).Covers (a+off) 4 ∧ (x.view.mapped b).number (a+off) 4 = v := by
  obtain ⟨⟨r,shows⟩,copied⟩ := h
  obtain ⟨fs,hfs,_,_,holds⟩ := copied.fields
  obtain ⟨F,hF,here⟩ := filterMapM_mem hfs q asks.field
  obtain ⟨T,target,rva⟩ : ∃ T, l.target x im f q = .ok (T,none) ∧ T.rva = ((a'+o : Nat) : Int) := by
    unfold Link.target
    rw [asks.to]
    simp only [bind,Except.bind,reach_at fresh,asks.at_,Option.map_some,must,Option.elim]
    exact ⟨_,rfl,rfl⟩
  have old := asks.old
  rw [← asks.offset] at old
  simp only [asks.does,bind,Except.bind,asks.free,Bool.false_eq_true,ite_false,target,label,Except.mapError,Reloc.Field.width,old,pure,Except.pure,Except.ok.injEq] at hF
  obtain ⟨inside,held⟩ := holds _ (here _ hF.symm)
  dsimp only [Reloc.Field.width] at inside held
  rw [asks.offset] at inside held
  obtain ⟨covers,number⟩ := shown_mapped sound bytes shows (by decide : 0 < 4) inside
  refine ⟨covers,number.trans (holds_rva (v := v) asks.near rfl held ?_ low)⟩
  have := asks.value
  dsimp only
  rw [rva]
  omega

private theorem filterMapM_from {α β : Type} {f : α → Result (Option β)} : ∀ {xs : List α} {ys : List β}, xs.filterMapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y)
  | [], ys, h => by cases h; simp
  | x :: xs, ys, h => by
    rw [List.filterMapM_cons] at h
    obtain ⟨o,ho,h⟩ := bind_ok.mp h
    cases o with
    | none =>
      intro y mem
      obtain ⟨z,hz,is⟩ := filterMapM_from h y mem
      exact ⟨z,List.mem_cons_of_mem _ hz,is⟩
    | some u =>
      obtain ⟨zs,hz,h⟩ := bind_ok.mp h
      cases h
      intro y mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨x,by simp,ho⟩
      · obtain ⟨z,hz',is⟩ := filterMapM_from hz y mem
        exact ⟨z,List.mem_cons_of_mem _ hz',is⟩

/-- Bytes that no field covers are those of the input. -/
theorem kept_number (sound : Sound b x.view) (bytes : x.bytes = b) {f n a p k : Nat} {s : Section} {d : ByteArray} (h : Stands l x im f n s a d) (pos : 0 < k)
    (inside : p+k ≤ s.data.size) (plain : l.completed f n s = [])
    (free : ∀ q ∈ s.fixups.toList, ∀ r, l.rule? q = .ok (some r) → p+k ≤ q.offset ∨ q.offset+r.field.width ≤ p) :
    (x.view.mapped b).Covers (a+p) k ∧ (x.view.mapped b).number (a+p) k = Elf.number s.data p k := by
  obtain ⟨⟨r,shows⟩,copied⟩ := h
  obtain ⟨fs,hfs,same,_,_⟩ := copied.fields
  obtain ⟨covers,number⟩ := shown_mapped sound bytes shows pos (p := p) (by rw [copied.size]; exact inside)
  refine ⟨covers,number.trans ?_⟩
  unfold Elf.number Store.read
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have out : ∀ c ∈ fs.map (·.span) ++ l.completed f n s, p+i < c.1 ∨ c.1+c.2 ≤ p+i := by
    rw [plain,List.append_nil]
    intro c mem
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp mem
    obtain ⟨q,hq,is⟩ := filterMapM_from hfs F hF
    cases hr : l.rule? q with
    | error => rw [hr] at is; cases is
    | ok o =>
      cases o with
      | none => rw [hr] at is; cases is
      | some rule =>
        have := free q hq rule hr
        simp only [hr,bind,Except.bind] at is
        split at is
        · cases is
        · split at is
          · cases is
          · split at is
            · cases is
            · cases is
              dsimp only [Field.span]
              omega
  have one := wipe_outside _ d (p+i) out
  have two := wipe_outside _ s.data (p+i) out
  rw [same,two] at one
  unfold Elf.bytes
  have size := copied.size
  rw [dite_eq_left (by omega),dite_eq_left (by omega)]
  have hd : d.data[p+i]? = some d[p+i] := by rw [Array.getElem?_eq_getElem (by change p+i < d.size; omega)]; rfl
  have hs : s.data.data[p+i]? = some s.data[p+i] := by rw [Array.getElem?_eq_getElem (by change p+i < s.data.size; omega)]; rfl
  rw [hd,hs] at one
  exact congrArg UInt8.toNat (Option.some.inj one).symm

/-! ## Text -/

/-- The input has the text `t` at `p`, with the zero that ends it. -/
structure Worded (d : ByteArray) (p : Nat) (t : String) : Prop where
  inside : p+(t.length+1) ≤ d.size
  some_ : t ≠ ""
  free : 0 ∉ t.toList.map Char.toNat
  same : Store.read (Elf.bytes d) p (t.length+1) = t.toList.map Char.toNat ++ [0]

private theorem get_bytes {d : ByteArray} {i : Nat} (h : i < d.size) : Elf.bytes d i = (d.get! i).toNat := by
  unfold Elf.bytes
  rw [dite_eq_left h]
  change d.data[i].toNat = d.data[i]!.toNat
  rw [getElem!_pos d.data i h]

/-- What the claim reads as text is there, if a zero ends it inside the section. -/
theorem worded {d : ByteArray} {p : Nat} (some_ : p < findZero d p d.size) (ends : findZero d p d.size < d.size) : Worded d p (CoreLink.text d p d.size) := by
  have cut : min d.size (p+d.size) = d.size := by omega
  obtain ⟨low,_,free,stop⟩ := findZero_exact d (p := p) (stop := d.size) (by omega)
  have stop := stop ends
  generalize here : findZero d p d.size = z at some_ ends free stop low
  have is : (CoreLink.text d p d.size).toList.map Char.toNat = (List.range (z-p)).map fun i => Elf.bytes d (p+i) := by
    unfold CoreLink.text
    rw [cut]
    change letters (ofLetters _) = _
    rw [letters_exact (by simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt),here]
    have len : (d.extract p z).size = z-p := by rw [ByteArray.size_extract]; omega
    refine List.ext_getElem (by simp only [List.length_map,Array.length_toList,List.length_range]; exact len) fun i hi _ => ?_
    simp only [List.length_map,Array.length_toList] at hi
    have hi : i < z-p := by change i < (d.extract p z).size at hi; omega
    simp only [List.getElem_map,Array.getElem_toList,List.getElem_range]
    unfold Elf.bytes
    rw [dite_eq_left (by omega)]
    exact congrArg UInt8.toNat (ByteArray.getElem_extract (by omega))
  have size : (CoreLink.text d p d.size).length = z-p := by
    have := congrArg List.length is
    rw [← String.length_toList]
    simpa using this
  have nonzero : ∀ i < z-p, Elf.bytes d (p+i) ≠ 0 := by
    intro i lt h
    rw [get_bytes (by omega)] at h
    exact free (p+i) (by omega) (by omega) (UInt8.toNat_inj.mp h)
  refine ⟨by omega,fun e => ?_,fun mem => ?_,?_⟩
  · rw [e] at size; simp at size; omega
  · rw [is] at mem
    obtain ⟨i,hi,h⟩ := List.mem_map.mp mem
    exact nonzero i (List.mem_range.mp hi) h
  · rw [is,size]
    unfold Store.read
    rw [List.range_succ,List.map_append]
    have : Elf.bytes d (p+(z-p)) = 0 := by rw [show p+(z-p) = z by omega,get_bytes ends,stop]; decide
    rw [List.map_cons,List.map_nil,this]

/-- A section of an input that no relocation changes, and where the file has it. -/
structure Bare (l : Link) (im : Image) (f n : Nat) (s : Section) (a : Nat) : Prop where
  is : l.section? f n = some s
  at_ : im.at (.part f n) = some a
  part : ((l.pointer? f n).any fun slot => im.at slot == some a) = false
  full : s.size ≠ 0
  fields : s.fixups.size = 0
  done_ : l.completed f n s = []

private theorem Bare.number (sound : Sound b x.view) (bytes : x.bytes = b) (contents : Contents l x im) {f n a p k : Nat} {s : Section} (h : Bare l im f n s a)
    (pos : 0 < k) (inside : p+k ≤ s.data.size) : (x.view.mapped b).Covers (a+p) k ∧ (x.view.mapped b).number (a+p) k = Elf.number s.data p k := by
  obtain ⟨d,stands⟩ := stands contents h.is h.at_ h.part h.full
  refine kept_number sound bytes stands pos inside h.done_ fun q mem => ?_
  rw [Array.eq_empty_of_size_eq_zero h.fields] at mem
  simp at mem

/-- Text of the input is text for the loader. -/
theorem Bare.text (sound : Sound b x.view) (bytes : x.bytes = b) (contents : Contents l x im) {f n a p : Nat} {s : Section} {t : String} (h : Bare l im f n s a)
    (w : Worded s.data p t) : (x.view.mapped b).Text (a+p) t := by
  have inside := w.inside
  refine ⟨(h.number sound bytes contents (by omega) inside).1,w.some_,w.free,?_⟩
  rw [← w.same]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have one := (h.number sound bytes contents (p := p+i) (k := 1) (by decide) (by omega)).2
  have single (g : Nat → Nat) (c : Nat) : value (Store.read g c 1) = g c := by simp [Store.read,value,List.range_succ]
  unfold Mapped.number Elf.number at one
  rw [single,single] at one
  rw [Nat.add_assoc]
  exact one

/-- Some relocation of the section makes the field at `off` lead to `v`. -/
def Leads (l : Link) (im : Image) (f : Nat) (s : Section) (off v : Nat) : Prop := ∃ q t o a w g fit, Asks l im f s off v q t o a w g fit

/-- A name with its hint, in a section of an input that is at the address `v` or before. -/
def Hinted (l : Link) (im : Image) (v hint : Nat) (name : String) : Prop :=
  ∃ g m s a o, Bare l im g m s a ∧ v = a+o ∧ o+2 ≤ s.data.size ∧ Elf.number s.data o 2 = hint ∧ Worded s.data (o+2) name

/-- What a member has for its import in the lookup table (`.idata$4`). -/
structure Entry (l : Link) (x : Output) (im : Image) (f n : Nat) (s : Section) (a : Nat) (source : ImportName) : Prop where
  is : l.section? f n = some s
  at_ : im.at (.part f n) = some a
  part : ((l.pointer? f n).any fun slot => im.at slot == some a) = false
  full : s.size ≠ 0
  done_ : l.completed f n s = []
  size : s.data.size = x.view.machine.width
  /-- Fields are in the first four bytes. -/
  fields : ∀ q ∈ s.fixups.toList, ∀ r, l.rule? q = .ok (some r) → q.offset+r.field.width ≤ 4
  says : match source with
    | .ordinal k => s.fixups.size = 0 ∧ k < 65536 ∧ Elf.number s.data 0 x.view.machine.width = 2^(8*x.view.machine.width-1)+k
    | .named name hint => ∃ v, 0 < v ∧ v < 2^31 ∧ Leads l im f s 0 v ∧ (x.view.machine.width = 8 → Elf.number s.data 4 4 = 0) ∧ Hinted l im v hint name

private theorem widths (m : Machine) : m.width = 4 ∨ m.width = 8 := by cases m <;> decide

/-- **The loader reads the member's import.** -/
theorem Entry.wants (sound : Sound b x.view) (bytes : x.bytes = b) (fresh : im.routes = {}) (contents : Contents l x im) {f n a : Nat} {s : Section} {source : ImportName}
    (h : Entry l x im f n s a source) : Wants (x.view.mapped b) x.view.machine.width a source ∧ (x.view.mapped b).number a x.view.machine.width ≠ 0 := by
  have says := h.says
  cases source with
  | ordinal k =>
    obtain ⟨none_,low,value⟩ := says
    have bare : Bare l im f n s a := ⟨h.is,h.at_,h.part,h.full,none_,h.done_⟩
    obtain ⟨covers,number⟩ := bare.number sound bytes contents (p := 0) (k := x.view.machine.width) (by rcases widths x.view.machine with e | e <;> omega) (by rw [h.size]; omega)
    rw [Nat.add_zero] at covers number
    refine ⟨⟨covers,low,number.trans value⟩,?_⟩
    rw [number,value]
    have := Nat.two_pow_pos (8*x.view.machine.width-1)
    omega
  | named name hint =>
    obtain ⟨v,pos,low,⟨q,t,o,a',w,_,fit,asks⟩,high,g,m,s',a6,o6,bare,rfl,inside,hint_,worded_⟩ := says
    obtain ⟨d,stands⟩ := stands contents h.is h.at_ h.part h.full
    obtain ⟨covers,number⟩ := asked_number sound bytes fresh stands asks (by omega)
    rw [Nat.add_zero] at covers number
    obtain ⟨hint_at,hint_is⟩ := bare.number sound bytes contents (p := o6) (k := 2) (by decide) inside
    have text := bare.text sound bytes contents worded_
    rw [← Nat.add_assoc] at text
    have whole : (x.view.mapped b).Covers a x.view.machine.width ∧ (x.view.mapped b).number a x.view.machine.width = a6+o6 := by
      rcases widths x.view.machine with e | e
      · rw [e]; exact ⟨covers,number⟩
      · rw [e]
        have upper := (kept_number sound bytes stands (p := 4) (k := 4) (by decide) (by rw [h.size,e]; decide) h.done_ fun q mem r hr => .inr (h.fields q mem r hr)).2
        have split_ := number_split (x.view.mapped b) a 4 4
        rw [number,upper,high e] at split_
        refine ⟨?_,by simpa using split_⟩
        have size := (stands.copied.size.trans h.size).trans e
        obtain ⟨r,shows⟩ := stands.shows
        have := (shown_mapped sound bytes shows (p := 0) (n := 8) (by decide) (by omega)).1
        simpa using this
    obtain ⟨covers,number⟩ := whole
    refine ⟨⟨covers,?_⟩,by omega⟩
    dsimp only
    rw [number]
    have : 2^31 ≤ 2^(8*x.view.machine.width-1) := Nat.pow_le_pow_right (by decide) (by rcases widths x.view.machine with e | e <;> omega)
    exact ⟨by omega,hint_at,(hint_is.trans hint_).symm,text⟩

/-- **The pieces of a DLL**: a row at `a` (`.idata$2`), the DLL's name (`.idata$7`), and one entry for each import (`.idata$4`), next to each other. -/
structure Pieces (l : Link) (x : Output) (im : Image) (b : ByteArray) (a : Nat) (library : String) (first : Nat) (names : List ImportName) : Prop where
  row : ∃ g n s p v g' m s' a' o, l.section? g n = some s ∧ im.at (.part g n) = some a ∧ ((l.pointer? g n).any fun slot => im.at slot == some a) = false ∧ s.size ≠ 0 ∧
    Leads l im g s 0 p ∧ Leads l im g s 12 v ∧ Leads l im g s 16 first ∧ 0 < p ∧ p < 2^32 ∧ v < 2^32 ∧ first < 2^32 ∧
    Bare l im g' m s' a' ∧ v = a'+o ∧ Worded s'.data o library ∧
    (∀ (k : Nat) source, names[k]? = some source → ∃ f n s, Entry l x im f n s (p+x.view.machine.width*k) source) ∧
    Ended (x.view.mapped b) x.view.machine.width (p+x.view.machine.width*names.length)

/-- **The loader has the DLL with these imports.** -/
theorem Pieces.offered (sound : Sound b x.view) (bytes : x.bytes = b) (fresh : im.routes = {}) (contents : Contents l x im) {a first : Nat} {library : String}
    {names : List ImportName} (h : Pieces l x im b a library first names) :
    Offered (x.view.mapped b) x.view.machine.width a library first names ∧ (x.view.mapped b).number a 20 ≠ 0 := by
  obtain ⟨g,n,s,p,v,g',m,s',a',o,hs,ha,part,full,⟨_,_,_,_,_,_,_,one⟩,⟨_,_,_,_,_,_,_,two⟩,⟨_,_,_,_,_,_,_,three⟩,pos,p_low,v_low,first_low,bare,rfl,worded_,entries,stop⟩ := h.row
  obtain ⟨d,stands⟩ := stands contents hs ha part full
  have e0 := (asked_number sound bytes fresh stands one p_low).2
  have e1 := (asked_number sound bytes fresh stands two v_low).2
  have e2 := (asked_number sound bytes fresh stands three first_low).2
  rw [Nat.add_zero] at e0
  refine ⟨⟨by omega,by rw [e1]; exact bare.text sound bytes contents worded_,e2,fun k source at_ => ?_,by rw [e0]; exact stop⟩,?_⟩
  · rw [e0]
    obtain ⟨f,n,s,entry⟩ := entries k source at_
    exact entry.wants sound bytes fresh contents
  · rw [number_split _ a 4 16,e0]
    omega

/-! ## The stage -/

/-- The import directory of a file: a row for each of `all`, with the DLL, its first slot and what it imports, and no DLL that is loaded late. A row can be one
of `Pieces`, or one that the linker made from import records and put behind those. -/
structure Older (x : Output) (b : ByteArray) (all : List (String × Nat × List ImportName)) : Prop where
  there : x.view.directory 1 ≠ (0,0)
  rows : ∀ (k : Nat) r, all[k]? = some r → Offered (x.view.mapped b) x.view.machine.width ((x.view.directory 1).1+20*k) r.1 r.2.1 r.2.2 ∧
    (x.view.mapped b).number ((x.view.directory 1).1+20*k) 20 ≠ 0
  stop : Ended (x.view.mapped b) 20 ((x.view.directory 1).1+20*all.length) ∧
    (x.view.directory 1).1+20*all.length+20 ≤ (x.view.directory 1).1+(x.view.directory 1).2
  soon : x.view.directory 13 = (0,0)

theorem Older.view (sound : Sound b x.view) {all : List (String × Nat × List ImportName)} (h : Older x b all) :
    x.view.imports.toList = all.map fun r => offer x.view.machine.width r.1 r.2.1 r.2.2 := by
  obtain ⟨now,later,is,_,one,two⟩ := sound.imports
  have none_ : later = [] := by
    unfold Listed at two
    rwa [ite_eq_left h.soon] at two
  rw [is,none_,List.map_nil,List.append_nil]
  exact one.offered h.there h.rows h.stop

private theorem offered_slot {w first k : Nat} {library : String} {names : List ImportName} {source : ImportName} (h : names[k]? = some source) :
    (first+w*k,source) ∈ (offer w library first names).slots := by
  refine Array.mem_toList_iff.mp ?_
  unfold offer
  exact List.mem_map.mpr ⟨(source,k),by rw [List.mem_zipIdx_iff_getElem?]; exact h,rfl⟩

private theorem slot_offered {w first : Nat} {library : String} {names : List ImportName} {s : Nat × ImportName} (h : s ∈ (offer w library first names).slots) :
    s.2 ∈ names := by
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp (Array.mem_toList_iff.mpr h)
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)

private theorem keyed {α : Type} {key : α → Nat} {w : Nat} (pos : 0 < w) {xs : List α} (h : ((xs.map key).map (·,w)).Pairwise Apart) {p q : α} (hp : p ∈ xs) (hq : q ∈ xs)
    (same : key p = key q) : p = q := by
  rw [List.pairwise_map,List.pairwise_map] at h
  rw [List.pairwise_iff_getElem] at h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hq
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have := h i j hi hj lt; simp only [Apart,same] at this; omega
  · rfl
  · have := h j i hj hi gt; simp only [Apart,same] at this; omega

/-- **The stage for imports, with libraries of the older kind.** `slots` says that Bald gives each member's slot (`.idata$5`) the place that its entry has in the
lookup table, and `from_` that nothing else is imported. -/
theorem older_imported {r : Runtime} {all : List (String × Nat × List ImportName)} (sound : Sound b x.view) (read : output b x.view r = .ok x) (h : Older x b all)
    (now : ∀ r ∈ all, l.options.delayed.contains r.1.toLower = false)
    (from_ : ∀ r ∈ all, r.2.2 ≠ [] ∧ ∀ source ∈ r.2.2, (r.1.toLower,source) ∈ l.sources)
    (slots : ∀ f n a, im.at (.slot f n) = some a → ∃ r ∈ all, ∃ (k : Nat) (source : ImportName), r.2.2[k]? = some source ∧ a = r.2.1+x.view.machine.width*k ∧
      l.slotOf f n = some (r.1.toLower,source))
    (jumps : ∀ f a, im.at (.jump f) = some a → ∃ slot, im.at (.slot f 0) = some slot ∧ x.through a = some slot) : Imported l x im := by
  have view := h.view sound
  have early : ∀ i ∈ x.view.imports.toList, i.delayed = false := by
    intro i mem
    rw [view] at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  -- No two entries are for one address.
  have single : ∀ i ∈ x.view.imports.toList, ∀ s ∈ i.slots, ∀ j ∈ x.view.imports.toList, ∀ t ∈ j.slots, s.1 = t.1 →
      (i.library.toLower,i.delayed,s.2) = (j.library.toLower,j.delayed,t.2) := by
    intro i hi s hs j hj t ht same
    have apart := sound.slots
    unfold View.pointers View.slots at apart
    rw [List.filter_eq_self.mpr fun i hi => by simp [early i hi],List.map_append,List.map_append,List.append_assoc] at apart
    have apart := (List.pairwise_append.mp apart).1
    have flat : (x.view.imports.toList.flatMap fun i => i.slots.toList.map (·.1)) =
        (x.view.imports.toList.flatMap fun i => i.slots.toList.map fun s => (s.1,i.library.toLower,i.delayed,s.2)).map (·.1) := by
      simp [List.map_flatMap,Function.comp_def]
    rw [flat] at apart
    have wide : 0 < x.view.machine.width := by rcases widths x.view.machine with e | e <;> omega
    have := keyed wide apart (p := (s.1,i.library.toLower,i.delayed,s.2)) (q := (t.1,j.library.toLower,j.delayed,t.2))
      (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨s,Array.mem_toList_iff.mpr hs,rfl⟩⟩)
      (List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨t,Array.mem_toList_iff.mpr ht,rfl⟩⟩) same
    exact congrArg Prod.snd this
  refine ⟨fun f n a here => ?_,jumps,fun m hm => ?_⟩
  · obtain ⟨r',mem,k,source,at_,rfl,is⟩ := slots f n a here
    have there : offer x.view.machine.width r'.1 r'.2.1 r'.2.2 ∈ x.view.imports.toList := by rw [view]; exact List.mem_map_of_mem mem
    have entry := offered_slot (w := x.view.machine.width) (first := r'.2.1) (library := r'.1) at_
    have found := output_imports read there entry fun i hi s hs same => single i hi s hs _ there _ entry same
    have soon := now r' mem
    refine ⟨_,_,is,?_,fun late => by rw [soon] at late; cases late⟩
    rw [found]
    have : sameSource false source source = true := by cases source <;> simp [sameSource]
    simp only [Option.any_some,offer,soon,this,beq_self_eq_true,Bool.and_true]
  · rw [view] at hm
    obtain ⟨r',mem,rfl⟩ := List.mem_map.mp hm
    obtain ⟨some_,offered⟩ := from_ r' mem
    obtain ⟨source,has⟩ := List.exists_mem_of_ne_nil _ some_
    refine ⟨(now r' mem).symm,⟨_,offered source has,rfl⟩,fun s hs => ⟨_,offered s.2 (slot_offered (Array.mem_toList_iff.mp hs)),rfl,?_⟩⟩
    cases s.2 <;> simp [sameSource,offer]

#print axioms Pieces.offered
#print axioms older_imported
end
end PeLink.Meaning
