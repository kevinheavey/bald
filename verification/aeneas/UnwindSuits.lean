import MachoLinkCompact
import UnwindHeld

/-! `Suits` asks that Bald's compact records say what the claim reads in the objects. This follows from what reading, cutting and layout prove of each object. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write
open bald_macho_types (RelocationInfo)
open bald_macho_input (MachoObject MachoSection)
open MachoLink (Function ObjectFile Section Pieces)
open MachoLink.Meaning (Link Seen Image)
open MachoLink.Bald (Held Parts Goes Which Pointers Object Sits goes_iff)
open UnwindFields (Went Leads Elsewhere external number)
open UnwindPerson (Keyed)
open UnwindObject UnwindWhole UnwindFits UnwindHeld
open PartialLoop (bound)
open UnwindFinish (step_eq)
namespace UnwindSuits

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- Pieces that the compact records of a file point to. -/
def Wanted (l : Link) (file : Nat) (f : ObjectFile) (j : Nat) : Prop := ∃ p ∈ f.sections, MachoLink.isUnwind p = true ∧ ∃ i s v off, p.Points f i s v ∧ l.pieces.locate l.job.resolved file s v = some (j,off)

/-- **What is known of object `o`**, which is `m` in the Rust and file `file` of the link. -/
structure Known (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) (o : Std.Usize) (m : MachoObject) (file : Nat) (f : ObjectFile) (h : Held) (allowed : Nat → Nat → Prop) (b : Parts) : Prop where
  object : Object l.job.resolved l.pieces file f h allowed b
  means : Means m b
  /-- Bald keeps each section of compact records in one piece. -/
  one : ∀ (n : Nat) sec, m.sections.val[n]? = some sec → IsCompact sec → ∃ (k : Nat) (p : Section), f.sections[k]? = some p ∧ MachoLink.isUnwind p = true ∧ b.pieces[k]? = some [(0,p.size,n)]
  back : ∀ (k : Nat) (p : Section), f.sections[k]? = some p → MachoLink.isUnwind p = true → ∃ (n : Nat) (sec : MachoSection), m.sections.val[n]? = some sec ∧ IsCompact sec ∧ b.pieces[k]? = some [(0,p.size,n)]
  pointers : ∀ sec ∈ m.sections.val, IsCompact sec → Pointers (sec.relocs.val.map recordOf)
  /-- A pointer to a symbol has no number of its own. -/
  bare : ∀ (n k : Nat) sec (p : Section), m.sections.val[n]? = some sec → IsCompact sec → f.sections[k]? = some p → b.pieces[k]? = some [(0,p.size,n)] →
    ∀ r ∈ sec.relocs.val.map recordOf, r.external = true → CoreLink.field p.data r.offset 8 = .ok 0
  tidy : ∀ q ∈ f.sections, MachoLink.isUnwind q = true → l.pieces.Tidy l.job.resolved file f q
  once : l.pieces.Once l.job.resolved file f
  /-- The two records of a function agree about its length. -/
  agree : ∀ (p : Section) (r : Nat) (y g : Function), p ∈ f.sections → MachoLink.isUnwind p = true → r < p.size/32 → l.pieces.Says l.job.resolved file f p (32*r) y → (∃ z ∈ f.frames, l.pieces.readFrame l.job.resolved file f z = .ok g) →
    g.place = y.place → g.length = y.length
  sits : ∀ id : bald_macho_ids.ObjectId, UScalar.val id = o.val → Sits l.pieces im.at file b (went inputs.out_secs inputs.placements id) (Wanted l file f)
  /-- The image has the code and the table of a record that stays, if Bald leads there. -/
  kept : ∀ (self : CuResolver) (n k : Nat) sec (p : Section) (r i s v j off t : Nat), m.sections.val[n]? = some sec → IsCompact sec → f.sections[k]? = some p → b.pieces[k]? = some [(0,p.size,n)] →
    IsFor self inputs o sec → r < sec.size.val/32 → ¬ Drops inputs o (sec,r) → i = 32*r ∨ i = 32*r+24 → p.Points f i s v → l.pieces.locate l.job.resolved file s v = some (j,off) →
    inputs.base.val ≤ t → Leads self i t → (im.at j).isSome = true
  /-- The cells of personality functions, for records that the claim uses. -/
  cells : ∀ (self : CuResolver) (n k : Nat) (sec : MachoSection) (r j : Nat) (p : Section) (y : MachoLink.Fixup) (g : Function), g ∈ l.pieces.functions → l.pieces.Says l.job.resolved file f p (32*r) g → m.sections.val[n]? = some sec → IsCompact sec → f.sections[k]? = some p →
    b.pieces[k]? = some [(0,p.size,n)] → IsFor self inputs o sec → r < sec.size.val/32 → ¬ Drops inputs o (sec,r) → p.at (32*r+16) = some y →
    y.target = .symbol j → ∀ key, Keyed σ self inputs.object_names (32*r+16) key → ∃ n s, std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_macho_names.SymbolKey)
      bald_macho_names.SymbolKey.Insts.CoreCmpEq inputs.personality_indices key = ok (some n) ∧ (key,n) ∈ inputs.personality_indices.entries ∧ UnwindNames.Slot inputs.imports key s ∧
        l.Cell x im (l.job.resolved.referent file j) s.val

/-- **What is known of all objects.** -/
structure Linked (σ : Type) [Foreign σ] (l : Link) (x : Seen) (im : Image) (inputs : UnwindInfoInputs) : Prop where
  pieces : Pieces.make l.job.resolved = .ok l.pieces
  few : inputs.objects.val.length < 2^32
  arch : UnwindRecord.dwarf inputs.arch = MachoLink.dwarfMode l.job.arch
  /-- Bald may have objects of its own, but these have no compact records. -/
  files : ∀ (o : Std.Usize) m, inputs.objects.val[o.val]? = some m → ∀ sec ∈ m.sections.val, IsCompact sec → 0 < sec.size.val/32 → ∃ file f h allowed b, Known σ l x im inputs o m file f h allowed b
  /-- Only files that the Lean linker makes have no object, and those have no compact records. -/
  all : ∀ (file : Nat) (f : ObjectFile), l.job.resolved.files[file]? = some f → ∀ q ∈ f.sections, MachoLink.isUnwind q = true → 0 < q.size/32 → ∃ (o : Std.Usize) (m : MachoObject) (h : Held) (allowed : Nat → Nat → Prop) (b : Parts), inputs.objects.val[o.val]? = some m ∧
    Known σ l x im inputs o m file f h allowed b
  tidy : ∀ (file : Nat) (f : ObjectFile), l.job.resolved.files[file]? = some f → ∀ q ∈ f.sections, MachoLink.isUnwind q = true → f.arch = l.job.arch ∧ l.pieces.Tidy l.job.resolved file f q
  /-- The image starts at its base. -/
  above : ∀ (i c : Nat), im.at i = some c → inputs.base.val ≤ c
  /-- A record that Bald leaves out, since its function is merged into another one, has an equal one that stays. -/
  merged : ∀ (o : Std.Usize) (r : MachoSection × Nat) (self : CuResolver) (i : Std.Usize) (f : Function) (start : Nat), Lists inputs o r → IsFor self inputs o r.1 → i.val = 32*r.2 →
    CuResolver.is_folded self inputs.folds i = ok true → f ∈ l.pieces.functions → im.spot (f.piece,f.offset) = some start → (∀ t, inputs.base.val ≤ t → Leads self (32*r.2) t → t = start) →
    ∃ o r, Lists inputs o r ∧ ¬ Drops inputs o r ∧ ∀ self, IsFor self inputs o r.1 → ∀ t, inputs.base.val ≤ t → Leads self (32*r.2) t → t = start

theorem listed_iff {inputs : UnwindInfoInputs} {o : Std.Usize} {r : MachoSection × Nat} : Lists inputs o r ↔ ∃ (m : MachoObject) (n : Nat), inputs.objects.val[o.val]? = some m ∧ m.sections.val[n]? = some r.1 ∧
    IsCompact r.1 ∧ r.2 < r.1.size.val/32 := by
  have index : ∀ m, Slice.index_usize inputs.objects o = ok m ↔ inputs.objects.val[o.val]? = some m := fun m => by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq]
    cases e : inputs.objects.val[o.val]? <;> simp
  unfold Lists records recordsOf count
  constructor
  · rintro ⟨m,hm,mem⟩
    obtain ⟨sec,ms,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨ms,compact⟩ := List.mem_filter.mp ms
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp ms
    exact ⟨m,n,(index m).mp hm,List.getElem?_eq_getElem hn,by simpa using compact,by simpa using hj⟩
  · rintro ⟨m,n,hm,hn,compact,hj⟩
    exact ⟨m,(index m).mpr hm,List.mem_flatMap.mpr ⟨r.1,List.mem_filter.mpr ⟨List.mem_of_getElem? hn,by simpa using compact⟩,List.mem_map.mpr ⟨r.2,by simpa using hj,rfl⟩⟩⟩

/-- A number of 4 bytes is the one that the Lean linker reads. -/
theorem word_field {d : Slice Std.U8} {j : Std.Usize} {n : Std.U32} (h : bald_binary_read.read_u32_le d j = ok (some n)) : CoreLink.field (LinkBytes.bytes d.val) j.val 4 = .ok n.val := by
  obtain ⟨o,run,is⟩ := UnwindPad.read_run d j
  rw [h] at run
  cases ParFold.same run
  obtain ⟨fits,value⟩ := is
  unfold CoreLink.field
  rw [ite_eq_left (by simpa using fits)]
  have := UnwindFrames.number_word (UnwindFrames.Holds.own d.val) j.val fits
  rw [Nat.zero_add] at this
  rw [this,value]

/-- One compact section, seen from both sides. -/
structure Facts (c : CuResolver) (sec : MachoSection) (f : ObjectFile) (b : Parts) (n k : Nat) (p : Section) : Prop where
  section_ : f.sections[k]? = some p
  unwind : MachoLink.isUnwind p = true
  piece : b.pieces[k]? = some [(0,p.size,n)]
  size : p.size = sec.size.val
  data : p.data = LinkBytes.bytes c.bytes.val
  records : b.held.records[n]? = some (sec.relocs.val.map recordOf)

theorem facts {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} {o : Std.Usize} {m : MachoObject} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {b : Parts} {self : CuResolver} {sec : MachoSection}
    (known : Known σ l x im inputs o m file f h allowed b) (object : inputs.objects.val[o.val]? = some m) (is : IsFor self inputs o sec) {n k : Nat} {p : Section} (at_ : m.sections.val[n]? = some sec)
    (hp : f.sections[k]? = some p) (unwind : MachoLink.isUnwind p = true) (piece : b.pieces[k]? = some [(0,p.size,n)]) : Facts self sec f b n k p := by
  have o' := known.object
  have lt : k < h.sections.length := by rw [← o'.means.count]; exact (Array.getElem?_eq_some_iff.mp hp).1
  have hs := List.getElem?_eq_getElem lt
  have ss := o'.means.sections k _ p hs hp
  obtain ⟨q,hq,part⟩ := o'.cut.parts k _ _ hs piece _ List.mem_cons_self
  simp only at hq part
  obtain ⟨-,size,data⟩ := (known.means.sections n).2 sec q at_ hq
  obtain ⟨m',hm',bytes_⟩ := IsFor.bytes (self := self) is
  have : m' = m := by simp only [Slice.index_usize,Slice.getElem?_Usize_eq,object,ok.injEq] at hm'; exact hm'.symm
  subst this
  have plain := (known.tidy p (Array.mem_of_getElem? hp) unwind).plain
  have full : MachoLink.Read.zeroFilled p.flags = false := by simp [MachoLink.Read.zeroFilled,plain]
  have sized := (o'.well.sections p (Array.mem_of_getElem? hp)).2.1
  rw [full] at sized
  have not : ¬ MachoLink.Bald.debug p := by
    intro d
    simp only [MachoLink.isUnwind,Bool.and_eq_true,beq_iff_eq] at unwind
    rw [MachoLink.Bald.debug,unwind.1] at d; exact absurd d (by decide)
  have is_ := part.data
  rw [← ss.flags,full,← ss.data fun b => not b.1] at is_
  have whole : p.data.extract 0 p.size = p.data := by rw [← show p.data.size = p.size from sized]; simp
  refine ⟨hp,unwind,piece,by rw [← size,part.size]; omega,?_,by rw [known.means.records,at_]; rfl⟩
  rw [← data _ bytes_,is_]; exact whole.symm


theorem undebug {p : Section} (unwind : MachoLink.isUnwind p = true) : ¬ MachoLink.Bald.debug p := by
  intro d
  simp only [MachoLink.isUnwind,Bool.and_eq_true,beq_iff_eq] at unwind
  rw [MachoLink.Bald.debug,unwind.1] at d; exact absurd d (by decide)

theorem pairwise_one {α : Type} {p : α → Nat} : ∀ {l : List α}, (l.Pairwise fun a b => p a ≠ p b) → ∀ {a b}, a ∈ l → b ∈ l → p a = p b → a = b
  | c :: l, once, a, b, ma, mb, e => by
    obtain ⟨apart,once⟩ := List.pairwise_cons.mp once
    rcases List.mem_cons.mp ma with ha | ma <;> rcases List.mem_cons.mp mb with hb | mb
    · rw [ha,hb]
    · exact absurd (ha ▸ e) (apart b mb)
    · exact absurd (hb ▸ e.symm) (apart a ma)
    · exact pairwise_one once ma mb e

theorem apart_of {rs : List RelocationInfo} (h : Pointers (rs.map recordOf)) : rs.Pairwise fun a b => a.r_address.val ≠ b.r_address.val :=
  (List.pairwise_map.mp h.once).imp fun ne e => ne (by simp only [recordOf,e])

theorem own_index {inputs : UnwindInfoInputs} {o : Std.Usize} {self : CuResolver} {sec} {m : MachoObject} (is : IsFor self inputs o sec) (few : inputs.objects.val.length < 2^32)
    (object : inputs.objects.val[o.val]? = some m) : UScalar.val self.object_index = o.val := by
  have run := IsFor.index (self := self) is
  unfold bald_macho_ids.ObjectId.from_usize_unchecked at run
  simp only [lift,step_eq,bind_ok] at run
  have run : UScalar.cast .U32 o = self.object_index := by
    first
      | exact ParFold.same run
      | (obtain ⟨_,_,run⟩ := bound run; exact ParFold.same run)
  have := (List.getElem?_eq_some_iff.mp object).1
  rw [← run,UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U32_numBits_eq]; omega)

/-- What the relocations of a section are to its fixups. -/
theorem paired {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} {o : Std.Usize} {m : MachoObject} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {b : Parts} {self : CuResolver} {sec : MachoSection}
    (known : Known σ l x im inputs o m file f h allowed b) (is : IsFor self inputs o sec) {n k : Nat} {p : Section} (at_ : m.sections.val[n]? = some sec) (compact : IsCompact sec)
    (w : Facts self sec f b n k p) {i : Std.Usize} (small : i.val < 2^31) : match p.at i.val with
      | none => ∀ r, CuResolver.relocation self i ≠ ok (some r)
      | some _ => ∃ r, CuResolver.relocation self i = ok (some r) := by
  have pointers := known.pointers sec (List.mem_of_getElem? at_) compact
  have not := undebug w.unwind
  have pairs := MachoLink.Bald.pointers_told known.object.cut known.object.means known.object.well w.section_ not w.piece w.records pointers.plain (known.object.wide p (Array.mem_of_getElem? w.section_))
  have found := pairs.found (p := (·.offset)) (q := (·.offset)) (i := i.val) (fun _ _ h => h.offset) pointers.once
  have deref : sec.relocs.deref.val = sec.relocs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have iff := relocation_iff (i := i) (IsFor.relocations (self := self) is) (by rw [deref]; exact apart_of pointers) small
  rw [deref] at iff
  have low := known.means.low sec (List.mem_of_getElem? at_)
  unfold Section.at
  rw [← Array.find?_toList]
  split at found
  · next none_ =>
    rw [none_]
    intro r rel
    obtain ⟨mr,is⟩ := (iff r).mp rel
    exact found _ (List.mem_map_of_mem mr) (by simp only [recordOf]; omega)
  · next some_ =>
    rw [some_]
    obtain ⟨_,mr,is,-,-⟩ := found
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mr
    have := low r inside
    simp only [recordOf] at is
    exact ⟨r,(iff r).mpr ⟨inside,by omega⟩⟩

/-- A field with a relocation is not far away. -/
theorem near {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} {o : Std.Usize} {m : MachoObject} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {b : Parts} {self : CuResolver} {sec : MachoSection}
    (known : Known σ l x im inputs o m file f h allowed b) {n k : Nat} {p : Section} (at_ : m.sections.val[n]? = some sec) (compact : IsCompact sec)
    (w : Facts self sec f b n k p) {i s v : Nat} (points : p.Points f i s v) : i < 2^31 := by
  have pointers := known.pointers sec (List.mem_of_getElem? at_) compact
  have pairs := MachoLink.Bald.pointers_told known.object.cut known.object.means known.object.well w.section_ (undebug w.unwind) w.piece w.records pointers.plain (known.object.wide p (Array.mem_of_getElem? w.section_))
  have found := pairs.found (p := (·.offset)) (q := (·.offset)) (i := i) (fun _ _ h => h.offset) pointers.once
  obtain ⟨y,_,hy,-⟩ := points
  unfold Section.at at hy
  rw [← Array.find?_toList] at hy
  rw [hy] at found
  obtain ⟨_,mr,is,-,-⟩ := found
  obtain ⟨r,-,rfl⟩ := List.mem_map.mp mr
  simp only [recordOf] at is
  have : r.r_address.val < 2^31 := by have := r.r_address.hmax; simpa using this
  omega

/-- **Bald leads a pointer to where the image has it.** -/
theorem leads {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} {o : Std.Usize} {m : MachoObject} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {b : Parts} {self : CuResolver} {sec : MachoSection}
    (known : Known σ l x im inputs o m file f h allowed b) (few : inputs.objects.val.length < 2^32) (object : inputs.objects.val[o.val]? = some m) (is : IsFor self inputs o sec) {n k : Nat} {p : Section}
    (at_ : m.sections.val[n]? = some sec) (compact : IsCompact sec) (w : Facts self sec f b n k p) {i s v j off c : Nat} (points : p.Points f i s v)
    (found : l.pieces.locate l.job.resolved file s v = some (j,off)) (there : im.at j = some c) (t : Nat) : Leads self i t ↔ t = c+off := by
  have pointers := known.pointers sec (List.mem_of_getElem? at_) compact
  have deref : sec.relocs.deref.val = sec.relocs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  rw [leads_iff is few object known.means at_ (apart_of pointers) (near known at_ compact w points) t]
  obtain ⟨j',off',s',found',solid,hs,low,full⟩ := (known.tidy p (Array.mem_of_getElem? w.section_) w.unwind).inside i s v points
  rw [found] at found'; cases found'
  exact goes_iff known.object (known.sits _ (own_index is few object)) w.section_ (undebug w.unwind) w.piece w.records pointers
    (known.bare n k sec p at_ compact w.section_ w.piece) points found there ⟨p,Array.mem_of_getElem? w.section_,w.unwind,i,s,v,off,points,found⟩ solid (fun q hq => by rw [hs] at hq; cases hq; exact ⟨low,full⟩) t

/-- The symbol of a pointer that the Lean linker follows is one of its object. -/
theorem owned {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} {o : Std.Usize} {m : MachoObject} {file : Nat} {f : ObjectFile} {h : Held} {allowed} {b : Parts} {self : CuResolver} {sec : MachoSection}
    (known : Known σ l x im inputs o m file f h allowed b) (few : inputs.objects.val.length < 2^32) (object : inputs.objects.val[o.val]? = some m) (is : IsFor self inputs o sec) {n k : Nat} {p : Section}
    (at_ : m.sections.val[n]? = some sec) (compact : IsCompact sec) (w : Facts self sec f b n k p) {i s v : Nat} (points : p.Points f i s v) : ¬ Elsewhere self i := by
  rintro ⟨m',r,y,hm,⟨i',rfl,rel⟩,ext,hy,kind⟩
  rw [(IsFor.objects (self := self) is),own_index is few object,object] at hm; cases hm
  have pointers := known.pointers sec (List.mem_of_getElem? at_) compact
  have deref : sec.relocs.deref.val = sec.relocs.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨mr,ha⟩ := (relocation_iff (IsFor.relocations (self := self) is) (by rw [deref]; exact apart_of pointers) (near known at_ compact w points) r).mp rel
  rw [deref] at mr
  obtain ⟨j,off,s',found,solid,hs,low,full⟩ := (known.tidy p (Array.mem_of_getElem? w.section_) w.unwind).inside _ s v points
  obtain ⟨_,q,_,_,_,_,_,_,_,_,mq,hq,_,which,_⟩ := MachoLink.Bald.reach known.object w.section_ (undebug w.unwind) w.piece w.records pointers
    (known.bare n k sec p at_ compact w.section_ w.piece) points found solid (fun q hq => by rw [hs] at hq; cases hq; exact ⟨low,full⟩)
  have same : q = recordOf r := by
    refine pairwise_one pointers.once mq (List.mem_map_of_mem mr) ?_
    rw [hq]; simp only [recordOf]; omega
  subst same
  unfold Which at which
  rw [ite_eq_left ((external_is r).mpr ext)] at which
  obtain ⟨row,hr,is_,-⟩ := which
  obtain ⟨ty,-⟩ := (known.means.rows (number r)).2 y row hy hr
  have : y.n_type.val/2%8 = 7 := (kind_is _).mpr (by unfold MachoLink.Read.Row.kind at is_; rw [ty] at is_; exact is_)
  omega


theorem spot_iff {im : Image} {j off t : Nat} : im.spot (j,off) = some t ↔ ∃ c, im.at j = some c ∧ t = c+off := by
  unfold Image.spot
  simp only [Option.map_eq_some_iff]
  exact ⟨fun ⟨c,h,e⟩ => ⟨c,h,e.symm⟩,fun ⟨c,h,e⟩ => ⟨c,h,e.symm⟩⟩

/-- **Each record that Bald keeps is about a function of the link.** -/
theorem records_of {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} (given : Linked σ l x im inputs) (o : Std.Usize) (r : MachoSection × Nat) (self : CuResolver)
    (lists : Lists inputs o r) (is : IsFor self inputs o r.1) (stays : ¬ Drops inputs o r) : ∃ f ∈ l.pieces.functions, Reads σ l x im inputs self (32*r.2) f := by
  obtain ⟨sec,r⟩ := r
  obtain ⟨m,n,object,at_,compact,hj⟩ := listed_iff.mp lists
  simp only at at_ compact hj is
  obtain ⟨file,f,h,allowed,b,known⟩ := given.files o m object sec (List.mem_of_getElem? at_) compact (by omega)
  obtain ⟨k,p,hp,unwind,piece⟩ := known.one n sec at_ compact
  have w := facts known object is at_ hp unwind piece
  have mp := Array.mem_of_getElem? hp
  obtain ⟨y,said,g,mg,place,which⟩ := MachoLink.Pieces.record_function given.pieces known.object.there known.once hp unwind known.tidy (j := r) (by rw [w.size]; exact hj)
  have arch := (given.tidy file f known.object.there p mp unwind).1
  obtain ⟨s,v,points,found⟩ := said.function
  have close := near known at_ compact w points
  -- What the claim reads in numbers of 4 bytes is what Bald reads.
  have word : ∀ (d : Nat) (j : Std.Usize) (n : Std.U32) (e : Nat), j.val = 32*r+d → bald_binary_read.read_u32_le self.bytes j = ok (some n) → CoreLink.field p.data (32*r+d) 4 = .ok e → e = n.val := fun d j n e hj run read => by
    have := word_field run
    rw [← w.data,hj,read] at this
    exact Except.ok.inj this
  -- Where Bald leads a pointer of the record, the image has it.
  have goes : ∀ (i s v j off t : Nat), i = 32*r ∨ i = 32*r+24 → p.Points f i s v → l.pieces.locate l.job.resolved file s v = some (j,off) → inputs.base.val ≤ t → Leads self i t → im.spot (j,off) = some t := by
    intro i s v j off t hi points found low to_
    obtain ⟨c,there⟩ := Option.isSome_iff_exists.mp (known.kept self n k sec p r i s v j off t at_ compact hp piece is hj stays hi points found low to_)
    exact spot_iff.mpr ⟨c,there,(leads known given.few object is at_ compact w points found there t).mp to_⟩
  have same : g.frame = none → g = y := by
    intro bare
    rcases which with ⟨rfl,_⟩ | ⟨⟨z,_,run⟩,_⟩
    · rfl
    · obtain ⟨_,q,e⟩ := MachoLink.Pieces.frame_some run
      rw [e] at bare; cases bare
  refine ⟨g,mg,?_,?_,?_,?_,?_,?_⟩
  · intro t low to_
    have : (g.piece,g.offset) = y.place := place
    rw [this]
    exact goes _ s v _ _ t (.inl rfl) points found low to_
  · intro i n hi run
    rw [← word 8 i n _ hi run said.length]
    rcases which with ⟨rfl,_⟩ | ⟨eh,_⟩
    · rfl
    · exact known.agree p r y g mp unwind (by rw [w.size]; exact hj) said eh place
  · intro j n hj run
    obtain ⟨e,read,enc⟩ := said.encoding
    rw [word 12 j n e hj run read] at enc
    have mode : n.val/2^24%16 = y.encoding/2^24 := by rw [enc]; omega
    rw [given.arch,mode,← enc,← arch]
    rcases which with ⟨rfl,ne⟩ | ⟨⟨z,_,frame⟩,why⟩
    · rw [said.plain]; exact ⟨ne,rfl⟩
    · obtain ⟨_,q,e⟩ := MachoLink.Pieces.frame_some frame
      rw [e]; exact why
  · have table := said.table
    split at table
    · next none_ =>
      rintro ⟨_,r',_,_,⟨i',hi,rel⟩,_⟩
      have := paired known is at_ compact w (i := i') (by omega)
      rw [hi,none_] at this
      exact this r' rel
    · obtain ⟨s',v',_,points',_⟩ := table
      exact owned known given.few object is at_ compact w points'
  · intro bare t
    rw [same bare]
    have table := said.table
    split at table
    · next none_ =>
      rw [table]
      refine ⟨fun ⟨_,to_⟩ => ?_,fun h => by cases h⟩
      obtain ⟨_,r',_,_,_,_,_,⟨i',hi,rel⟩,_⟩ := to_
      have := paired known is at_ compact w (i := i') (by omega)
      rw [hi,none_] at this
      exact absurd rel (this r')
    · obtain ⟨s',v',⟨j,off⟩,points',found',e⟩ := table
      rw [e]
      constructor
      · exact fun ⟨low,to_⟩ => goes _ s' v' j off t (.inr rfl) points' found' low to_
      · intro spot
        obtain ⟨c,there,rfl⟩ := spot_iff.mp spot
        exact ⟨Nat.le_trans (given.above j c there) (Nat.le_add_right _ _),(leads known given.few object is at_ compact w points' found' there _).mpr rfl⟩
  · intro bare
    rw [same bare]
    have person := said.person
    have pair := fun (j : Std.Usize) (hj : j.val = 32*r+16) => paired known is at_ compact w (i := j) (by omega)
    split at person
    · next none_ =>
      rw [person]
      intro r' j hj rel
      have := pair j hj
      rw [hj,none_] at this
      exact this r' rel
    · next q some_ =>
      obtain ⟨_,_,j,target,e⟩ := person
      rw [e]
      refine ⟨fun i hi rel => ?_,fun key keyed => known.cells self n k sec r j p q g mg (same bare ▸ said) at_ compact hp piece is hj stays some_ target key keyed⟩
      have := pair i hi
      rw [hi,some_] at this
      obtain ⟨r',rel'⟩ := this
      rw [rel] at rel'; simp at rel'

/-- **Each function that unwinds by a compact record has one that Bald keeps.** -/
theorem has_of {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} (given : Linked σ l x im inputs) (g : Function) (mg : g ∈ l.pieces.functions) (some_ : g.length ≠ 0) (start : Nat)
    (at_start : start ∈ im.spot (g.piece,g.offset)) (bare : g.frame = none) : ∃ o r, Lists inputs o r ∧ ¬ Drops inputs o r ∧
      ∀ self, IsFor self inputs o r.1 → ∀ t, inputs.base.val ≤ t → Leads self (32*r.2) t → t = start := by
  obtain ⟨file,f,k,p,r,there,hp,unwind,hr,said⟩ := MachoLink.Pieces.function_record given.pieces (fun file f there q mq u => (given.tidy file f there q mq u).2) mg bare
  obtain ⟨o,m,h,allowed,b,object,known⟩ := given.all file f there p (Array.mem_of_getElem? hp) unwind (by omega)
  obtain ⟨n,sec,at_,compact,piece⟩ := known.back k p hp unwind
  obtain ⟨s,v,points,found⟩ := said.function
  have size : ∀ self, IsFor self inputs o sec → p.size = sec.size.val := fun _ is => (facts known object is at_ hp unwind piece).size
  obtain ⟨c,here,rfl⟩ := spot_iff.mp (Option.mem_def.mp at_start)
  have to_ : ∀ self, IsFor self inputs o sec → ∀ t, Leads self (32*r) t ↔ t = c+g.offset := fun self is t =>
    leads known given.few object is at_ compact (facts known object is at_ hp unwind piece) points found here t
  have size : p.size = sec.size.val := by
    have lt : k < h.sections.length := by rw [← known.object.means.count]; exact (Array.getElem?_eq_some_iff.mp hp).1
    obtain ⟨q,hq,part⟩ := known.object.cut.parts k _ _ (List.getElem?_eq_getElem lt) piece _ List.mem_cons_self
    simp only at hq part
    rw [← ((known.means.sections n).2 sec q at_ hq).2.1,part.size]; omega
  have lists : Lists inputs o (sec,r) := listed_iff.mpr ⟨m,n,object,at_,compact,by rw [← size]; exact hr⟩
  by_cases drops : Drops inputs o (sec,r)
  · obtain ⟨self,is,i,hi,why⟩ := drops
    simp only at hi is
    rcases why with folded | gone | ⟨j,hj,zero⟩
    · exact given.merged o (sec,r) self i g _ lists is hi folded mg (Option.mem_def.mp at_start) (fun t _ h => (to_ self is t).mp h)
    · refine absurd ((to_ self is _).mpr rfl) ?_
      have := UnwindFields.resolve_none gone (c+g.offset) (by rw [(IsFor.base (self := self) is)]; have := given.above _ c here; omega)
      rw [hi] at this; exact this
    · have w := facts known object is at_ hp unwind piece
      have read := word_field zero
      rw [← w.data,hj,said.length] at read
      exact absurd (Except.ok.inj read) some_
  · exact ⟨o,(sec,r),lists,drops,fun self is t _ h => (to_ self is t).mp h⟩

/-- **Bald's compact records say what the claim reads in the objects**, given what is known of these, of the numbers of personality functions, and of the layout. -/
theorem suits {l : Link} {x : Seen} {im : Image} {inputs : UnwindInfoInputs} (given : Linked σ l x im inputs) (x64 : isX64 inputs.arch = (l.job.arch == .x64))
    (numbers : inputs.personality_indices.entries.Pairwise fun a b => a.2 ≠ b.2) (below : ∀ e ∈ inputs.personality_indices.entries, UScalar.val e.2 < inputs.personality_indices.entries.length)
    (apart : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ a ∈ im.spot (f.piece,f.offset), ∀ g ∈ l.pieces.functions, g.length ≠ 0 →
      ∀ b ∈ im.spot (g.piece,g.offset), a = b ∧ Alike l x im f g ∨ a+f.length ≤ b ∨ b+g.length ≤ a)
    (rooms : ∀ (atom : bald_macho_ids.AtomId) (w : Nat) (m : MachoObject) (s : MachoSection) (u : Std.U64),
      inputs.objects.val[UScalar.val atom.object]? = some m → m.sections.val[UScalar.val atom.section]? = some s → Went inputs.out_secs inputs.placements atom.object atom.section w →
      UnwindInfoInputs.room_end inputs atom = ok (some u) → ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), start < w+s.size.val ∨ u.val ≤ start) :
    Suits σ l x im inputs :=
  ⟨⟨given.arch,x64⟩,numbers,below,fun o r self lists is stays => records_of given o r self lists is stays,fun f mf some_ start at_ bare => has_of given f mf some_ start at_ bare,apart,rooms⟩

#print axioms suits
end UnwindSuits
