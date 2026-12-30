import SectionWords
import ThreadWholeBlock
import ContentsStage

/-! Accesses that keep their word of the GOT are right if the word does what it is for (`Spots.holds`), which the stage for the GOT shows. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {old u : List Std.U8} {c : Case} {base file p at' : Nat} {d : Contribution} {start_ : Option Nat} {keeps : Key → Bool} {x : Apply.Known} {lead : Nat}

/-- What the section, the file and the record have in common for a field `x` of record `at'`. -/
structure Placed (c : Case) (base p : Nat) (d : Contribution) (x : Apply.Known) (lead : Nat) (old u : List Std.U8) (at' : Nat) : Prop where
  field : Field x lead old u
  known : X86.rule x.type.val = some x.rule
  start : lead ≤ x.offset.val
  room : x.offset.val+x.rule.width ≤ old.length
  code : d.relocs[at']!.code = x.type.val
  addend : d.relocs[at']!.addend = x.addend.val
  offset : d.relocs[at']!.offset = x.offset.val
  address : x.address = base+x.offset.val
  size : d.size = old.length
  data : ∀ q (h : q < old.length), Relr.Elf.bytes d.data q = old[q].val
  near : c.near base u.length = some p
  bytes : ∀ q (h : q < u.length), Relr.Elf.bytes c.bytes (p+q) = u[q].val
  holds : x.rule.holds x.field.value = true
  still : c.file.still (base+x.offset.val) x.rule.width = true

/-- Which word of the GOT the instruction uses, and how many bytes it has before the field. -/
def slot_of : Nat → Option (Slot × Nat)
  | 19 => some (.general,3)
  | 20 => some (.module,3)
  | 22 => some (.threadOffset,3)
  | 44 => some (.threadOffset,4)
  | 50 => some (.threadOffset,6)
  | 34 => some (.descriptor,3)
  | 45 => some (.descriptor,4)
  | _ => none

/-- Such an instruction is still there and leads to its word of the GOT. -/
theorem Placed.leads {t : Slot} (h : Placed c base p d x lead old u at') (slot : slot_of x.type.val = some (t,lead)) (four : x.addend.val = -4) (small : x.meaning.slot t < 2^64) :
    ThreadMeans.Kept c base d d.relocs[at']! lead ∧ c.file.still (base+d.relocs[at']!.offset) 4 = true ∧ c.leads (base+d.relocs[at']!.offset) = some (x.meaning.slot t) ∧ x.rule.width = 4 ∧
      Case.threadCode x.type.val = true := by
  obtain ⟨field,known,start,room,code,addend,offset,address,size,data,near,bytes,holds,still⟩ := h
  have shape : x.rule = .whole (.slotRelative t) 4 .signed ∧ Case.threadCode x.type.val = true ∧ 0 < lead := by
    unfold slot_of at slot
    split at slot <;> cases slot <;> (rename_i e; rw [e] at known; exact ⟨(Option.some.inj known).symm,by rw [e]; rfl,by decide⟩)
  obtain ⟨rule,thread,some_⟩ := shape
  have number := field.number known near bytes room
  have width : x.rule.width = 4 := by rw [rule]; rfl
  unfold Apply.Known.field at holds
  dsimp only at holds
  rw [width] at still
  rw [rule] at number holds
  rw [address] at number holds
  obtain ⟨y,same,low,high⟩ := FieldMeans.ranged (w := 4) (by decide) (.inl rfl) holds
  have there : FieldMeans.Holds c (base+d.relocs[at']!.offset) 4 y := by
    refine ⟨?_,by rw [offset]; exact still⟩
    rw [offset,← FieldMeans.word_same (by decide) same]; exact number
  exact ⟨field.kept some_ start room offset size data near bytes,by rw [offset]; exact still,
    ThreadMeans.leads (S := x.meaning.slot t) small (by rw [same,offset]; congr 1; change (x.meaning.slot t : Int)+x.addend.val-(base+x.offset.val : Nat) = _; rw [four]; omega) low high there,width,thread⟩

/-- **An access to a thread-local variable through the GOT is right** as it is. -/
theorem slot_right {t : Slot} (h : Placed c base p d x lead old u at') (slot : slot_of x.type.val = some (t,lead)) (four : x.addend.val = -4) (small : x.meaning.slot t < 2^64)
    (filled : Spots.holds c t (c.link.key file d.relocs[at']!.symbol) (x.meaning.slot t) = true)
    (keep : t = .descriptor → keeps (c.link.key file d.relocs[at']!.symbol) = true) (whole : t = .descriptor → c.label (c.link.key file d.relocs[at']!.symbol) = Case.moduleBase → ∀ e, c.view.sites[x.meaning.slot t]? = some e → e.row = 0)
    (holds' : List Std.U8 → Prop) : Right c base file d start_ keeps old u ⟨at',false,(x.offset.val-lead,x.rule.width+lead),holds'⟩ := by
  obtain ⟨kept,still',leads,width,thread⟩ := h.leads slot four small
  obtain ⟨field,known,start,room,code,addend,offset,address,size,data,near,bytes,holds,still⟩ := h
  refine thread_right field known thread start room code offset size data near bytes (fun k' n' => ?_) holds'
  have minus : d.relocs[at']!.addend = -4 := addend.trans four
  rw [width,← offset]
  clear k' n' known holds field
  unfold slot_of at slot
  split at slot <;> cases slot <;> rename_i e <;> rw [e] at code <;> simp only [Spots.holds] at filled
  · obtain ⟨t,a,b,c',d',e⟩ := ThreadMeans.general (next := d.relocs[at'+1]?) (from_ := start_) code kept still' leads filled
    exact ⟨t,a,b,c',d',.inl e⟩
  · simp only [Bool.and_eq_true,beq_iff_eq] at filled
    obtain ⟨t,a,b,c',d',e,_⟩ := ThreadMeans.module (next := d.relocs[at'+1]?) (from_ := start_) (file := file) code kept still' leads filled.1 filled.2
    exact ⟨t,a,b,c',d',.inl e⟩
  · obtain ⟨t,a,b,c',d',e⟩ := ThreadMeans.initial (next := d.relocs[at'+1]?) (from_ := start_) (file := file) (.inl code) (by rw [code]; exact kept) still' leads (by rw [minus]; exact filled)
    exact ⟨t,a,b,c',d',.inl e⟩
  · obtain ⟨t,a,b,c',d',e⟩ := ThreadMeans.initial (next := d.relocs[at'+1]?) (from_ := start_) (file := file) (.inr (.inl code)) (by rw [code]; exact kept) still' leads (by rw [minus]; exact filled)
    exact ⟨t,a,b,c',d',.inl e⟩
  · obtain ⟨t,a,b,c',d',e⟩ := ThreadMeans.initial (next := d.relocs[at'+1]?) (from_ := start_) (file := file) (.inr (.inr code)) (by rw [code]; exact kept) still' leads (by rw [minus]; exact filled)
    exact ⟨t,a,b,c',d',.inl e⟩
  all_goals
    have keep := keep rfl
    obtain ⟨e,listed⟩ : ∃ e, c.view.sites[x.meaning.slot .descriptor]? = some e := by
      cases h : c.view.sites[x.meaning.slot .descriptor]? with
      | none => rw [h] at filled; cases filled
      | some e => exact ⟨e,rfl⟩
    rw [listed] at filled
    have does : (c.view.machine.request e.code == some .descriptor && if e.row != 0 then e.addend == 0 && c.finds (c.link.key file d.relocs[at']!.symbol) e.row else
      c.label (c.link.key file d.relocs[at']!.symbol) == Case.moduleBase || c.owns (c.link.key file d.relocs[at']!.symbol) ((c.block.1 : Int)+e.addend) 0) = true := filled
    simp only [Bool.and_eq_true,beq_iff_eq] at does
    have shape : d.relocs[at']!.code = 34 ∧ ThreadMeans.Kept c base d d.relocs[at']! 3 ∨ d.relocs[at']!.code = 45 ∧ ThreadMeans.Kept c base d d.relocs[at']! 4 := by
      first | exact .inl ⟨code,kept⟩ | exact .inr ⟨code,kept⟩
    by_cases other : c.label (c.link.key file d.relocs[at']!.symbol) = Case.moduleBase
    · obtain ⟨t,a,b,c',d',e',_⟩ := ThreadMeans.descriptor_base (next := d.relocs[at'+1]?) (from_ := start_) (file := file) shape still' leads listed does.1 (whole rfl other e listed) other
      exact ⟨t,a,b,c',d',.inr (by rw [e',keep])⟩
    have ok_ : e.row ≠ 0 ∧ e.addend = 0 ∧ c.finds (c.link.key file d.relocs[at']!.symbol) e.row = true ∨ e.row = 0 ∧ c.owns (c.link.key file d.relocs[at']!.symbol) ((c.block.1 : Int)+e.addend) 0 = true := by
      by_cases zero : e.row = 0
      · simpa [zero,other] using does.2
      · simpa [zero] using does.2
    obtain ⟨t,a,b,c',d',e⟩ := ThreadMeans.descriptor (next := d.relocs[at'+1]?) (from_ := start_) (file := file) shape minus still' leads listed does.1 other ok_
    exact ⟨t,a,b,c',d',.inr (by rw [e,keep])⟩

/-- **A use of the word with the address of a symbol is right** as it is: a load from the GOT whose instruction stays, or the distance of its word from the start of the table. -/
theorem address_right (h : Placed c base p d x lead old u at') (value : x.rule = .whole (.slotRelative .address) 4 .signed ∧ 2 ≤ lead ∨ x.rule.value = .slotOffset .address ∧ c.table = some x.meaning.table)
    (plain : Case.threadCode x.type.val = false) (small : x.meaning.slot .address < 2^64)
    (filled : Spots.holds c .address (c.link.key file d.relocs[at']!.symbol) (x.meaning.slot .address) = true) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(x.offset.val-lead,x.rule.width+lead),holds'⟩ := by
  obtain ⟨field,known,start,room,code,addend,offset,address,size,data,near,bytes,holds,still⟩ := h
  refine word_right field known plain start room code addend offset address holds data (fun is => ?_) (fun opcode => ?_) near bytes (.inr still) holds'
  · rcases value with ⟨_,two⟩ | ⟨other,_⟩
    · exact two
    · rw [other] at is; cases is
  · unfold FieldMeans.Meant
    rcases value with ⟨rule,_⟩ | ⟨rule,table⟩
    · rw [rule] at opcode ⊢
      exact ⟨rfl,small,filled,fun far => by rw [offset] at far ⊢; exact opcode rfl far⟩
    · rw [rule]
      exact ⟨small,table,filled⟩

/-- A distance from a point of the block, with the addend, leads back to the variable. -/
theorem owned {k : Key} {S block : Nat} {addend y : Int} (some_ : c.place k = .missing ∨ (∃ a b o, c.place k = .inside a b o) ∧ c.view.template.isSome = true ∧ c.stands k S addend true = true) (small : S < 2^64)
    (same : y % 2^64 = ((S : Int)+addend-block) % 2^64) : c.owns k ((block : Int)+y) addend = true := by
  unfold Case.owns
  rcases some_ with none_ | ⟨⟨a,b,o,is⟩,template,stands⟩
  · rw [none_]
  · rw [is]
    dsimp only
    have back : (((block : Int)+y-addend) % 2^64).toNat = S := by omega
    rw [template,Bool.true_and,back]
    exact stands

/-- Where offsets in the block count from in this section: its data from the start of the block, its code from where an access to the whole module before them led (`start_`), or else from the
thread pointer in a program. -/
def counted (c : Case) (d : Contribution) (start_ : Option Nat) : Nat := if d.code then start_.getD (if c.shared then c.block.1 else c.block.2) else c.block.1

/-- An offset in the block, for each of these starting points. `ThreadMeans.offset` is for the start of the block only. -/
theorem offset_from {r : Reloc} {next : Option Reloc} {w : Nat} {y : Int} (code : r.code = 17 ∧ w = 8 ∨ r.code = 21 ∧ w = 4) (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : FieldMeans.Holds c (base+r.offset) w y)
    (ok : c.owns (c.link.key file r.symbol) ((counted c d start_ : Int)+y) r.addend = true) :
    ∃ t, c.access base file d r next start_ = some t ∧ t.ok = true ∧ t.change = (r.offset,w) ∧ t.joined = false ∧ t.descriptor = none := by
  refine ⟨{change := (r.offset,w), ok := true},?_,rfl,rfl,rfl,rfl⟩
  have there : c.displacement (base+r.offset) w = some y := by
    unfold Case.displacement
    rw [holds.number,Option.map_some,FieldMeans.signed_back (by omega) low high]
  have still := holds.still
  unfold counted at ok
  unfold Case.access
  rcases code with ⟨code,rfl⟩ | ⟨code,rfl⟩ <;> simp [code,still,there] <;> simpa using ok

/-- **A distance in the code itself is right**: from the thread pointer in a program (`R_X86_64_TPOFF32`), or from where offsets in the block count (`R_X86_64_DTPOFF32` and
`R_X86_64_DTPOFF64`). -/
theorem distance_right (h : Placed c base p d x lead old u at') (small : x.meaning.symbol < 2^64)
    (kinds : x.type.val = 23 ∧ c.shared = false ∧ x.meaning.thread = c.block.2 ∨ (x.type.val = 17 ∨ x.type.val = 21) ∧ x.meaning.template = counted c d start_)
    (stands : c.place (c.link.key file d.relocs[at']!.symbol) = .missing ∨ (∃ a b o, c.place (c.link.key file d.relocs[at']!.symbol) = .inside a b o) ∧ c.view.template.isSome = true ∧
      c.stands (c.link.key file d.relocs[at']!.symbol) x.meaning.symbol x.addend.val true = true) (holds' : List Std.U8 → Prop) :
    Right c base file d start_ keeps old u ⟨at',false,(x.offset.val-lead,x.rule.width+lead),holds'⟩ := by
  obtain ⟨field,known,start,room,code,addend,offset,address,size,data,near,bytes,holds,still⟩ := h
  have thread : Case.threadCode x.type.val = true := by rcases kinds with ⟨e,_⟩ | ⟨e | e,_⟩ <;> rw [e] <;> rfl
  refine thread_right field known thread start room code offset size data near bytes (fun _ number => ?_) holds'
  unfold Apply.Known.field at holds
  dsimp only at holds
  rcases kinds with ⟨e,program,pointer⟩ | ⟨e,template⟩
  · have rule : x.rule = .whole .threadOffset 4 .signed := by rw [e] at known; exact (Option.some.inj known).symm
    rw [rule] at number holds still ⊢
    obtain ⟨y,same,low,high⟩ := FieldMeans.ranged (w := 4) (by decide) (.inl rfl) holds
    have there : FieldMeans.Holds c (base+d.relocs[at']!.offset) 4 y := by
      rw [offset]
      exact ⟨by rw [← FieldMeans.word_same (by decide) same]; exact number,still⟩
    obtain ⟨t,a,b,c',d',e'⟩ := ThreadMeans.local_ (next := d.relocs[at'+1]?) (from_ := start_) (file := file) (code.trans e) program low high there
      (by rw [addend]; exact owned stands small (by rw [same,← pointer]; rfl))
    exact ⟨t,a,b,by rw [c',offset]; rfl,d',.inl e'⟩
  · obtain ⟨w,fit,rule,wide,kind⟩ : ∃ w fit, x.rule = .whole .templateOffset w fit ∧ (x.type.val = 17 ∧ w = 8 ∨ x.type.val = 21 ∧ w = 4) ∧ (fit = .signed ∨ w = 8) := by
      rcases e with e | e <;> rw [e] at known
      · exact ⟨8,.wrap,(Option.some.inj known).symm,.inl ⟨e,rfl⟩,.inr rfl⟩
      · exact ⟨4,.signed,(Option.some.inj known).symm,.inr ⟨e,rfl⟩,.inl rfl⟩
    rw [rule] at number holds still ⊢
    have width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by omega
    obtain ⟨y,same,low,high⟩ := FieldMeans.ranged width kind holds
    have there : FieldMeans.Holds c (base+d.relocs[at']!.offset) w y := by
      rw [offset]
      exact ⟨by rw [← FieldMeans.word_same width same]; exact number,still⟩
    obtain ⟨t,a,b,c',d',e'⟩ := offset_from (next := d.relocs[at'+1]?) (start_ := start_) (file := file) (w := w) (by rw [code]; exact wide) low high there
      (by rw [addend]; exact owned stands small (by rw [same,← template]; rfl))
    exact ⟨t,a,b,by rw [c',offset]; rfl,d',.inl e'⟩

#print axioms Placed.leads
#print axioms slot_right
#print axioms address_right
#print axioms distance_right
end Steps
