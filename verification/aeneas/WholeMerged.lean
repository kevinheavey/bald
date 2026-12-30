import WholeStops

/-! Fields for constants and strings in merged sections, for `Steps.program_section`. The symbol and the addend together name a fragment, and Bald writes where that one is. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat} {rule : Rule}

/-- What the loop knows about the record: the address of the fragment, and no addend. -/
def merging (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Apply.Known := {known S r t n k w rule with addend := 0#i64}

/-- What the claim says about it: the same address, by the symbol and the addend. -/
def merged (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Apply.Known := {known S r t n k w rule with meaning := static S (fragment_base r.r_addend w)}

/-- Record `r` is a field for the fragment at `w`. -/
structure Fragment (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (size : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : [1,2,10,11,12,13,14,15,24].contains t.val = true
  is : X86.rule t.val = some rule
  room : k.val+rule.width ≤ size
  symbol : Fragmented look Ready S n r.r_addend w
  known : n.val < S.values.val.length
  /-- Nobody else decides about the field. `fragment_finds` shows this for programs. -/
  plain : ∀ s, Apply.Finds s (Apply.input S r t n k (UScalar.hcast .I64 w) 0#i64) (static S w.val) t.val
  /-- An address in the field needs a program at a fixed place. Words of 8 bytes are for the loader elsewhere. -/
  fixed : [10,11,12,14].contains t.val = true → S.layout.pie = false ∧ S.layout.shared = false
  fits : rule.holds (merged S r t n k w rule).field.value = fitting

/-- Its effect: the field has the address, or the distance to it. -/
def Fragment.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) : Effect :=
  ⟨m,false,(k.val,rule.width),Field (merged S r t n k w rule) 0 old⟩

/-- In a program, there is nothing else to find. -/
theorem fragment_finds (settled : Apply.Steady S) (r : bald_elf_abi.Rela) (n : Std.U32) (k : Std.Usize) (some_ : w ≠ 0#u64) (kind : [1,2,10,11,12,13,14,15,24].contains t.val = true)
    (fixed : t.val ∈ [1,10] → S.layout.pie = false ∧ S.layout.unapplied = none) (s : Slice Std.U8) : Apply.Finds s (Apply.input S r t n k (UScalar.hcast .I64 w) 0#i64) (static S w.val) t.val := by
  have plain : (UScalar.hcast .I64 w : Std.I64) ≠ 0#i64 := by
    intro e
    apply some_
    have e : w.bv.setWidth 64 = 0#64 := congrArg IScalar.bv e
    exact (UScalar.eq_equiv_bv_eq _ _).mpr (by simpa using e)
  exact steady_finds s _ (static S w.val) settled.shared settled.gnu fixed settled.preempted settled.routes plain (Apply.named_symbol r t n k _ _) (Apply.Is.unsigned w) rfl (Apply.Is.unsigned _) (by
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind
    simp only [Apply.plainCodes,List.mem_cons,List.not_mem_nil,or_false]; omega)

theorem fragment_shape (kind : [1,2,10,11,12,13,14,15,24].contains t.val = true) (is : X86.rule t.val = some rule) :
    (rule.value = .address ∨ rule.value = .relative) ∧ (rule.width = 1 ∨ rule.width = 2 ∨ rule.width = 4 ∨ rule.width = 8) ∧ t.val ∈ Apply.staticCodes ∧ t.val ≠ 0 ∧ t.val ≠ 32 ∧ [20,34,45].contains t.val = false ∧
      Case.threadCode t.val = false ∧ (rule.value = .address → t.val = 1 ∧ rule.width = 8 ∨ [10,11,12,14].contains t.val = true ∧ rule.width ≠ 8) ∧ (rule.value = .relative → [2,13,15,24].contains t.val = true) ∧
      (rule.fit = .wrap → ∀ v, rule.holds v = true) := by
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with e | e | e | e | e | e | e | e | e <;> rw [e] at is ⊢ <;> cases is <;>
    exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,fun e v => by first | (cases e; done) | simp [Rule.holds,Rule.whole,CoreLink.Patch.Fit.within,Int.emod_one]⟩

omit [ForeignCalls σ] in
/-- Both have the same value, up to multiples of 2^64. -/
theorem merged_same (value : rule.value = .address ∨ rule.value = .relative) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) :
    rule.value.compute (merged S r t n k w rule).meaning r.r_addend.val (S.job.addr.val+k.val) % 2^64 = rule.value.compute (merging S r t n k w rule).meaning 0 (S.job.addr.val+k.val) % 2^64 := by
  rcases value with e | e <;> rw [e] <;> simp only [Value.compute,merged,merging,known,static,fragment_base] <;> push_cast <;> omega

omit [ForeignCalls σ] in
theorem merged_field (value : rule.value = .address ∨ rule.value = .relative) (width : rule.width = 1 ∨ rule.width = 2 ∨ rule.width = 4 ∨ rule.width = 8)
    (wraps : rule.fit = .wrap → ∀ v, rule.holds v = true) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) :
    Field (merging S r t n k w rule) 0 old = Field (merged S r t n k w rule) 0 old ∧ rule.holds (merging S r t n k w rule).field.value = rule.holds (merged S r t n k w rule).field.value := by
  have same : rule.value.compute (merged S r t n k w rule).meaning (merged S r t n k w rule).addend.val (merged S r t n k w rule).address % 2^64 =
    rule.value.compute (merging S r t n k w rule).meaning (merging S r t n k w rule).addend.val (merging S r t n k w rule).address % 2^64 := merged_same value S r t n k w
  constructor
  · have : word (merging S r t n k w rule) = word (merged S r t n k w rule) := by
      unfold word
      exact congrArg _ (FieldMeans.word_same width same)
    unfold Field; rw [this]; rfl
  · change rule.holds (SystemLink.reduce rule.fit (rule.value.compute (merging S r t n k w rule).meaning (merging S r t n k w rule).addend.val (merging S r t n k w rule).address)) =
      rule.holds (SystemLink.reduce rule.fit (rule.value.compute (merged S r t n k w rule).meaning (merged S r t n k w rule).addend.val (merged S r t n k w rule).address))
    by_cases wrap : rule.fit = .wrap
    · rw [wraps wrap,wraps wrap]
    congr 1
    unfold SystemLink.reduce
    cases e : rule.fit <;> first | exact absurd e wrap | (dsimp only; omega)

variable {fitting : Bool}

/-- Bald's loop asks for the fragment. -/
theorem Fragment.reads {size : Nat} (h : Fragment look Ready S size r t n k w rule fitting) (settled : Apply.Whole S) (zero : S.base = 0#usize) (M : Bool) {l l' : L} (ready : Ready l)
    (found : look.merged l (UScalar.cast .Usize n) r.r_addend = ok (.Ok w,l')) : Apply.Reads M look S (merging S r t n k w rule) l l' := by
  have some_ := (fragment_shape h.kind h.is).2.2.2.1
  exact .merged (w := w) { record_of zero h.info h.offset with
    kind := by rintro rfl; exact some_ (by simp [bald_elf_types.R_X86_64_NONE])
    count := h.known, live := .inl settled.live, known := (h.symbol.own l ready).imp_right fun ⟨a,b⟩ => ⟨a,b M⟩, found := found, unedited := .inr ⟨.inl settled.kept,.inl settled.flip⟩ } rfl rfl h.symbol.flag

/-- **Bald writes the field, and the claim accepts it.** -/
theorem Fragment.handled (h : Fragment look Ready S old.length r t n k w rule true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Fragment.effect S old (rank rs j) r t n k w rule) := by
  obtain ⟨value,width,_,some_,_,quiet,thread,addresses,distances,wraps⟩ := fragment_shape h.kind h.is
  have told : Says r t n k := ⟨h.info,h.offset,some_⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  obtain ⟨field_,value_⟩ := merged_field (old := old) value width wraps S r t n k w
  refine { loud := loud_, record := rfl, next := nofun, some_ := by change 0 < rule.width; omega, word := ?word, step := ?step, right := ?right }
  case word =>
    intro one
    have one : t.val = 1 := by rw [← code]; exact one
    have : rule = .whole .address 8 .wrap := by have := h.is; rw [one] at this; exact (Option.some.inj this).symm
    change (k.val,rule.width) = _
    rw [offset,this]; rfl
  case step =>
    intro i i' is next l ready
    obtain ⟨l',ready',found⟩ := h.symbol.found l ready
    refine ⟨l',ready',?_⟩
    have step := word_step (M := M) (D := D) (I := I) (look := look) (S := S) (relas := relas) (old := old) (l := l) (l1 := l') (m := rank rs j) (i := i) (j := i') (x := merging S r t n k w rule) 0 (table i is) settled.guard h.is
      (h.reads settled zero M ready found)
      (fun s _ _ => h.plain s) (place_of zero ..) (value_.trans h.fits) (by rw [next,is]; rfl) (Nat.zero_le _) h.room
    rw [field_] at step; exact step
  intro c keeps i p u start held (field : Field (merged S r t n k w rule) 0 old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet quiet ..).symm.trans mark) (by decide)⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  by_cases one : t.val = 1
  · have eight : rule.width = 8 := by have := h.is; rw [one] at this; cases this; rfl
    have points := held.pointers r mem (code.trans one) (.inr ⟨n,w,symbol,.inr h.symbol⟩)
    unfold Fragment.effect
    rw [eight]
    exact pointer_right (by rw [there]; exact code.trans one) (by rw [there]; exact offset) held.near (by rw [held.same,← eight]; exact h.room) (by rw [there,← offset]; exact points) _
  have still : c.file.still (S.job.addr.val+k.val) rule.width = true := (clear fun filled => one (code.symm.trans filled.1)).still (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨stands,reaches⟩ := held.fragments r mem n w symbol h.symbol
  have small : fragment_base r.r_addend w < 2^64 := by unfold fragment_base; omega
  refine word_right (x := merged S r t n k w rule) (lead := 0) field h.is thread (Nat.zero_le _) h.room (by rw [there]; exact code) (by rw [there]; exact addend) (by rw [there]; exact offset)
    rfl h.fits held.data (fun e => by change rule.value = _ at e; rcases value with v | v <;> rw [v] at e <;> cases e) (fun _ => ?_) held.near held.bytes (.inr still) _
  rw [there]
  unfold FieldMeans.Meant
  rcases value with v | v
  · obtain ⟨which,_⟩ | ⟨which,narrow⟩ := addresses v
    · exact absurd which one
    rw [show (merged S r t n k w rule).rule.value = _ from v]
    simp only [show (merged S r t n k w rule).rule.width = rule.width from rfl,narrow,ite_false]
    exact ⟨small,.inl (held.fixed.mpr (h.fixed which)),by rw [symbol]; exact stands (by rw [code]; exact which)⟩
  · rw [show (merged S r t n k w rule).rule.value = _ from v]
    exact ⟨small,reaches (by rw [code]; exact distances v)⟩

/-- **A value that doesn't fit stops the link.** -/
theorem Fragment.stops (h : Fragment look Ready S old.length r t n k w rule false) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (narrow : t.val ∉ [12,13,14])
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) (i : Std.Usize) (is : i.val = j) (l : L) (ready : Ready l) : Stops M D false look S relas old l i (k.val,rule.width) := by
  obtain ⟨value,width,static_,_,small,_,_,_,_,wraps⟩ := fragment_shape h.kind h.is
  obtain ⟨_,value_⟩ := merged_field (old := old) value width wraps S r t n k w
  obtain ⟨l',_,found⟩ := h.symbol.found l ready
  intro s big size _
  obtain ⟨slow,e,u,bad⟩ := Apply.known_refused (M := M) (look := look) (s := s) D false speaks settled.guard (x := merging S r t n k w rule) (l := l) (l1 := l') ⟨h.is,h.plain,place_of zero ..,by rw [size]; exact h.room⟩
    ⟨static_,⟨fun e => (narrow (by change t.val = 12 ∨ t.val = 13 ∨ t.val = 14 at e; simpa using e)).elim,fun e => absurd e small⟩⟩ (h.reads settled zero M ready found) (value_.trans h.fits) big
  exact ⟨r,e,l',false,u,table i is,slow,bad⟩

theorem Fragment.decided (h : Fragment look Ready S old.length r t n k w rule fitting) (speaks : Apply.Speaks σ) (settled : Apply.Whole S) (zero : S.base = 0#usize) (narrow : t.val ∉ [12,13,14]) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Decided M D look S relas old Ready rs j r (Fragment.effect S old (rank rs j) r t n k w rule) := by
  cases fitting with
  | true => exact .inl (h.handled settled zero at_ table)
  | false => exact .inr ⟨(⟨h.info,h.offset,(fragment_shape h.kind h.is).2.2.2.1⟩ : Says r t n k).row.1,h.stops speaks settled zero narrow table⟩

#print axioms Fragment.handled
#print axioms Fragment.decided
end Steps
