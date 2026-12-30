import WholeKinds
import SectionThreads

/-! The accesses to thread-local variables that Bald makes cheaper, for `Steps.program_section`. In a program it replaces each by code with the offset from the thread pointer, or with a load of that offset for a variable of a library.
In a library it does so only if the GOT has the offset anyway. `LibraryKinds` has the accesses that stay. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false
namespace Steps
open SystemLink SystemLink.Meaning LinkReference.TlsLower
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8} {Ready : L → Prop}
variable {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} {w : Std.U64} {rs : List bald_elf_abi.Rela} {j : Nat} {f : Form}

/-- What `apply` gets for the record. -/
abbrev given (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : ApplyInput (σ := σ) := Apply.input S r t n k (UScalar.hcast .I64 w) r.r_addend

/-- The part of the section for the new code. -/
abbrev piece (k : Std.Usize) (f : Form) : Nat × Nat := (k.val-f.back,f.code.length)

/-- Such a record, in an object with 64 bits. -/
structure Access (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  room : k.val+4 ≤ old.length
  symbol : Operand look Ready S n t w
  wide : S.obj.elf32 = false

/-- The variable is in this program and has an offset from the thread pointer. `fitting` says whether it fits. -/
structure Near (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (fitting : Bool) : Prop where
  valued : Valued look Ready S n w
  some_ : w ≠ 0#u64
  bound : tls.imported (given S r t n k w) = ok false
  fits : fitting = true ↔ Apply.Small 32 (SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val))
  /-- Only a shared library loads the offset from the GOT. -/
  exec : tls.shared_initial_exec (given S r t n k w) = ok false

/-- The call behind the access is the one that its form needs. -/
def Followed (rs : List bald_elf_abi.Rela) (j : Nat) (k : Std.Usize) (callee : Callee) : Prop :=
  ∃ r', rs[j+1]? = some r' ∧ r'.r_offset.val = k.val+callee.delta ∧ callee.codes.contains (row r').code = true

theorem Access.close (settled : Apply.Steady S) (h : Access look Ready S old r t n k w) (near : Near look Ready S r t n k w true) (s : Slice Std.U8) :
    Apply.Local s (given S r t n k w) ((w.val : Int)-S.layout.tp_addr.val) :=
  ⟨settled.shared,near.bound,h.wide,ThreadWritten.distance settled.gnu (Apply.Is.unsigned w) (Apply.Is.unsigned _),near.fits.mp rfl⟩

theorem Access.fresh (h : Access look Ready S old r t n k w) (src : S.src.val = old) {b : Nat} {s : Slice Std.U8} (long : f.back < b) (same : Same (k.val-f.back,b) s.val old) :
    Apply.Fresh s (given S r t n k w) f.back :=
  fresh_of (i := given S r t n k w) same (by omega) fun q _ => by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; rfl

/-- Bald and the claim mean the same relocation. -/
theorem Access.site {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} {s : Slice Std.U8} (h : Access look Ready S old r t n k w) (zero : S.base = 0#usize) (src : S.src.val = old) (some_ : t.val ≠ 0) (held : Held look Ready S rs old u c keeps i p)
    (size : s.val.length = old.length) : ThreadWritten.Site s (given S r t n k w) S.job.addr.val (c.data i) (row r) := by
  obtain ⟨_,code,_,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  exact { code := code, addend := addend, offset := offset, same := h.offset, size := by rw [held.size]; exact congrArg List.length src.symm
          data := fun q lt => by
            have lt' : q < old.length := by rw [← src]; exact lt
            rw [held.data q lt']
            congr 1
            exact (List.getElem_of_eq src lt).symm
          place := by rw [offset]; exact place_of zero .., room := by rw [size]; exact h.room }

/-- The file goes on behind a place inside the section. -/
theorem Held.more {u : List Std.U8} {c : Case} {i p q : Nat} (held : Held look Ready S rs old u c keeps i p) (lt : q < old.length) : (c.near (S.job.addr.val+q) 0).isSome = true := by
  have := Relr.Mapping.mapRange_subrange c.file.read.layout held.near q 0 (by have := held.same; omega) (by have := held.same; omega)
  unfold Case.near View.offset
  exact (congrArg Option.isSome this).trans rfl

/-- The offset from the thread pointer leads to the variable. -/
theorem Held.owns {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (held : Held look Ready S rs old u c keeps i p) (program : S.layout.shared = false) (valued : Valued look Ready S n w) (nonzero : w ≠ 0#u64) (mem : r ∈ rs) (some_ : loud r = true) (symbol : (row r).symbol = n.val)
    (thread : Case.threadCode (row r).code = true) (other : (row r).code ≠ 20 ∧ (row r).code ≠ 35) (named : c.label (c.link.key c.program.atoms[i]!.file (row r).symbol) ≠ Case.moduleBase) :
    c.owns (c.link.key c.program.atoms[i]!.file (row r).symbol) ((c.block.2 : Int)+SystemLink.reduce .signed ((w.val : Int)-S.layout.tp_addr.val)) 0 = true := by
  obtain ⟨template,pointer,_⟩ := held.thread ⟨n,w,valued,nonzero,r,mem,thread,symbol⟩
  rw [symbol] at named ⊢
  have inside := held.inside n w valued nonzero ⟨r,mem,thread,other.1,other.2,fun is => absurd (is.symm.trans program) (by decide),symbol⟩ named
  have here := held.here n w valued ⟨r,mem,some_,other.2,symbol,.program program (.inl nonzero)⟩ named
  refine owned (S := w.val) (.inr ⟨inside,template,here.stands _ _⟩) w.hBounds ?_
  rw [← pointer]
  unfold SystemLink.reduce
  push_cast
  omega

/-- Bald replaces descriptors in an executable, and in a library whose GOT has the offset of the variable. -/
def Gone (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop :=
  S.layout.shared = false ∨ S.layout.shared = true ∧ tls.shared_initial_exec (given S r t n k w) = ok true

/-- Then the claim expects none of them. -/
theorem Held.drops {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (held : Held look Ready S rs old u c keeps i p) (gone : Gone S r t n k w) (told : Says r t n k) (mem : r ∈ rs)
    (kind : [34,35,45].contains (row r).code = true) : keeps (c.link.key c.program.atoms[i]!.file (row r).symbol) = false := by
  rcases gone with program | ⟨library,exec⟩
  · refine held.together r mem kind false ⟨t,n,k,0#i64,0#i64,false,told.row.2.2.1,?_,by rw [program]; rfl⟩
    simp only [tls.shared_initial_exec,show (Apply.input S r t n k 0#i64 0#i64).layout.shared = false from program,ite_false,Bool.false_eq_true]
  · exact held.together r mem kind false ⟨t,n,k,_,_,true,told.row.2.2.1,exec,by rw [library]; rfl⟩

/-- In a library without that offset they stay. -/
theorem Held.stays {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (held : Held look Ready S rs old u c keeps i p) (library : S.layout.shared = true) (exec : tls.shared_initial_exec (given S r t n k w) = ok false)
    (told : Says r t n k) (mem : r ∈ rs) (kind : [34,35,45].contains (row r).code = true) : keeps (c.link.key c.program.atoms[i]!.file (row r).symbol) = true :=
  held.together r mem kind true ⟨t,n,k,_,_,false,told.row.2.2.1,exec,by rw [library]; rfl⟩

/-- Offsets count from the thread pointer there. -/
theorem Held.counts {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (held : Held look Ready S rs old u c keeps i p) (settled : Apply.Steady S) : counting c = c.block.2 := by
  unfold counting; rw [held.shared,settled.shared]; rfl

/-- The effect of a turn that replaces the code of `part`. -/
def replacing (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (kind : tls.Kind) (pair : Bool) (part : Nat × Nat) : Effect :=
  ⟨m,pair,part,Left (Ran I (given S r t n k w) kind pair old part) old part⟩

/-- **What all these accesses share**: `go` is what Bald does, and `good` says that the claim accepts it. -/
theorem Access.handled {kind : tls.Kind} {pair : Bool} {part : Nat × Nat} (h : Access look Ready S old r t n k w) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r)
    (kinds : t.val = 19 ∨ t.val = 20 ∨ t.val = 22 ∨ t.val = 34 ∨ t.val = 35 ∨ t.val = 44 ∨ t.val = 45 ∨ t.val = 50)
    (next : pair = true → ∃ r', rs[j+1]? = some r' ∧ loud r' = true ∧ (row r').code ≠ 20 ∧ (row r').code ≠ 34 ∧ (row r').code ≠ 45 ∧ (row r').code ≠ 1) (room : part.1+part.2 ≤ old.length) (some_ : 0 < part.2) (starts : part.1 ≤ k.val)
    (sent : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → apply I s (given S r t n k w) = tls.apply I s (given S r t n k w) kind)
    (go : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same part s.val old → ∃ u : Slice Std.U8, tls.apply I s (given S r t n k w) kind = ok (.Ok pair, u) ∧
      u.val.length = s.val.length ∧ ∀ q, Outside part q → u.val[q]? = s.val[q]?)
    (good : ∀ {c : Case} {keeps : Key → Bool} {i p : Nat} {u : List Std.U8} (start : Option Nat) (s v : Slice Std.U8), Held look Ready S rs old u c keeps i p → Apply.Roomy s → s.val.length = old.length → Same part s.val old →
      tls.apply I s (given S r t n k w) kind = ok (.Ok pair, v) → Stages.Code c (S.job.addr.val+part.1) (((v.val.drop part.1).take part.2).map (·.val)) →
      (pair = true → ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[rank rs j+1]? = some (row r')) →
      ∃ t, c.access S.job.addr.val c.program.atoms[i]!.file (c.data i) (row r) (c.data i).relocs[rank rs j+1]? start = some t ∧ t.ok = true ∧ t.change = part ∧ t.joined = pair ∧
        (t.descriptor = none ∨ t.descriptor = some (keeps (c.link.key c.program.atoms[i]!.file (row r).symbol))) ∧ (SectionMeans.anchors c c.program.atoms[i]!.file (row r) = true → t.start = some (counting c))) :
    Handled M D I look S relas old Ready rs j r (replacing I S old (rank rs j) r t n k w kind pair part) := by
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  refine { loud := loud_, record := rfl, next := next, some_ := some_, word := fun one => (by rw [code] at one; omega), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · exact thread_step (table i is) (h.symbol.goes ready settled zero told) kinds (by rw [next,is]; rfl) room (by have := h.room; omega) sent go
  intro c keeps i p u start held holds row_ _ follows _
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have constant := held.code_stays room some_ ⟨r,mem,by rw [code]; rcases kinds with e | e | e | e | e | e | e | e <;> rw [e] <;> rfl⟩
  have thread : Case.threadCode (row r).code = true := by rw [code]; rcases kinds with e | e | e | e | e | e | e | e <;> rw [e] <;> rfl
  refine ⟨thread_changed holds room held.near held.bytes constant (by rw [there]; exact thread) (by rw [there,offset]; exact starts) (fun s v big size same run filed => ?_) _,fun mark => ?_⟩
  · rw [there]
    obtain ⟨t,a,b,c',d,e,_⟩ := good start s v held big size same run filed follows
    exact ⟨t,a,b,c',d,e⟩
  · obtain ⟨v,_,_,same,s,big,size,fresh,run⟩ := holds
    have filed := code_in held.near held.bytes (lo := part.1) (m := part.2) (by have := held.same; omega) constant
    rw [← window same (Nat.le_refl _) (Nat.le_refl _)] at filed
    obtain ⟨t,a,_,_,_,_,e⟩ := good none s v held big size fresh run filed follows
    exact ⟨t,a,e mark⟩

/-- The rest of the section stays when new code is stored. -/
theorem put_rest {s : List Std.U8} {a q : Nat} {x : List Nat} (out : Outside (a,x.length) q) : (s.setSlice! a (Apply.codes x))[q]? = s[q]? := by
  rw [Apply.edited,ite_eq_right (by unfold Outside at out; dsimp only at out; simp only [Apply.codes,List.length_map]; omega)]

omit [Foreign σ] [ForeignCalls σ] in
theorem filed_of {c : Case} {base a back m : Nat} {v : Slice Std.U8} (start : back ≤ a) (filed : Stages.Code c (base+(a-back)) (((v.val.drop (a-back)).take m).map (·.val)))
    (more : (c.near (base+(a-back+m)) 0).isSome = true) : ThreadWritten.Filed c base v a back m :=
  ⟨by rw [Nat.add_sub_assoc start]; exact filed,by rw [show base+a-back+m = base+(a-back+m) by omega]; exact more⟩

/-- The calls of these forms are no such accesses themselves. -/
theorem followed {callee : Callee} (codes : ∀ x ∈ callee.codes, x ∈ [2,4,9,31,41]) (h : Followed rs j k callee) :
    ∃ r', rs[j+1]? = some r' ∧ loud r' = true ∧ (row r').code ≠ 20 ∧ (row r').code ≠ 34 ∧ (row r').code ≠ 45 ∧ (row r').code ≠ 1 := by
  obtain ⟨r',at_,_,code⟩ := h
  have := codes _ (List.contains_iff_mem.mp code)
  have nonzero : (row r').code ≠ 0 := by rintro e; rw [e] at this; simp at this
  refine ⟨r',at_,?_,?_,?_,?_,?_⟩
  · unfold loud; exact bne_iff_ne.mpr nonzero
  all_goals intro e; rw [e] at this; simp at this

/-- The claim finds the call, too. -/
theorem Followed.calls {callee : Callee} {u : List Std.U8} {c : Case} {keeps : Key → Bool} {i p : Nat} (h : Followed rs j k callee) (held : Held look Ready S rs old u c keeps i p) (at_ : rs[j]? = some r) (two : pairs (row r).code = true)
    (offset : (row r).offset = k.val) (follows : ∃ r', rs[j+1]? = some r' ∧ (c.data i).relocs[rank rs j+1]? = some (row r')) :
    ThreadRelax.Calls c c.program.atoms[i]!.file (row r) (c.data i).relocs[rank rs j+1]? callee := by
  obtain ⟨r',at',far,code⟩ := h
  obtain ⟨r2,at2,there⟩ := follows
  obtain rfl : r2 = r' := Option.some.inj (at2.symm.trans at')
  exact ⟨row r2,there,by rw [offset]; exact far,code,held.call j r r2 at_ two at'⟩

/-! ## Loads of an offset -/

/-- A load of the offset from the GOT, which becomes the form `f` with the offset in it. -/
structure Offset (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) (fitting : Bool) : Prop
    extends Access look Ready S old r t n k w, Near look Ready S r t n k w fitting where
  kind : t.val = 22 ∨ t.val = 44 ∨ t.val = 50
  addend : r.r_addend = (-4)#i64
  form : Apply.formOf t.val old k.val = some f
  start : f.back ≤ k.val
  /-- It isn't the last instruction of the section. -/
  more : k.val+4 < old.length

def Offset.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) : Effect :=
  replacing I S old m r t n k w .GotTpOffset false (piece k f)

/-- The forms with one instruction put the offset at the end, where the field was. -/
theorem single_form {code q : Nat} (kind : code = 22 ∨ code = 44 ∨ code = 50 ∨ code = 34 ∨ code = 45) (form : Apply.formOf code old q = some f) : ThreadWritten.Sound f ∧ f.code.length = f.back+4 := by
  rcases kind with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨v,w,one⟩ := ThreadWritten.initial_single form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · have one := ThreadWritten.apx_single (by decide) form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · obtain ⟨w,one⟩ := ThreadWritten.evex_single form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · obtain ⟨w,one,_⟩ := ThreadWritten.address_single form
    exact ⟨one.sound,by rw [one.long,one.back]⟩
  · have one := ThreadWritten.apx_single (by decide) form
    exact ⟨one.sound,by rw [one.long,one.back]⟩

/-- **Bald puts the offset into the instruction, and the claim accepts it.** -/
theorem Offset.handled (h : Offset look Ready S old r t n k w f true) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Offset.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨sound,long⟩ := single_form (by omega) h.form
  have start := h.start
  have more := h.more
  have close := h.close settled h.toNear
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by
    rw [show (given S r t n k w).rela.r_offset.val = k.val from h.offset,show (given S r t n k w).src.val = old from src]; exact h.room
  refine h.toAccess.handled settled.toWhole zero at_ table (by omega) nofun (by dsimp only; omega) (by dsimp only; omega) (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).2.2.1 kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed _ => ?_)
  · obtain ⟨u,run,is⟩ := Apply.initial_exec I s _ (close s) h.addend kind form (h.fresh src (by omega) same) after (by change k.val+4 ≤ s.val.length; omega) start
    exact ⟨u,run,by rw [is,replaced_length],fun q out => by rw [is]; exact replaced_rest (off := k.val) sound out⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  obtain ⟨v',run',_,good⟩ := ThreadWritten.initial_right (I := I) (h.site zero src some_ held size) (close s) h.addend kind form (h.fresh src (by omega) same) after start
  cases ParseRun.same (run.symm.trans run')
  have named := (held.layout_has h.valued mem loud_ symbol (by rw [code]; rcases kind with e | e | e <;> rw [e] <;> rfl) (.program settled.shared (.inl h.some_))).1
  obtain ⟨a,access,ok_,change,joined,plain⟩ := good c c.program.atoms[i]!.file _ start_ (filed_of start filed (held.more (q := k.val-f.back+f.code.length) (by omega))) (held.shared.trans settled.shared)
    (held.owns settled.shared h.valued h.some_ mem loud_ symbol (by rw [code]; rcases kind with e | e | e <;> rw [e] <;> rfl) (by rw [code]; omega) (by rw [symbol]; exact named))
  exact ⟨a,access,ok_,by rw [change,offset],joined,.inl plain,fun mark => by
    unfold SectionMeans.anchors at mark; rw [code] at mark; rcases kind with e | e | e <;> rw [e] at mark <;> cases mark⟩


/-! ## Accesses with a call -/

/-- The input, as the forms read it. -/
theorem Access.reads (h : Access look Ready S old r t n k w) (src : S.src.val = old) : (given S r t n k w).rela.r_offset.val = k.val ∧ (given S r t n k w).src.val = old := ⟨h.offset,src⟩

/-- General dynamic: the address of the variable comes from a call. -/
structure General (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (rs : List bald_elf_abi.Rela) (j : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form)
    (callee : Callee) (fitting : Bool) : Prop extends Access look Ready S old r t n k w, Near look Ready S r t n k w fitting where
  kind : t.val = 19
  form : (gdForm (Apply.ahead old k.val 4) (Apply.next old (k.val+4) 15)).or (gdForm (Apply.ahead old k.val 3) (Apply.next old (k.val+4) 15)) = some (f,callee)
  start : f.back ≤ k.val
  inside : k.val+12 ≤ old.length
  /-- It isn't the last code of the section. -/
  more : k.val-f.back+f.code.length < old.length
  call : Followed rs j k callee

def General.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) : Effect :=
  replacing I S old m r t n k w .GeneralDynamic true (piece k f)

theorem general_callee {a b behind : List Nat} {callee : Callee} (h : (gdForm a behind).or (gdForm b behind) = some (f,callee)) : ∀ x ∈ callee.codes, x ∈ [2,4,9,31,41] := by
  have one : ∀ a, ∀ f k, gdForm a behind = some (f,k) → ∀ x ∈ k.codes, x ∈ [2,4,9,31,41] := by
    intro a f k h
    unfold gdForm at h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; decide)
  cases e : gdForm a behind with
  | none => rw [e,Option.none_or] at h; exact one _ _ _ h
  | some x => rw [e,Option.some_or] at h; cases h; exact one _ _ _ e

/-- **Bald replaces the call by the thread pointer and the offset, and the claim accepts it.** -/
theorem General.handled {callee : Callee} (h : General look Ready S old rs j r t n k w f callee true) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (General.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨sound,_,_,_⟩ := ThreadWritten.general_shape h.form
  have start := h.start
  have more := h.more
  have close := h.close settled h.toNear
  obtain ⟨flat,same_⟩ := h.reads src
  have form := h.form
  rw [← same_,← flat] at form
  have inside : (given S r t n k w).rela.r_offset.val+12 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.inside
  have codes := general_callee h.form
  refine h.toAccess.handled settled.toWhole zero at_ table (.inl kind) (fun _ => followed codes h.call) (by dsimp only; omega) (by dsimp only; have := sound.field 12; have := (ThreadWritten.general_shape h.form).2.1; have := sound.field 12 this; omega) (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).1 kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed follows => ?_)
  · obtain ⟨u,run,is⟩ := Apply.general_dynamic I s _ (close s) h.exec form inside (by change k.val+f.code.length ≤ _; omega) start
    exact ⟨u,run,by rw [is,replaced_length],fun q out => by rw [is]; exact replaced_rest (off := k.val) sound out⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  obtain ⟨v',run',_,good⟩ := ThreadWritten.general_right (I := I) (h.site zero src some_ held size) (close s) kind h.exec form inside (by change k.val+f.code.length ≤ _; omega) start
  cases ParseRun.same (run.symm.trans run')
  have named := (held.layout_has h.valued mem loud_ symbol (by rw [code,kind]; rfl) (.program settled.shared (.inl h.some_))).1
  obtain ⟨a,access,ok_,change,joined,plain⟩ := good c c.program.atoms[i]!.file _ start_ (filed_of start filed (held.more more)) (h.call.calls held at_ (by rw [code,kind]; rfl) offset (follows rfl)) (held.shared.trans settled.shared)
    (held.owns settled.shared h.valued h.some_ mem loud_ symbol (by rw [code,kind]; rfl) (by rw [code]; omega) (by rw [symbol]; exact named))
  exact ⟨a,access,ok_,by rw [change,offset],joined,.inl plain,fun mark => by unfold SectionMeans.anchors at mark; rw [code,kind] at mark; cases mark⟩

/-- Local dynamic: the address of the whole block comes from a call. -/
structure Block (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (rs : List bald_elf_abi.Rela) (j : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form)
    (callee : Callee) : Prop extends Access look Ready S old r t n k w where
  kind : t.val = 20
  form : subForm 0 (Apply.ahead old k.val 3) (Apply.next old (k.val+4) 15) = some (f,callee)
  inside : k.val+callee.delta+4 ≤ old.length
  /-- It isn't the last code of the section. -/
  more : k.val-f.back+f.code.length < old.length
  call : Followed rs j k callee

def Block.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) : Effect :=
  replacing I S old m r t n k w .LocalDynamic true (piece k f)

theorem block_callee {a behind : List Nat} {callee : Callee} (h : subForm 0 a behind = some (f,callee)) : (∀ x ∈ callee.codes, x ∈ [2,4,9,31,41]) ∧ f.back = 3 ∧ 0 < f.code.length := by
  unfold subForm ldForm at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨by decide,rfl,by decide⟩)

/-- **Bald replaces the call by the thread pointer, and the claim accepts it.** -/
theorem Block.handled {callee : Callee} (h : Block look Ready S old rs j r t n k w f callee) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Block.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨codes,back,wide⟩ := block_callee h.form
  have start : 3 ≤ k.val := (Apply.ld_shape h.form).1.1
  have more := h.more
  obtain ⟨flat,same_⟩ := h.reads src
  have form := h.form
  rw [← same_,← flat] at form
  have inside : (given S r t n k w).rela.r_offset.val+callee.delta+4 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.inside
  refine h.toAccess.handled settled.toWhole zero at_ table (.inr (.inl kind)) (fun _ => followed codes h.call) (by dsimp only; omega) wide (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).2.1 kind) (fun s big size same => ?_) (fun {c keeps i p u} start_ s v held big size same run filed follows => ?_)
  · obtain ⟨u,run,is⟩ := Apply.local_dynamic I s (given S r t n k w) settled.shared h.wide (.inr ⟨settled.gnu,rfl⟩) form inside start big (by change k.val+f.code.length ≤ _; omega)
    exact ⟨u,run,by rw [is,Apply.edited_length],fun q out => by rw [is]; exact put_rest (by rw [← back]; exact out)⟩
  obtain ⟨v',run',_,good⟩ := ThreadWritten.module_right (I := I) (h.site zero src some_ held size) settled.shared h.wide settled.gnu kind form inside big (by change k.val+f.code.length ≤ _; omega)
  cases ParseRun.same (run.symm.trans run')
  have there := filed_of (by omega) filed (held.more more)
  rw [back] at there
  obtain ⟨a,access,ok_,change,joined,plain,from_⟩ := good c c.program.atoms[i]!.file _ start_ there (h.call.calls held at_ (by rw [code,kind]; rfl) offset (follows rfl)) (held.shared.trans settled.shared)
  exact ⟨a,access,ok_,by rw [change,offset],joined,.inl plain,fun _ => from_.trans (congrArg some (held.counts settled).symm)⟩

/-! ## Descriptors -/

/-- The address of a descriptor, for a variable or for the whole block. -/
structure Descriptor (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) (fitting : Bool) : Prop
    extends Access look Ready S old r t n k w, Near look Ready S r t n k w fitting where
  kind : t.val = 34 ∨ t.val = 45
  addend : r.r_addend = (-4)#i64
  form : Apply.formOf t.val old k.val = some f
  start : f.back ≤ k.val
  /-- It isn't the last instruction of the section. -/
  more : k.val+4 < old.length

def Descriptor.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) : Effect :=
  replacing I S old m r t n k w .Descriptor false (piece k f)

/-- **Bald loads the offset instead, and the claim accepts it.** -/
theorem Descriptor.handled (h : Descriptor look Ready S old r t n k w f true) (settled : Apply.Steady S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Descriptor.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨sound,long⟩ := single_form (by omega) h.form
  have start := h.start
  have more := h.more
  have close := h.close settled h.toNear
  obtain ⟨flat,same_⟩ := h.reads src
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by rw [flat,same_]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.room
  refine h.toAccess.handled settled.toWhole zero at_ table (by omega) nofun (by dsimp only; omega) (by dsimp only; omega) (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).2.2.2 kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed _ => ?_)
  · obtain ⟨u,run,is⟩ := Apply.descriptor I s _ (close s) h.exec kind form (h.fresh src (by omega) same) after (by change k.val+4 ≤ s.val.length; omega) start
    exact ⟨u,run,by rw [is,replaced_length],fun q out => by rw [is]; exact replaced_rest (off := k.val) sound out⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have site := h.site zero src some_ held size
  have there := filed_of start filed (held.more (q := k.val-f.back+f.code.length) (by omega))
  have thread : Case.threadCode (row r).code = true := by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
  by_cases named : c.label (c.link.key c.program.atoms[i]!.file (row r).symbol) = Case.moduleBase
  · obtain ⟨v',run',_,good⟩ := ThreadWritten.descriptor_base_right (I := I) site (close s) h.exec kind form (h.fresh src (by omega) same) after start
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,gone,from_⟩ := good c c.program.atoms[i]!.file (c.data i).relocs[rank rs j+1]? start_ there (held.shared.trans settled.shared) named
    have is : w = S.layout.tp_addr := by have := (held.block n w h.valued (by rw [← symbol]; exact named)).1; rwa [settled.shared] at this
    have pointer := (held.thread ⟨n,w,h.valued,h.some_,r,mem,thread,symbol⟩).2.1
    refine ⟨a,access,ok_,by rw [change,offset],joined,.inr (gone.trans (congrArg some (held.drops (w := w) (.inl settled.shared) ⟨h.info,h.offset,some_⟩ mem (by rw [code]; rcases h.kind with e | e <;> rw [e] <;> rfl)).symm)),fun _ => ?_⟩
    rw [from_,held.counts settled,is,← pointer]
    have small : S.layout.tp_addr.val < 2^64 := S.layout.tp_addr.hBounds
    unfold SystemLink.reduce
    push_cast
    congr 1
    omega
  · obtain ⟨v',run',_,good⟩ := ThreadWritten.descriptor_right (I := I) site (close s) h.addend h.exec kind form (h.fresh src (by omega) same) after start
    cases ParseRun.same (run.symm.trans run')
    obtain ⟨a,access,ok_,change,joined,gone⟩ := good c c.program.atoms[i]!.file (c.data i).relocs[rank rs j+1]? start_ there (held.shared.trans settled.shared) named (held.owns settled.shared h.valued h.some_ mem loud_ symbol thread (by rw [code]; omega) named)
    refine ⟨a,access,ok_,by rw [change,offset],joined,.inr (gone.trans (congrArg some (held.drops (w := w) (.inl settled.shared) ⟨h.info,h.offset,some_⟩ mem (by rw [code]; rcases h.kind with e | e <;> rw [e] <;> rfl)).symm)),fun mark => ?_⟩
    unfold SectionMeans.anchors at mark
    have not_ : ((row r).code == 20) = false := by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
    simp [not_,named] at mark

/-- The call through a descriptor. -/
structure Through (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Prop
    extends Access look Ready S old r t n k w where
  kind : t.val = 35
  gone : Gone S r t n k w
  call : (old[k.val]?).map (·.val) = some 0xff ∧ (old[k.val+1]?).map (·.val) = some 0x10

def Through.effect (I : Bool) (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) : Effect :=
  replacing I S old m r t n k w .DescriptorCall false (k.val,2)

/-- **The call goes, and the claim accepts it.** -/
theorem Through.handled (h : Through look Ready S old r t n k w) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Through.effect I S old (rank rs j) r t n k w) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  have room := h.room
  refine h.toAccess.handled settled zero at_ table (by omega) nofun (by dsimp only; omega) (Nat.succ_pos _) (Nat.le_refl _)
    (fun s big size => call_kind I (i := given S r t n k w) big (by rw [size]; change k.val+2 ≤ _; omega) kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed _ => ?_)
  · obtain ⟨u,run,is⟩ := Apply.descriptor_call I s (given S r t n k w) h.gone h.wide (by rw [size]; change k.val+2 ≤ _; omega)
    exact ⟨u,run,by rw [is,Apply.edited_length],fun q out => by rw [is]; exact put_rest out⟩
  have input : ThreadRelax.input (c.data i) (row r).offset 2 = [0xff,0x10] := by
    obtain ⟨one,two⟩ := h.call
    rw [List.getElem?_eq_getElem (by omega),Option.map_some] at one two
    unfold ThreadRelax.input
    rw [offset,held.size,ite_eq_left (by omega)]
    simp only [List.range_succ,List.range_zero,List.nil_append,List.map_append,List.map_cons,List.map_nil,List.cons_append,Nat.add_zero]
    rw [held.data _ (by omega),held.data _ (by omega),Option.some.inj one,Option.some.inj two]
  obtain ⟨v',run',_,good⟩ := ThreadWritten.descriptor_call_right (I := I) (h.site zero src some_ held size) h.gone h.wide kind input
  cases ParseRun.same (run.symm.trans run')
  obtain ⟨a,access,ok_,change,joined,gone⟩ := good c c.program.atoms[i]!.file (c.data i).relocs[rank rs j+1]? start_ (filed_of (Nat.zero_le _) filed (held.more (q := k.val-0+2) (by omega)))
  exact ⟨a,access,ok_,by rw [change,offset],joined,.inr (gone.trans (congrArg some (held.drops h.gone ⟨h.info,h.offset,some_⟩ (List.mem_of_getElem? at_) (by rw [code]; rw [h.kind]; rfl)).symm)),fun mark => by unfold SectionMeans.anchors at mark; rw [code,kind] at mark; cases mark⟩

/-! ## Offsets in the block -/

/-- An offset that code adds to the address of the whole block, which is the thread pointer in a program, and otherwise its start (`base`). -/
structure Within (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (rule : Rule) (fitting : Bool) : Prop where
  info : r.r_info.val = 2^32*n.val+t.val
  offset : r.r_offset.val = k.val
  kind : t.val = 17 ∨ t.val = 21
  is : X86.rule t.val = some rule
  room : k.val+rule.width ≤ old.length
  symbol : Valued look Ready S n w
  some_ : w ≠ 0#u64
  base : ∃ b, tls.dtp_base (given S r t n k w) = ok b ∧ Apply.At b (static S w.val).template
  fits : rule.holds (known S r t n k w rule).field.value = fitting

variable {rule : Rule}

/-- **Bald writes the offset, and the claim accepts it.** -/
theorem Within.handled (h : Within look Ready S old r t n k w rule true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) :
    Handled M D I look S relas old Ready rs j r (Plainfield.effect S old (rank rs j) r t n k w rule) := by
  have kind := h.kind
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have place := place_of zero r t n k (UScalar.hcast .I64 w) r.r_addend
  have quiet : [20,34,45].contains t.val = false := by rcases kind with e | e <;> rw [e] <;> rfl
  refine { loud := loud_, record := rfl, next := nofun, some_ := ?wide, word := fun one => (by rw [code] at one; omega), step := fun i i' is next l ready => ⟨l,ready,?_⟩, right := ?_ }
  case wide => rcases kind with e | e <;> (have is := h.is; rw [e] at is; cases is; exact Nat.succ_pos _)
  · refine goes_step (x := known S r t n k w rule) 0 (table i is) settled.guard h.is (h.symbol.goes ready settled zero told) (fun s _ _ => ?_) place h.fits (by rw [next,is]; rfl) (Nat.zero_le _) h.room
    obtain ⟨b,run,at'⟩ := h.base
    change Apply.Finds s (given S r t n k w) (static S w.val) t.val
    rcases kind with e | e <;> rw [e] <;> exact ⟨b,run,at',Apply.Is.unsigned w⟩
  intro c keeps i p u start held (field : Field (known S r t n k w rule) 0 old u) row_ from_ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet quiet ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have thread : Case.threadCode (row r).code = true := by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
  obtain ⟨template,pointer,first⟩ := held.thread ⟨n,w,h.symbol,h.some_,r,mem,thread,symbol⟩
  obtain ⟨named,here⟩ := held.layout_has h.symbol mem loud_ symbol (by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl) (.inr (by
    split
    · rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
    · exact .inl h.some_))
  have inside := held.inside n w h.symbol h.some_ ⟨r,mem,thread,by rw [code]; omega,by rw [code]; omega,fun _ => by rw [code]; exact kind,symbol⟩ named
  obtain ⟨executable,anchor⟩ := held.within ⟨r,mem,by rw [code]; exact kind⟩
  refine distance_right (x := known S r t n k w rule) (lead := 0) ⟨field,h.is,Nat.zero_le _,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,held.near,held.bytes,h.fits,(clear fun filled => by have := filled.1; rw [code] at this; omega).still (Nat.le_refl _) (Nat.le_refl _)⟩
    w.hBounds (.inr ⟨kind,?_⟩) (.inr ⟨by rw [there,symbol]; exact inside,template,by rw [there,symbol]; exact here.stands _ _⟩) _
  unfold counted
  rw [executable,ite_eq_left rfl,from_ anchor]
  change (if S.layout.shared then _ else _) = counting c
  unfold counting
  rw [held.shared]
  split
  · exact first
  · exact pointer

/-! ## Variables of libraries -/

/-- Only a library looks for the offset in its GOT. -/
theorem exec_shared {i : ApplyInput (σ := σ)} (h : tls.shared_initial_exec i = ok true) : i.layout.shared = true := by
  cases e : i.layout.shared with
  | true => rfl
  | false => simp [tls.shared_initial_exec,e] at h

/-- A library has the variable, or this file is one. The word of the GOT at `a` gets the variable's offset from the thread pointer. -/
structure Slotwise (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (x : tls.TlsSlot) (a : Nat) : Prop where
  far : tls.imported (given S r t n k w) = ok true ∨ S.layout.shared = true
  word : Apply.Holds (given S r t n k w) x a
  small : a < 2^64

/-- What the loop knows about a record that uses the word at `a`. -/
def loading (S : Section (σ := σ)) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) : Apply.Known :=
  {known S r t n k w (.whole (.slotRelative .threadOffset) 4 .signed) with meaning := {static S w.val with slot := fun _ => a}}

/-- The load of the offset from the GOT, which stays as it is. -/
structure Loaded (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) (fitting : Bool) : Prop
    extends Access look Ready S old r t n k w, Slotwise S r t n k w .TpOff a where
  addend : r.r_addend = (-4)#i64
  /-- The bytes of the instruction before the field. -/
  lead : t.val = 22 ∧ 3 ≤ k.val ∨ t.val = 44 ∧ 4 ≤ k.val ∨ t.val = 50 ∧ 6 ≤ k.val
  fits : (loading S r t n k w a).rule.holds (loading S r t n k w a).field.value = fitting

def leading (code : Nat) : Nat := if code = 22 then 3 else if code = 44 then 4 else 6

def Loaded.effect (S : Section (σ := σ)) (old : List Std.U8) (m : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (a : Nat) : Effect :=
  ⟨m,false,(k.val-leading t.val,4+leading t.val),Field (loading S r t n k w a) (leading t.val) old⟩

/-- **Bald writes the distance of the word, and the claim accepts it.** -/
theorem Loaded.handled {a : Nat} (h : Loaded look Ready S old r t n k w a true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Loaded.effect S old (rank rs j) r t n k w a) := by
  have lead := h.lead
  have told : Says r t n k := ⟨h.info,h.offset,by omega⟩
  obtain ⟨loud_,code,symbol,offset,addend⟩ := told.row
  have is : X86.rule t.val = some (.whole (.slotRelative .threadOffset) 4 .signed) := by rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl
  have start : leading t.val ≤ k.val := by unfold leading; rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> simpa
  have some_ : 0 < leading t.val := by unfold leading; split <;> [decide; split <;> decide]
  have fits := h.fits
  refine { loud := loud_, record := rfl, next := nofun, some_ := by change 0 < 4+_; omega, word := fun one => (by rw [code] at one; omega), step := fun i i' is' next l ready => ⟨l,ready,?_⟩, right := ?_ }
  · refine goes_step (x := loading S r t n k w a) (leading t.val) (table i is') settled.guard is (h.symbol.goes ready settled zero told) (fun s _ _ => ?_) (place_of zero ..) fits (by rw [next,is']; rfl) start h.room
    change Apply.Finds s (given S r t n k w) {static S w.val with slot := fun _ => a} t.val
    rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> exact ⟨h.addend,h.word,by
      cases shared : S.layout.shared with
      | true => exact .inl shared
      | false => exact .inr ⟨shared,.inl (h.far.resolve_right (by rw [shared]; decide))⟩⟩
  intro c keeps i p u from_ held (field : Field (loading S r t n k w a) (leading t.val) old u) row_ _ _ clear
  refine ⟨?_,fun mark => absurd ((told.quiet (by rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl) ..).symm.trans mark) (by decide)⟩
  have there : (c.data i).relocs[rank rs j]! = row r := row_
  clear row_
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have still : c.file.still (S.job.addr.val+k.val) 4 = true := (clear fun filled => by have := filled.1; rw [code] at this; omega).still (by change _+(k.val-_) ≤ _; omega) (by change _ ≤ _+(k.val-_)+(4+_); omega)
  have holds := held.threads n a ⟨h.small,_,_,_,_,_,_,symbol,.inl rfl,h.far,h.word⟩ ⟨r,mem,symbol,by rw [code]; rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl⟩
  exact slot_right (x := loading S r t n k w a) (lead := leading t.val) (t := .threadOffset) ⟨field,is,start,h.room,by rw [there]; exact code,by rw [there]; exact addend,by rw [there]; exact offset,rfl,held.size,held.data,held.near,held.bytes,fits,still⟩
    (by change slot_of t.val = _; unfold leading; rcases lead with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> rfl) (by change r.r_addend.val = -4; rw [h.addend]; rfl) h.small (by rw [there,symbol]; exact holds) nofun nofun _

/-- General dynamic for such a variable. -/
structure GeneralLoaded (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (rs : List bald_elf_abi.Rela) (j : Nat) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form)
    (callee : Callee) (a : Nat) (fitting : Bool) : Prop extends Access look Ready S old r t n k w, Slotwise S r t n k w .RelaxedTpOff a where
  kind : t.val = 19
  /-- A library also asks for the variable's module, unless its GOT has the offset anyway. -/
  through : Apply.Slotwise (given S r t n k w)
  form : (gdForm (Apply.ahead old k.val 4) (Apply.next old (k.val+4) 15)).or (gdForm (Apply.ahead old k.val 3) (Apply.next old (k.val+4) 15)) = some (f,callee)
  start : f.back ≤ k.val
  inside : k.val+12 ≤ old.length
  more : k.val-f.back+f.code.length < old.length
  call : Followed rs j k callee
  fits : fitting = true ↔ Apply.Small 32 (SystemLink.reduce .signed ((a : Int)-(given S r t n k w).place.val-(16-f.back : Int)))

/-- **Bald loads the offset instead of the call, and the claim accepts it.** -/
theorem GeneralLoaded.handled {callee : Callee} {a : Nat} (h : GeneralLoaded look Ready S old rs j r t n k w f callee a true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (General.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨sound,imm,_,_⟩ := ThreadWritten.general_shape h.form
  obtain ⟨sound',long',_⟩ := ThreadWritten.general_load h.form
  have twelve := sound.field 12 imm
  have start := h.start
  have more := h.more
  obtain ⟨flat,same_⟩ := h.reads src
  have form := h.form
  rw [← same_,← flat] at form
  have inside : (given S r t n k w).rela.r_offset.val+12 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.inside
  have codes := general_callee h.form
  have through := h.through
  refine h.toAccess.handled settled zero at_ table (.inl kind) (fun _ => followed codes h.call) (by dsimp only; omega) (by dsimp only; omega) (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).1 kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed follows => ?_)
  · obtain ⟨u,run,is⟩ := Apply.general_dynamic_slot I s _ through h.word h.wide form inside (by change k.val+f.code.length ≤ _; omega) start (h.fits.mp rfl)
    change u.val = Apply.replaced s.val (ThreadRelax.loading f) k.val _ at is
    exact ⟨u,run,by rw [is,replaced_length],fun q out => by rw [is]; exact replaced_rest (off := k.val) sound' (by rw [long']; exact out)⟩
  have mem : r ∈ rs := List.mem_of_getElem? at_
  obtain ⟨v',run',_,good⟩ := ThreadWritten.general_slot_right (I := I) (h.site zero src some_ held size) through h.word h.wide kind form inside (by change k.val+f.code.length ≤ _; omega) start (h.fits.mp rfl) (Int.natCast_nonneg _) (by have := h.small; omega)
  cases ParseRun.same (run.symm.trans run')
  have holds := held.threads n a ⟨h.small,_,_,_,_,_,_,symbol,.inr rfl,h.far,h.word⟩ ⟨r,mem,symbol,by rw [code,kind]; rfl⟩
  obtain ⟨x,access,ok_,change,joined,plain⟩ := good c c.program.atoms[i]!.file _ start_ (filed_of start filed (held.more more)) (h.call.calls held at_ (by rw [code,kind]; rfl) offset (follows rfl)) (by rw [symbol]; exact holds)
  exact ⟨x,access,ok_,by rw [change,offset],joined,.inl plain,fun mark => by unfold SectionMeans.anchors at mark; rw [code,kind] at mark; cases mark⟩

/-- A descriptor for such a variable. -/
structure DescriptorLoaded (look : Lookups L) (Ready : L → Prop) (S : Section (σ := σ)) (old : List Std.U8) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (w : Std.U64) (f : Form) (a : Nat) (fitting : Bool) : Prop
    extends Access look Ready S old r t n k w, Slotwise S r t n k w .RelaxedTpOff a where
  kind : t.val = 34 ∨ t.val = 45
  /-- It isn't the name for the whole block. -/
  named : (∃ a, Library look Ready S n a) ∨ Valued look Ready S n w ∧ w ≠ S.layout.tls_vaddr ∧ S.layout.shared = true
  through : Apply.Slotwise (given S r t n k w)
  addend : r.r_addend = (-4)#i64
  form : Apply.formOf t.val old k.val = some f
  start : f.back ≤ k.val
  more : k.val+4 < old.length
  fits : fitting = true ↔ Apply.Small 32 (SystemLink.reduce .signed ((a : Int)-4-(given S r t n k w).place.val))

/-- The field has the opcode two bytes before it. -/
theorem DescriptorLoaded.two {fitting : Bool} {a : Nat} (h : DescriptorLoaded look Ready S old r t n k w f a fitting) : 2 ≤ f.back := by
  rcases h.kind with e | e <;> have form := h.form <;> rw [e] at form
  · obtain ⟨w,one,_⟩ := ThreadWritten.address_single form; rw [one.back]; decide
  · rw [(ThreadWritten.apx_single (by decide) form).back]; decide

theorem DescriptorLoaded.scan {fitting : Bool} {a : Nat} (h : DescriptorLoaded look Ready S old r t n k w f a fitting) (src : S.src.val = old) :
    bald_reloc_scan.tlsdesc_relaxable (given S r t n k w).src (given S r t n k w).rela.r_offset ((given S r t n k w).rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) (given S r t n k w).obj.elf32 = ok true := by
  obtain ⟨flat,same_⟩ := h.reads src
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by rw [flat,same_]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.room
  have which : ((given S r t n k w).rtype = bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC) ↔ t.val = 45 := by
    change t = _ ↔ _
    rw [UScalar.eq_equiv]; simp [bald_elf_types.R_X86_64_CODE_4_GOTPC32_TLSDESC]
  have := Apply.descriptor_scan h.kind form after
  rw [show (given S r t n k w).obj.elf32 = false from h.wide]
  simpa only [which] using this

/-- **Bald loads the offset instead, and the claim accepts it**. -/
theorem DescriptorLoaded.handled {a : Nat} (h : DescriptorLoaded look Ready S old r t n k w f a true) (settled : Apply.Whole S) (zero : S.base = 0#usize) (src : S.src.val = old) (at_ : rs[j]? = some r)
    (table : ∀ (i : Std.Usize), i.val = j → bald_reloc_records.Relocations.at relas i = ok r) : Handled M D I look S relas old Ready rs j r (Descriptor.effect I S old (rank rs j) r t n k w f) := by
  have kind := h.kind
  have some_ : t.val ≠ 0 := by omega
  obtain ⟨loud_,code,symbol,offset,addend⟩ := (⟨h.info,h.offset,some_⟩ : Says r t n k).row
  obtain ⟨sound,long⟩ := single_form (by omega) h.form
  have start := h.start
  have more := h.more
  obtain ⟨flat,same_⟩ := h.reads src
  have form : Apply.formOf (given S r t n k w).rtype.val (given S r t n k w).src.val (given S r t n k w).rela.r_offset.val = some f := by rw [flat,same_]; exact h.form
  have after : (given S r t n k w).rela.r_offset.val+4 ≤ (given S r t n k w).src.val.length := by rw [flat,same_]; exact h.room
  have through := h.through
  have two := h.two
  refine h.toAccess.handled settled zero at_ table (by omega) nofun (by dsimp only; omega) (by dsimp only; omega) (Nat.sub_le _ _)
    (fun s big size => (thread_kind I (i := given S r t n k w) big (by rw [size]; exact h.room)).2.2.2 kind) (fun s _ size same => ?_) (fun {c keeps i p u} start_ s v held _ size same run filed _ => ?_)
  · obtain ⟨u,run,is⟩ := Apply.descriptor_slot I s _ through h.word (h.scan src) (by change 2 ≤ k.val; omega) (by change k.val+4 ≤ _; omega) (h.fits.mp rfl)
    refine ⟨u,run,by rw [is,Apply.edited_length,Apply.edited_length],fun q out => ?_⟩
    change q < k.val-f.back ∨ k.val-f.back+f.code.length ≤ q at out
    have off_ : (given S r t n k w).off.val = k.val := rfl
    rw [off_] at is
    rw [is,Apply.edited,ite_eq_right (by rw [Apply.little_length]; omega),Apply.edited,ite_eq_right (by simp only [Apply.codes,List.length_map,List.length_cons,List.length_nil]; omega)]
  have mem : r ∈ rs := List.mem_of_getElem? at_
  have thread : Case.threadCode (row r).code = true := by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
  have named : c.label (c.link.key c.program.atoms[i]!.file n.val) ≠ Case.moduleBase := by
    rcases h.named with ⟨b,library⟩ | ⟨valued,other,shared⟩
    · exact held.named n b library ⟨r,mem,thread,symbol⟩
    · intro is
      have := (held.block n w valued is).1
      rw [shared] at this
      exact other this
  have holds := held.threads n a ⟨h.small,_,_,_,_,_,_,symbol,.inr rfl,h.far,h.word⟩ ⟨r,mem,symbol,thread⟩
  obtain ⟨v',run',good⟩ := ThreadWritten.descriptor_slot_right (I := I) (h.site zero src some_ held size) through h.word h.addend kind form (h.fresh src (by omega) same) h.wide after (h.fits.mp rfl) (Int.natCast_nonneg _) (by have := h.small; omega)
  cases ParseRun.same (run.symm.trans run')
  have there := filed_of start filed (held.more (q := k.val-f.back+f.code.length) (by omega))
  change ThreadWritten.Filed c S.job.addr.val v k.val f.back f.code.length at there
  rw [long] at there
  obtain ⟨x,access,ok_,change,joined,gone⟩ := good c c.program.atoms[i]!.file (c.data i).relocs[rank rs j+1]? start_ there (by rw [symbol]; exact named) (by rw [symbol]; exact holds)
  refine ⟨x,access,ok_,by rw [change,offset]; change (k.val-f.back,f.back+4) = (k.val-f.back,f.code.length); rw [long],joined,.inr (gone.trans (congrArg some (held.drops (w := w) (h.through.imp And.left fun a => ⟨exec_shared a.1,a.1⟩) ⟨h.info,h.offset,some_⟩ mem (by rw [code]; rcases h.kind with e | e <;> rw [e] <;> rfl)).symm)),fun mark => ?_⟩
  unfold SectionMeans.anchors at mark
  have not_ : ((row r).code == 20) = false := by rw [code]; rcases kind with e | e <;> rw [e] <;> rfl
  rw [symbol] at mark
  simp [not_,named] at mark

#print axioms Offset.handled
#print axioms General.handled
#print axioms Block.handled
#print axioms Descriptor.handled
#print axioms Through.handled
#print axioms Within.handled
#print axioms Loaded.handled
#print axioms GeneralLoaded.handled
#print axioms DescriptorLoaded.handled
end Steps
