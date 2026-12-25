import OutputDynTags
import LoopRounds
import PartialLoop

/-! The entries of the dynamic section, for x86-64 and the command line of GNU ld. `entries` returns the tags in this list and no
others, in this order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_tags
open PartialLoop (Gives)
open bald_layout_merge_types (OutputSection OutputSectionId)
open bald_layout_types (DynInfo DynamicMetadata DynamicLayout)
namespace DynamicTags
set_option linter.unusedSimpArgs false
-- Only one of the two builds has checked sums.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # What the section should say -/

/-- A tag and its value. -/
abbrev Row := Int × Nat

abbrev rows (v : alloc.vec.Vec bald_elf_abi.Dyn) : List Row := v.val.map fun d => (d.d_tag.val,d.d_val.val)

abbrev number (x : OutputSectionId) : Nat := UScalar.val (ty := .U32) x
abbrev offset (x : bald_layout_types.DynStringOffset) : Nat := UScalar.val (ty := .U32) x

/-- What to write about a section. -/
def about (sections : Slice OutputSection) (id : OutputSectionId) (f : OutputSection → List Row) : List Row :=
  (sections.val[number id]?).elim [] f

/-- The same for one that a file can do without. -/
def perhaps (sections : Slice OutputSection) (id : Option OutputSectionId) (f : OutputSection → List Row) : List Row :=
  id.elim [] (about sections · f)

/-- A tag for the address and one for the size. -/
def extent (address size : Int) (s : OutputSection) : List Row := [(address,s.addr.val),(size,s.size.val)]

/-- Libraries, own name, search paths, filters and auditors. -/
def names (m : DynamicMetadata) : List Row :=
  m.needed_off.val.map (fun x => (1,offset x)) ++ m.soname_off.elim [] (fun x => [(14,offset x)]) ++
    m.runpath_off.elim [] (fun x => [(if m.legacy_rpath then 15 else 29,offset x)]) ++ m.filter_offs.val.map (fun x => (0x7fffffff,offset x)) ++
    m.auxiliary_offs.val.map (fun x => (0x7ffffffd,offset x)) ++ m.audit_off.elim [] (fun x => [(0x6ffffefc,offset x)]) ++
    m.depaudit_off.elim [] fun x => [(0x6ffffefb,offset x)]

/-- Symbols and strings that are loaded, and the hash tables. -/
def symbols (s : Slice OutputSection) (d : DynInfo) : List Row :=
  about s d.layout.dynsym_sec (fun t => if t.flags.val &&& 2 ≠ 0 then [(6,t.addr.val),(11,24)] else []) ++
    about s d.layout.dynstr_sec (fun t => if t.flags.val &&& 2 ≠ 0 then [(5,t.addr.val),(10,List.length (alloc.vec.Vec.val d.metadata.dynstr))] else []) ++
    perhaps s d.layout.hash_sec (fun t => [(4,t.addr.val)]) ++ perhaps s d.layout.gnu_hash_sec fun t => [(0x6ffffef5,t.addr.val)]

/-- A debugger finds the loader's list here, in a program whose dynamic section it can write to. -/
def debug (s : Slice OutputSection) (d : DynInfo) (shared : Bool) : List Row :=
  if shared then [] else about s d.layout.dynamic_sec fun t => if t.flags.val &&& 1 ≠ 0 then [(21,0)] else []

/-- How many relocations come first that only add the load address. -/
def relative (l : bald_output_dyn_tags.TableLayout) : List Row :=
  if 0 < l.relacount.val ∧ l.packed_size = none ∧ l.dynamic.layout.rela_dyn_sec.isSome then [(0x6ffffff9,l.relacount.val)] else []

/-- The functions that the loader calls. -/
def hooks (s : Slice OutputSection) (d : DynamicLayout) (init fini : Option Std.U64) : List Row :=
  init.elim [] (fun x => [(12,x.val)]) ++ fini.elim [] (fun x => [(13,x.val)]) ++
    perhaps s d.preinit_array_sec (extent 32 33) ++ perhaps s d.init_array_sec (extent 25 27) ++ perhaps s d.fini_array_sec (extent 26 28)

/-- Where the relocations are: in the given range, or in a section of their own. -/
def pool (s : Slice OutputSection) (l : bald_output_dyn_tags.TableLayout) (f : Nat → Nat → List Row) : List Row := match l.relocation_range with
  | some (a,n) => if n.val = 0 then [] else f a.val n.val
  | none => perhaps s l.dynamic.layout.rela_dyn_sec fun t => f t.addr.val t.size.val

/-- All relocations but those of the PLT. Android has a packed format with tags of its own. -/
def relocations (s : Slice OutputSection) (l : bald_output_dyn_tags.TableLayout) (android : Bool) : List Row :=
  pool s l (fun a n => l.packed_size.elim [(7,a),(8,n),(9,24)] fun p => [(0x60000011,a),(0x60000012,p.val)]) ++
    perhaps s l.dynamic.layout.relr_dyn_sec fun t =>
      if android then extent 0x6fffe000 0x6fffe001 t ++ [(0x6fffe003,8)] else extent 36 35 t ++ [(37,8)]

/-- The relocations of the PLT, the start of its slots, the code for thread-local descriptors, and marks for `-z mark-plt`. -/
def plt (s : Slice OutputSection) (l : bald_output_dyn_tags.TableLayout) : List Row := perhaps s l.dynamic.layout.rela_plt_sec fun t =>
  [(2,t.size.val),(20,7),(23,t.addr.val)] ++
    (match l.dynamic.layout.plt with
      | .None => []
      | .Reserved got => about s got fun g => [(3,g.addr.val)]
      | .Entries p => about s p.got fun g => [(3,g.addr.val)]) ++
    (l.dynamic.layout.tlsdesc.bind (·.lazy)).elim [] (fun z => about s z.code fun c =>
      [(0x6ffffef6,(c.addr.val+z.code_offset.val) % 2^64),(0x6ffffef7,(l.got_addr.val+z.resolver.val) % 2^64)]) ++
    match l.dynamic.layout.plt with
      | .Entries p => if l.mark_plt then about s p.code fun c => extent 0x70000000 0x70000001 c ++ [(0x70000003,16)] else []
      | _ => []

/-- The numbers of the symbols' versions, and the versions that this file needs and defines. -/
def versions (s : Slice OutputSection) (d : DynInfo) : List Row :=
  perhaps s d.layout.gnu_version_sec (fun t => [(0x6ffffff0,t.addr.val)]) ++
    perhaps s d.layout.gnu_version_r_sec (fun t => [(0x6ffffffe,t.addr.val),(0x6fffffff,d.metadata.verneeds.val.length)]) ++
    perhaps s d.layout.gnu_version_d_sec fun t => [(0x6ffffffc,t.addr.val),(0x6ffffffd,d.metadata.verdefs.val.length)]

/-- The flags, with a tag of its own for three of them. `--disable-new-dtags` leaves DT_FLAGS out unless the file has static TLS. -/
def flags (d : DynInfo) : List Row :=
  let f := d.layout.dt_flags.val
  (if f &&& 4 ≠ 0 then [(22,0)] else []) ++ (if f &&& 2 ≠ 0 then [(16,0)] else []) ++
    (if d.metadata.legacy_rpath ∧ f &&& 16 = 0 then if f &&& 8 ≠ 0 then [(24,0)] else [] else if f ≠ 0 then [(30,f)] else []) ++
    (if d.layout.gnu_flags_1.val ≠ 0 then [(0x6ffffdf4,d.layout.gnu_flags_1.val)] else []) ++
    if d.layout.dt_flags_1.val ≠ 0 then [(0x6ffffffb,d.layout.dt_flags_1.val)] else []

def tags (s : Slice OutputSection) (shared android : Bool) (init fini : Option Std.U64) (l : bald_output_dyn_tags.TableLayout) : List Row :=
  names l.dynamic.metadata ++ symbols s l.dynamic ++ debug s l.dynamic shared ++ relative l ++ hooks s l.dynamic.layout init fini ++
    relocations s l android ++ plt s l ++ versions s l.dynamic ++ flags l.dynamic

/-- A link for x86-64 with the command line of GNU ld has nothing from other processors and nothing of lld's. -/
structure Plain (l : bald_output_dyn_tags.TableLayout) : Prop where
  gnu : l.dynamic.metadata.lld = false
  memtag : l.dynamic.layout.memtag = none
  globals : l.dynamic.layout.memtag_globals = none
  signed : l.dynamic.layout.auth_relr = none
  variant : l.variant_cc = none
  registers : l.dynamic.metadata.sparc_registers.val = []

/-! # One step -/

theorem pushed (e : alloc.vec.Vec bald_elf_abi.Dyn) (tag : Std.I64) (value : Std.U64) :
    Gives (bald_output_dyn_tags.push e tag value) fun r => rows r = rows e ++ [(tag.val,value.val)] := by
  unfold bald_output_dyn_tags.push
  exact Gives.imp PartialLoop.pushed fun r is => by simp [rows,is]

theorem found (s : Slice OutputSection) (id : OutputSectionId) : Gives (bald_output_dyn_tags.«section» s id) fun t => s.val[number id]? = some t := by
  unfold bald_output_dyn_tags.«section» SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index
  refine Gives.step fun i is => ?_
  have is : i.val = number id := by
    simp only [bald_layout_merge_types.OutputSectionId.index,Result.ok.injEq] at is
    rw [← is,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (UScalar.hBounds (ty := .U32) id) (by scalar_tac))
  intro t ran
  simp only [Slice.index_usize] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl : y = t := by simpa using ran
    rw [← is]; simpa using eq

/-- Go on with what a part gives. -/
theorem after {α β : Type} {m : Result α} {f : α → Result β} {post : β → Prop} (p : α → Prop) (one : Gives m p)
    (two : ∀ x, p x → Gives (f x) post) : Gives (m >>= f) post := Gives.step fun x ran => two x (one x ran)

theorem about_found {s : Slice OutputSection} {id : OutputSectionId} {t : OutputSection} (h : s.val[number id]? = some t) (f : OutputSection → List Row) :
    about s id f = f t := by simp [about,h]

/-- A part that is empty without its section. -/
theorem optional {α : Type} {e : alloc.vec.Vec bald_elf_abi.Dyn} {o : Option α} {f : α → List Row} {m : Result (alloc.vec.Vec bald_elf_abi.Dyn)}
    (absent : o = none → m = ok e) (present : ∀ x, o = some x → Gives m fun r => rows r = rows e ++ f x) :
    Gives m fun r => rows r = rows e ++ o.elim [] f := by
  cases o with
  | none => rw [absent rfl]; exact Gives.ret (by simp)
  | some x => exact present x rfl

/-- The address of a section. -/
theorem addressed (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (id : OutputSectionId) (tag : Std.I64) :
    Gives (bald_output_dyn_tags.«section» s id >>= fun t => bald_output_dyn_tags.push e tag t.addr) fun r => rows r = rows e ++ about s id fun t => [(tag.val,t.addr.val)] :=
  after _ (found s id) fun t t_ => Gives.imp (pushed _ _ _) fun r is => by rw [is,about_found t_]

/-- Its address and its size. -/
theorem measured (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (id : OutputSectionId) (a b : Std.I64) :
    Gives (bald_output_dyn_tags.«section» s id >>= fun t => bald_output_dyn_tags.push e a t.addr >>= fun e => bald_output_dyn_tags.push e b t.size)
      fun r => rows r = rows e ++ about s id (extent a.val b.val) :=
  after _ (found s id) fun t t_ => after _ (pushed _ _ _) fun x x_ => Gives.imp (pushed _ _ _) fun r is => by
    rw [is,x_,about_found t_,List.append_assoc]; rfl

/-! # The parts -/

theorem hooked (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (d : DynamicLayout) (init fini : Option Std.U64) :
    Gives (bald_output_dyn_tags.push_hooks e s d init fini) fun r => rows r = rows e ++ hooks s d init fini := by
  unfold bald_output_dyn_tags.push_hooks
  refine after (fun r => rows r = rows e ++ init.elim [] fun x => [(12,x.val)]) ?_ fun a a_ =>
    after (fun r => rows r = rows a ++ fini.elim [] fun x => [(13,x.val)]) ?_ fun b b_ =>
    after (fun r => rows r = rows b ++ perhaps s d.preinit_array_sec (extent 32 33)) ?_ fun c c_ =>
    after (fun r => rows r = rows c ++ perhaps s d.init_array_sec (extent 25 27)) ?_ fun x x_ =>
    Gives.imp (p := fun r => rows r = rows x ++ perhaps s d.fini_array_sec (extent 26 28)) ?_ fun r r_ => ?_
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (measured _ _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (measured _ _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (measured _ _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · simp only [r_,x_,c_,b_,a_,hooks,List.append_assoc]

private theorem count {α : Type} (v : alloc.vec.Vec α) : (UScalar.cast .U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (alloc.vec.Vec.len v).hBounds (Nat.pow_le_pow_right (by decide) ?_))
  change System.Platform.numBits ≤ 64
  have := System.Platform.numBits_eq; omega

theorem versioned (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (d : DynInfo) :
    Gives (bald_output_dyn_tags.push_versions e s d) fun r => rows r = rows e ++ versions s d := by
  unfold bald_output_dyn_tags.push_versions
  refine after (fun r => rows r = rows e ++ perhaps s d.layout.gnu_version_sec fun t => [(0x6ffffff0,t.addr.val)]) ?_ fun a a_ =>
    after (fun r => r.2 = d.metadata ∧ rows r.1 = rows a ++
      perhaps s d.layout.gnu_version_r_sec fun t => [(0x6ffffffe,t.addr.val),(0x6fffffff,d.metadata.verneeds.val.length)]) ?_ fun b b_ =>
    Gives.imp (p := fun r => rows r = rows b.1 ++
      perhaps s d.layout.gnu_version_d_sec fun t => [(0x6ffffffc,t.addr.val),(0x6ffffffd,d.metadata.verdefs.val.length)]) ?_ fun r r_ => ?_
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (addressed _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · cases h : d.layout.gnu_version_r_sec with
    | none => exact Gives.ret ⟨rfl,by simp [perhaps]⟩
    | some x =>
      refine after _ (found s x) fun t t_ => after _ (pushed _ _ _) fun y y_ => ?_
      simp only [lift,bind_ok]
      refine after _ (pushed _ _ _) fun z z_ => Gives.ret ⟨rfl,?_⟩
      simp only [z_,y_,count,global_simps,perhaps,Option.elim_some,about_found t_,List.append_assoc]; rfl
  · obtain ⟨b,m⟩ := b
    obtain ⟨rfl,b_⟩ := b_
    dsimp only
    refine optional (fun h => by simp [h]) fun x h => ?_
    simp only [h]
    refine after _ (found s x) fun t t_ => after _ (pushed _ _ _) fun y y_ => ?_
    simp only [lift,bind_ok]
    refine Gives.imp (pushed _ _ _) fun z z_ => ?_
    simp only [z_,y_,count,global_simps,about_found t_,List.append_assoc]; rfl
  · simp only [r_,b_.2,a_,versions,List.append_assoc]

private theorem marked (f k : Std.U64) : ((f &&& k) != 0#u64) = decide (f.val &&& k.val ≠ 0) := by
  rw [Bool.eq_iff_iff]; simp [bne,UScalar.eq_equiv]

private theorem set_ (f : Std.U64) : (f != 0#u64) = decide (f.val ≠ 0) := by
  rw [Bool.eq_iff_iff]; simp [bne,UScalar.eq_equiv]

theorem when {e : alloc.vec.Vec bald_elf_abi.Dyn} {c p : Prop} [Decidable c] [Decidable p] (same : c ↔ p) {tag : Std.I64} {value : Std.U64} {n : Int} {m : Nat}
    (tag_ : tag.val = n) (value_ : value.val = m) :
    Gives (if c then bald_output_dyn_tags.push e tag value else ok e) fun r => rows r = rows e ++ if p then [(n,m)] else [] := by
  by_cases h : p
  · rw [ite_eq_left (same.mpr h),ite_eq_left h]
    exact Gives.imp (pushed _ _ _) fun r is => by rw [is,tag_,value_]
  · rw [ite_eq_right (mt same.mp h),ite_eq_right h]
    exact Gives.ret (by simp)

/-- The value of a named constant. -/
local macro "known" : tactic => `(tactic| first | rfl | (simp only [global_simps]; rfl))

theorem flagged (e : alloc.vec.Vec bald_elf_abi.Dyn) (d : DynInfo) (gnu : d.metadata.lld = false) :
    Gives (bald_output_dyn_tags.push_flags e d) fun r => rows r = rows e ++ flags d := by
  have b4 : bald_elf_types.DF_TEXTREL.val = 4 := by known
  have b2 : bald_elf_types.DF_SYMBOLIC.val = 2 := by known
  have b8 : bald_elf_types.DF_BIND_NOW.val = 8 := by known
  have b16 : bald_elf_types.DF_STATIC_TLS.val = 16 := by known
  unfold bald_output_dyn_tags.push_flags
  simp only [lift,bind_ok,gnu,Bool.false_eq_true,ite_false,set_]
  refine after _ (when decide_eq_true_iff (n := 22) (m := 0) (by known) rfl) fun a a_ =>
    after _ (when decide_eq_true_iff (n := 16) (m := 0) (by known) rfl) fun b b_ =>
    after (fun r => rows r = rows b ++ if d.metadata.legacy_rpath ∧ d.layout.dt_flags.val &&& 16 = 0 then
      if d.layout.dt_flags.val &&& 8 ≠ 0 then [(24,0)] else [] else if d.layout.dt_flags.val ≠ 0 then [(30,d.layout.dt_flags.val)] else []) ?_ fun c c_ =>
    after _ (when decide_eq_true_iff (n := 0x6ffffdf4) (by known) rfl) fun x x_ =>
    Gives.imp (when decide_eq_true_iff (n := 0x6ffffffb) (by known) rfl) fun r r_ => ?_
  · have static : d.layout.dt_flags &&& bald_elf_types.DF_STATIC_TLS = 0#u64 ↔ d.layout.dt_flags.val &&& 16 = 0 := by
      rw [UScalar.eq_equiv,UScalar.val_and,b16]; rfl
    simp only [static]
    by_cases old : d.metadata.legacy_rpath = true
    · by_cases st : d.layout.dt_flags.val &&& 16 = 0
      · simp only [old,st,ite_true,and_self]
        rw [← b8,← UScalar.val_and]
        exact when decide_eq_true_iff (by known) rfl
      · simp only [old,st,ite_true,ite_false,and_false]
        exact when decide_eq_true_iff (by known) rfl
    · simp only [old,ite_false,false_and]
      exact when decide_eq_true_iff (by known) rfl
  · simp only [r_,x_,c_,b_,a_,flags,UScalar.val_and,b4,b2,List.append_assoc]

private theorem alloc_ : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rw [Straight.shl _ _ (by decide)]; rfl
private theorem write_ : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rw [Straight.shl _ _ (by decide)]; rfl

theorem symbols_ (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (d : DynInfo) :
    Gives (bald_output_dyn_tags.push_symbols e .X86_64 s d) fun r => rows r = rows e ++ symbols s d := by
  unfold bald_output_dyn_tags.push_symbols
  simp only [alloc_,bind_ok,lift,marked,show (2#u64 : Std.U64).val = 2 from rfl]
  refine after _ (found s _) fun t t_ =>
    after (fun r => rows r = rows e ++ if t.flags.val &&& 2 ≠ 0 then [(6,t.addr.val),(11,24)] else []) ?_ fun a a_ =>
    after _ (found s _) fun u u_ =>
    after (fun r => rows r = rows a ++ if u.flags.val &&& 2 ≠ 0 then [(5,u.addr.val),(10,List.length (alloc.vec.Vec.val d.metadata.dynstr))] else []) ?_ fun b b_ =>
    after (fun r => rows r = rows b ++ perhaps s d.layout.hash_sec fun t => [(4,t.addr.val)]) ?_ fun c c_ =>
    Gives.imp (p := fun r => rows r = rows c ++ perhaps s d.layout.gnu_hash_sec fun t => [(0x6ffffef5,t.addr.val)]) ?_ fun r r_ => ?_
  · by_cases h : t.flags.val &&& 2 = 0
    · simp only [h,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false]; exact Gives.ret (by simp)
    · simp only [h,ne_eq,not_false_eq_true,decide_true,ite_true]
      refine after _ (pushed _ _ _) fun x x_ => ?_
      rw [show bald_layout_placement.sym_size .X86_64 = ok 24#u64 by simp [bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit],bind_ok]
      refine Gives.imp (pushed _ _ _) fun r is => ?_
      simp only [is,x_,global_simps,List.append_assoc]; rfl
  · by_cases h : u.flags.val &&& 2 = 0
    · simp only [h,ne_eq,not_true,decide_false,Bool.false_eq_true,ite_false]; exact Gives.ret (by simp)
    · simp only [h,ne_eq,not_false_eq_true,decide_true,ite_true]
      refine after _ (pushed _ _ _) fun x x_ => ?_
      simp only [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref,bind_ok]
      refine Gives.imp (pushed _ _ _) fun r is => ?_
      simp only [is,x_,count,global_simps,List.append_assoc]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (addressed _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h]; exact Gives.imp (addressed _ _ _ _) fun r is => by simp only [is,global_simps]; rfl
  · simp only [r_,c_,b_,a_,symbols,about_found t_,about_found u_,List.append_assoc]

/-! # Loops -/

/-- A loop that adds one row for each element. -/
theorem each {α : Type} (s : Slice α) (e : alloc.vec.Vec bald_elf_abi.Dyn) (f : α → Row)
    (body : core.slice.iter.Iter α × alloc.vec.Vec bald_elf_abi.Dyn →
      Result (ControlFlow (core.slice.iter.Iter α × alloc.vec.Vec bald_elf_abi.Dyn) (alloc.vec.Vec bald_elf_abi.Dyn)))
    (one : ∀ a n o, core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter α) = ok o → Gives (body (⟨s,n⟩,a)) fun r => match o.1 with
      | none => r = done a
      | some x => ∃ b, r = cont (o.2,b) ∧ rows b = rows a ++ [f x]) :
    Gives (loop body (⟨s,0⟩,e)) fun r => rows r = rows e ++ s.val.map f := by
  refine Gives.loops (fun q => ∃ n, q.1 = ⟨s,n⟩ ∧ rows q.2 = rows e ++ (s.val.take n).map f) ?_ ⟨0,rfl,by simp⟩
  rintro ⟨it,a⟩ ⟨n,rfl,a_⟩
  dsimp only at a_ ⊢
  cases rest : s.val.drop n with
  | nil =>
    refine Gives.imp (one a n _ (LoopRounds.noItem s n rest)) fun r is => ?_
    subst is
    rw [List.take_of_length_le (List.drop_eq_nil_iff.mp rest)] at a_
    exact a_
  | cons x xs =>
    refine Gives.imp (one a n _ (LoopRounds.item s n x xs rest).1) fun r is => ?_
    obtain ⟨b,rfl,b_⟩ := is
    refine ⟨n+1,rfl,?_⟩
    have here : s.val[n]? = some x := by
      have := congrArg (·[0]?) rest
      simpa using this
    dsimp only
    rw [b_,a_,List.take_add_one,here]; simp

private theorem wide (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (x.bv.setWidth 64).toNat = x.bv.toNat
  exact BitVec.toNat_setWidth_of_le (by decide)

private theorem names0 (s : Slice bald_layout_types.DynStringOffset) (e : alloc.vec.Vec bald_elf_abi.Dyn) :
    Gives (bald_output_dyn_tags.push_names_loop0 ⟨s,0⟩ e) fun r => rows r = rows e ++ s.val.map fun x => (1,offset x) := by
  unfold bald_output_dyn_tags.push_names_loop0
  refine each s e _ _ fun a n o at_ => ?_
  obtain ⟨x,it⟩ := o
  simp only [bald_output_dyn_tags.push_names_loop0.body,at_,bind_ok,uncurry,bald_layout_types.DynStringOffset.get,lift]
  cases x with
  | none => exact Gives.ret rfl
  | some x => exact after _ (pushed _ _ _) fun r is => Gives.ret ⟨r,rfl,by simp only [is,wide,global_simps]; rfl⟩

private theorem names1 (s : Slice bald_layout_types.DynStringOffset) (e : alloc.vec.Vec bald_elf_abi.Dyn) :
    Gives (bald_output_dyn_tags.push_names_loop1 ⟨s,0⟩ e) fun r => rows r = rows e ++ s.val.map fun x => (0x7fffffff,offset x) := by
  unfold bald_output_dyn_tags.push_names_loop1
  refine each s e _ _ fun a n o at_ => ?_
  obtain ⟨x,it⟩ := o
  simp only [bald_output_dyn_tags.push_names_loop1.body,at_,bind_ok,uncurry,bald_layout_types.DynStringOffset.get,lift]
  cases x with
  | none => exact Gives.ret rfl
  | some x => exact after _ (pushed _ _ _) fun r is => Gives.ret ⟨r,rfl,by simp only [is,wide,global_simps]; rfl⟩

private theorem names2 (s : Slice bald_layout_types.DynStringOffset) (e : alloc.vec.Vec bald_elf_abi.Dyn) :
    Gives (bald_output_dyn_tags.push_names_loop2 ⟨s,0⟩ e) fun r => rows r = rows e ++ s.val.map fun x => (0x7ffffffd,offset x) := by
  unfold bald_output_dyn_tags.push_names_loop2
  refine each s e _ _ fun a n o at_ => ?_
  obtain ⟨x,it⟩ := o
  simp only [bald_output_dyn_tags.push_names_loop2.body,at_,bind_ok,uncurry,bald_layout_types.DynStringOffset.get,lift]
  cases x with
  | none => exact Gives.ret rfl
  | some x => exact after _ (pushed _ _ _) fun r is => Gives.ret ⟨r,rfl,by simp only [is,wide,global_simps]; rfl⟩

theorem named (e : alloc.vec.Vec bald_elf_abi.Dyn) (m : DynamicMetadata) :
    Gives (bald_output_dyn_tags.push_names e m) fun r => rows r = rows e ++ names m := by
  have iter (v : alloc.vec.Vec bald_layout_types.DynStringOffset) : alloc.vec.IntoIteratorSharedVec.into_iter v = ok ⟨v.deref,0⟩ := by
    simp [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter]
  have deref (v : alloc.vec.Vec bald_layout_types.DynStringOffset) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  unfold bald_output_dyn_tags.push_names
  simp only [iter,bind_ok]
  refine after _ (names0 _ _) fun a a_ =>
    after (fun r => rows r = rows a ++ m.soname_off.elim [] fun x => [(14,offset x)]) ?_ fun b b_ =>
    after (fun r => rows r = rows b ++ m.runpath_off.elim [] fun x => [(if m.legacy_rpath then 15 else 29,offset x)]) ?_ fun c c_ =>
    after _ (names1 _ _) fun x x_ => after _ (names2 _ _) fun y y_ =>
    after (fun r => rows r = rows y ++ m.audit_off.elim [] fun x => [(0x6ffffefc,offset x)]) ?_ fun z z_ =>
    Gives.imp (p := fun r => rows r = rows z ++ m.depaudit_off.elim [] fun x => [(0x6ffffefb,offset x)]) ?_ fun r r_ => ?_
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h,bald_layout_types.DynStringOffset.get,lift,bind_ok]; exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,wide,global_simps]; rfl
  · refine optional (fun h => by simp only [h]) fun x h => ?_
    simp only [h,bald_layout_types.DynStringOffset.get,lift,bind_ok]
    cases m.legacy_rpath <;> simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;>
      exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,wide,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h,bald_layout_types.DynStringOffset.get,lift,bind_ok]; exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,wide,global_simps]; rfl
  · exact optional (fun h => by simp only [h]) fun x h => by simp only [h,bald_layout_types.DynStringOffset.get,lift,bind_ok]; exact Gives.imp (pushed _ _ _) fun r is => by simp only [is,wide,global_simps]; rfl
  · simp only [r_,z_,y_,x_,c_,b_,a_,names,deref,List.append_assoc]

private theorem rela : bald_elf_types.Arch.uses_rela .X86_64 = ok true := by simp [bald_elf_types.Arch.uses_rela]

theorem ranged (s : Slice OutputSection) (l : bald_output_dyn_tags.TableLayout) (gnu : l.dynamic.metadata.lld = false) (f : Nat → Nat → List Row) :
    Gives (bald_output_dyn_tags.relocation_range s l) fun r => (r.elim [] fun p => f p.1.val p.2.val) = pool s l f := by
  unfold bald_output_dyn_tags.relocation_range pool
  cases h : l.relocation_range with
  | some p =>
    obtain ⟨a,n⟩ := p
    have zero : n = 0#u64 ↔ n.val = 0 := by simp [UScalar.eq_equiv]
    change Gives (if n = 0#u64 then ok none else ok (some (a,n))) _
    simp only [zero]
    by_cases none_ : n.val = 0
    · simp only [none_,ite_true]; exact Gives.ret rfl
    · simp only [none_,ite_false]; exact Gives.ret rfl
  | none =>
    simp only
    cases h : l.dynamic.layout.rela_dyn_sec with
    | none =>
      simp only [core.option.Try.branch,bind_ok]
      intro r ran
      have : r = none := by simpa [core.option.FromResidual.from_residual] using ran.symm
      rw [this]; rfl
    | some id =>
      simp only [core.option.Try.branch,bind_ok]
      refine after _ (found s id) fun t t_ => ?_
      simp only [gnu,Bool.false_eq_true,ite_false]
      exact Gives.ret (by simp [perhaps,about_found t_])

theorem relocated (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (android : Bool) (l : bald_output_dyn_tags.TableLayout) (plain : Plain l) :
    Gives (bald_output_dyn_tags.push_relocations e .X86_64 s android l) fun r => rows r = rows e ++ relocations s l android := by
  have entry : bald_elf_types.Arch.reloc_entry_size .X86_64 = ok 24#u64 := by
    simp [bald_elf_types.Arch.reloc_entry_size,bald_elf_types.Arch.reloc_format,bald_elf_types.Arch.is_32bit,rela]; rfl
  have word : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 := by simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
  unfold bald_output_dyn_tags.push_relocations
  simp only [rela,bind_ok,entry,word,lift]
  let f (a n : Nat) : List Row := l.packed_size.elim [(7,a),(8,n),(9,24)] fun p => [(0x60000011,a),(0x60000012,p.val)]
  refine after _ (ranged s l plain.gnu f) fun o o_ =>
    after (fun r => rows r = rows e ++ o.elim [] fun p => f p.1.val p.2.val) ?_ fun a a_ =>
    after (fun r => rows r = rows a ++ perhaps s l.dynamic.layout.relr_dyn_sec fun t =>
      if android then extent 0x6fffe000 0x6fffe001 t ++ [(0x6fffe003,8)] else extent 36 35 t ++ [(37,8)]) ?_ fun b b_ => ?_
  · refine optional (fun h => by simp only [h]) fun p h => ?_
    simp only [h]
    cases packed : l.packed_size with
    | none =>
      simp only [core.option.Option.is_some,core.option.Option.is_none,core.option.Option.unwrap_or,Bool.false_eq_true,not_true,ite_true,ite_false,bind_ok,
        Option.isSome_none,Option.isNone_none]
      refine after _ (pushed _ _ _) fun x x_ => after _ (pushed _ _ _) fun y y_ => Gives.imp (pushed _ _ _) fun r is => ?_
      simp only [is,y_,x_,f,packed,global_simps,List.append_assoc]; rfl
    | some q =>
      simp only [core.option.Option.is_some,core.option.Option.is_none,core.option.Option.unwrap_or,Bool.false_eq_true,not_true,ite_true,ite_false,bind_ok,
        Option.isSome_some,Option.isNone_some,plain.gnu]
      refine after _ (pushed _ _ _) fun x x_ => after _ (pushed _ _ _) fun y y_ => Gives.ret ?_
      simp only [y_,x_,f,packed,global_simps,List.append_assoc]; rfl
  · refine optional (fun h => by simp only [h]) fun id h => ?_
    simp only [h]
    cases android <;> simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] <;>
      refine after _ (found s id) fun t t_ => after _ (pushed _ _ _) fun x x_ => after _ (pushed _ _ _) fun y y_ => Gives.imp (pushed _ _ _) fun r is => ?_
    all_goals simp only [is,y_,x_,global_simps,about_found t_,List.append_assoc]; rfl
  · simp only [bald_output_dyn_tags.auth_relr_section,plain.signed,bind_ok]
    refine Gives.ret ?_
    rw [b_,a_,o_]; simp only [relocations,List.append_assoc]; rfl

/-- A checked sum fits, and the other one wraps around. -/
private theorem wraps (x y : Std.U64) : (Std.U64.wrapping_add x y).val = (x.val+y.val) % 2^64 := by
  exact BitVec.toNat_add x.bv y.bv

private theorem sums (x y : Std.U64) : Gives (x+y) fun z => z.val = (x.val+y.val) % 2^64 := by
  intro z ran
  have := UScalar.add_equiv x y
  rw [ran] at this
  have small := z.hBounds
  rw [← this.2.1]
  exact (Nat.mod_eq_of_lt small).symm

theorem jumps (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (l : bald_output_dyn_tags.TableLayout) (id : OutputSectionId)
    (here : l.dynamic.layout.rela_plt_sec = some id) :
    Gives (bald_output_dyn_tags.«section» s id >>= fun t => bald_output_dyn_tags.push_plt e .X86_64 s t l) fun r => rows r = rows e ++ plt s l := by
  refine after _ (found s id) fun t t_ => ?_
  unfold bald_output_dyn_tags.push_plt
  simp only [rela,bind_ok,ite_true,lift]
  have none_ : bald_layout_types.DynamicPlt.reserved .None = ok none := rfl
  have code : bald_elf_types.Arch.is_x86_64 .X86_64 = ok true := by simp [bald_elf_types.Arch.is_x86_64]
  have other : bald_elf_types.Arch.is_ppc64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_ppc64]
  have arm : bald_elf_types.Arch.is_aarch64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_aarch64]
  have seven : (IScalar.hcast .U64 bald_elf_types.DT_RELA).val = 7 := by simp only [global_simps]; rfl
  have ppc : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Ppc32 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  refine after _ (pushed _ _ _) fun a a_ => after _ (pushed _ _ _) fun b b_ => after _ (pushed _ _ _) fun c c_ =>
    after (fun r => r.2 = l.dynamic.layout.plt ∧ rows r.1 = rows c ++ match l.dynamic.layout.plt with
      | .None => []
      | .Reserved got => about s got fun g => [(3,g.addr.val)]
      | .Entries p => about s p.got fun g => [(3,g.addr.val)]) ?_ fun d d_ => ?_
  · cases l.dynamic.layout.plt with
    | None => simp only [none_,bind_ok]; exact Gives.ret ⟨rfl,by simp⟩
    | Reserved got =>
      simp only [bald_layout_types.DynamicPlt.reserved,bind_ok]
      exact after _ (addressed _ _ _ _) fun r is => Gives.ret ⟨rfl,by simp only [is,global_simps]; rfl⟩
    | Entries p =>
      simp only [ppc,bind_ok,Bool.false_eq_true,ite_false]
      refine after _ (found s _) fun g g_ => after _ (pushed _ _ _) fun r is => Gives.ret ⟨rfl,by simp only [is,global_simps,about_found g_]; rfl⟩
  · obtain ⟨d,k⟩ := d
    obtain ⟨rfl,d_⟩ := d_
    dsimp only at d_ ⊢
    have lazy_ : core.option.Option.as_deref (core.ops.deref.DerefBoxInst bald_tlsdesc_types.Layout) l.dynamic.layout.tlsdesc = ok l.dynamic.layout.tlsdesc := by
      cases l.dynamic.layout.tlsdesc <;> simp [core.option.Option.as_deref,core.ops.deref.DerefBoxInst,alloc.boxed.Box.deref]
    have plan : core.option.Option.and_then bald_output_dyn_tags.push_plt.closure.Insts.CoreOpsFunctionFnOnceTupleShared4LayoutOptionLazy
        l.dynamic.layout.tlsdesc () = ok (l.dynamic.layout.tlsdesc.bind (·.lazy)) := by cases l.dynamic.layout.tlsdesc <;> rfl
    simp only [lazy_,bind_ok,plan]
    refine after (fun r => rows r = rows d ++ (l.dynamic.layout.tlsdesc.bind (·.lazy)).elim [] fun z => about s z.code fun c =>
      [(0x6ffffef6,(c.addr.val+z.code_offset.val) % 2^64),(0x6ffffef7,(l.got_addr.val+z.resolver.val) % 2^64)]) ?_ fun x x_ =>
      Gives.imp (p := fun r => rows r = rows x ++ match l.dynamic.layout.plt with
        | .Entries p => if l.mark_plt then about s p.code fun c => extent 0x70000000 0x70000001 c ++ [(0x70000003,16)] else []
        | _ => []) ?_ fun r r_ => ?_
    · refine optional (fun h => by simp only [h]) fun z h => ?_
      simp only [h]
      refine after _ (found s _) fun g g_ => ?_
      first
        | refine after _ (sums _ _) fun y y_ => after _ (pushed _ _ _) fun u u_ => after _ (sums _ _) fun v v_ => Gives.imp (pushed _ _ _) fun r is => ?_
          simp only [is,u_,y_,v_,global_simps,about_found g_,List.append_assoc]; rfl
        | refine after _ (pushed _ _ _) fun u u_ => Gives.imp (pushed _ _ _) fun r is => ?_
          simp only [is,u_,wraps,global_simps,about_found g_,List.append_assoc]; rfl
    · cases l.dynamic.layout.plt with
      | None => exact Gives.ret (by simp)
      | Reserved got => exact Gives.ret (by simp)
      | Entries p =>
        unfold bald_output_dyn_tags.push_plt_marks
        cases l.mark_plt with
        | false => simp only [Bool.false_eq_true,ite_false,other,arm,bind_ok]; exact Gives.ret (by simp)
        | true =>
          simp only [ite_true,code,bind_ok]
          refine after _ (found s _) fun g g_ => after _ (pushed _ _ _) fun u u_ => after _ (pushed _ _ _) fun v v_ => Gives.imp (pushed _ _ _) fun r is => ?_
          simp only [is,u_,v_,about_found g_,List.append_assoc]; rfl
    · have b_ : rows b = rows a ++ [(20,7)] := by rw [b_,seven]; simp only [global_simps]; rfl
      have a_ : rows a = rows e ++ [(2,t.size.val)] := by rw [a_]; simp only [global_simps]; rfl
      have c_ : rows c = rows b ++ [(23,t.addr.val)] := by rw [c_]; simp only [global_simps]; rfl
      simp only [r_,x_,d_,c_,b_,a_,plt,perhaps,here,Option.elim_some,about_found t_,List.append_assoc]; rfl

theorem unmarked (e : alloc.vec.Vec bald_elf_abi.Dyn) (s : Slice OutputSection) (d : DynamicLayout) (tags_ : d.memtag = none) (globals : d.memtag_globals = none) :
    bald_output_dyn_tags.push_memtag e s d = ok e := by
  unfold bald_output_dyn_tags.push_memtag
  simp only [tags_,globals,bind_ok]
  have tags_ : (bald_args_elf_formats.DT_AARCH64_MEMTAG).val = [1879048201#i64,1879048203#i64,1879048204#i64] := by
    simp only [global_simps]; rfl
  simp only [core.array.iter.IntoIter.into_iter,core.option.IntoIter.into_iter,core.iter.traits.iterator.Iterator.flatten.default,
    core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket,core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok,tags_]
  have stop : (core.iter.traits.iterator.IteratorIntoIterOption (Std.Array Bool 3#usize)).next ⟨none⟩ = ok (none,⟨none⟩) := rfl
  unfold bald_output_dyn_tags.push_memtag_loop
  refine LoopRounds.last ?_
  simp [bald_output_dyn_tags.push_memtag_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.array.iter.IntoIter.next,
    core.iter.adapters.flatten.Flatten.next,
    core.iter.adapters.flatten.FlatMap.finish _ _ _ (⟨none⟩ : core.option.IntoIter _) ⟨none⟩ () stop]

/-- `entries` returns the tags that the layout asks for, in this order, then zeros up to the size that the layout gave the section. -/
theorem listed (s : Slice OutputSection) (shared android : Bool) (init fini : Option Std.U64) (l : bald_output_dyn_tags.TableLayout) (plain : Plain l)
    (small : l.dynamic.layout.dyn_count.val ≤ Std.Usize.max) : Gives (bald_output_dyn_tags.entries .X86_64 s shared android init fini l) fun r => ∀ v, r = .Ok v →
      ∃ k, rows v = tags s shared android init fini l ++ (0,0) :: List.replicate k (0,0) ∧ v.val.length = l.dynamic.layout.dyn_count.val := by
  unfold bald_output_dyn_tags.entries
  simp only [lift,bind_ok]
  refine after _ (named _ _) fun a a_ => after _ (symbols_ _ _ _) fun b b_ =>
    after (fun r => rows r = rows b ++ debug s l.dynamic shared) ?_ fun c c_ =>
    after (fun r => rows r = rows c ++ relative l) ?_ fun d d_ =>
    after _ (hooked _ _ _ _ _) fun f f_ => after _ (relocated _ _ _ _ plain) fun g g_ =>
    after (fun r => rows r = rows g ++ plt s l) ?_ fun h h_ => ?_
  · cases shared with
    | true => exact Gives.ret (by simp [debug])
    | false =>
      simp only [Bool.false_eq_true,ite_false,write_,bind_ok,marked,show (1#u64 : Std.U64).val = 1 from rfl]
      refine after _ (found s _) fun t t_ => Gives.imp (when decide_eq_true_iff (n := 21) (m := 0) (by known) rfl) fun r is => ?_
      simp only [is,debug,Bool.false_eq_true,ite_false,about_found t_]
  · have some_ : l.relacount > 0#u64 ↔ 0 < l.relacount.val := Iff.rfl
    simp only [some_,core.option.Option.is_none,core.option.Option.is_some,rela,bind_ok,ite_true]
    unfold relative
    by_cases some_ : 0 < l.relacount.val
    · simp only [some_,ite_true,true_and]
      cases packed : l.packed_size with
      | some p => exact Gives.ret (by simp)
      | none =>
        cases dyn : l.dynamic.layout.rela_dyn_sec with
        | none => exact Gives.ret (by simp)
        | some id =>
          simp only [Option.isNone_none,Option.isSome_some,ite_true]
          refine Gives.imp (pushed _ _ _) fun r is => ?_
          simp only [is,global_simps,and_self,ite_true]; rfl
    · simp only [some_,ite_false,false_and]; exact Gives.ret (by simp)
  · cases here : l.dynamic.layout.rela_plt_sec with
    | none => exact Gives.ret (by simp [plt,perhaps,here])
    | some id => exact jumps _ s l id here
  · rw [unmarked _ _ _ plain.memtag plain.globals]
    simp only [bind_ok]
    refine after _ (versioned _ _ _) fun i i_ => after _ (flagged _ _ plain.gnu) fun j j_ => ?_
    simp only [plain.variant,bind_ok]
    have none_ : alloc.vec.IntoIteratorSharedVec.into_iter l.dynamic.metadata.sparc_registers = ok ⟨l.dynamic.metadata.sparc_registers.deref,0⟩ := by
      simp [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter]
    have empty : l.dynamic.metadata.sparc_registers.deref.val = [] := by simp [alloc.vec.Vec.deref,plain.registers]
    have skip : bald_output_dyn_tags.entries_loop ⟨l.dynamic.metadata.sparc_registers.deref,0⟩ j = ok j := by
      unfold bald_output_dyn_tags.entries_loop
      refine LoopRounds.last ?_
      simp only [bald_output_dyn_tags.entries_loop.body,LoopRounds.noItem _ 0 (by rw [empty]; rfl),bind_ok,uncurry]
    simp only [none_,skip,bind_ok]
    refine after _ (pushed _ _ _) fun m m_ => ?_
    have size : (UScalar.cast .Usize l.dynamic.layout.dyn_count : Std.Usize).val = l.dynamic.layout.dyn_count.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    split
    · exact Gives.step fun _ _ => Gives.ret fun v no => by cases no
    rename_i fits
    have fits : m.val.length ≤ l.dynamic.layout.dyn_count.val := by
      have fits : ¬ (UScalar.cast .U64 (alloc.vec.Vec.len m)).val > l.dynamic.layout.dyn_count.val := fits
      rw [count] at fits; omega
    refine after (fun r => r.val = m.val ++ List.replicate (l.dynamic.layout.dyn_count.val-m.val.length) ⟨bald_elf_types.DT_NULL,0#u64⟩) ?_ fun n n_ => ?_
    · intro r ran
      obtain ⟨r',run,is⟩ := Straight.result (alloc.vec.Vec.resize_spec bald_elf_abi.Dyn.Insts.CoreCloneClone m
        (UScalar.cast .Usize l.dynamic.layout.dyn_count) ⟨bald_elf_types.DT_NULL,0#u64⟩ rfl)
      rw [ran] at run
      obtain rfl : r = r' := by simpa using run
      rw [is,size]
      simp only [List.resize,ge_iff_le,Nat.zero_le,ite_true,List.take_of_length_le fits]
    refine Gives.ret fun v eq => ?_
    cases eq
    refine ⟨l.dynamic.layout.dyn_count.val-m.val.length,?_,by rw [n_]; simp; omega⟩
    have m_ : rows m = rows j ++ [(0,0)] := by rw [m_]; simp only [global_simps]; rfl
    have start_ : rows (alloc.vec.Vec.with_capacity bald_elf_abi.Dyn (UScalar.cast .Usize l.dynamic.layout.dyn_count)) = [] := by
      simp [rows,alloc.vec.Vec.with_capacity]
    have n_ : rows n = rows m ++ List.replicate (l.dynamic.layout.dyn_count.val-m.val.length) (0,0) := by
      simp only [rows,n_,List.map_append,List.map_replicate]
      congr 2
      simp only [global_simps]; rfl
    simp only [n_,m_,j_,i_,h_,g_,f_,d_,c_,b_,a_,start_,tags,List.append_assoc,List.nil_append]; rfl

/-- The tags that a loader knows besides the first ones: hash table, thread-local descriptors, versions, relocations, flags and the PLT of x86-64. -/
def ordinary : List Int := [0x6ffffef5,0x6ffffef6,0x6ffffef7,0x6ffffff0,0x6ffffff9,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x70000000,0x70000001,0x70000003]

/-- A tag that a loader knows, or the one of `-z unique`. The tags 17 to 19 are for relocations without addends, which x86-64 doesn't have. -/
def Fine (d : DynInfo) (p : Row) : Prop := (0 ≤ p.1 ∧ p.1 ≤ 37 ∧ p.1 ∉ [17,18,19]) ∨ p.1 ∈ ordinary ∨ p.1 = 0x6ffffdf4 ∧ d.layout.gnu_flags_1.val ≠ 0

private theorem fine_append {d : DynInfo} {a b : List Row} (x : ∀ p ∈ a, Fine d p) (y : ∀ p ∈ b, Fine d p) : ∀ p ∈ a ++ b, Fine d p :=
  fun p m => (List.mem_append.mp m).elim (x p) (y p)

private theorem fine_about {d : DynInfo} {s : Slice OutputSection} {id : OutputSectionId} {f : OutputSection → List Row} (each : ∀ t, ∀ p ∈ f t, Fine d p) :
    ∀ p ∈ about s id f, Fine d p := by
  intro p m
  unfold about at m
  cases h : s.val[number id]? with
  | none => simp [h] at m
  | some t => exact each t p (by simpa [h] using m)

private theorem fine_perhaps {d : DynInfo} {s : Slice OutputSection} {id : Option OutputSectionId} {f : OutputSection → List Row} (each : ∀ t, ∀ p ∈ f t, Fine d p) :
    ∀ p ∈ perhaps s id f, Fine d p := by
  cases id with
  | none => simp [perhaps]
  | some id => exact fine_about each

private theorem fine_option {α : Type} {d : DynInfo} {o : Option α} {f : α → List Row} (each : ∀ x, ∀ p ∈ f x, Fine d p) : ∀ p ∈ o.elim [] f, Fine d p := by
  cases o with
  | none => simp
  | some x => exact each x

private theorem fine_none {d : DynInfo} : ∀ p ∈ ([] : List Row), Fine d p := by simp

private theorem fine_cons {d : DynInfo} {a : Int} {v : Nat} {l : List Row} (is : (0 ≤ a ∧ a ≤ 37 ∧ a ∉ [17,18,19]) ∨ a ∈ ordinary ∨ a = 0x6ffffdf4 ∧ d.layout.gnu_flags_1.val ≠ 0)
    (rest : ∀ p ∈ l, Fine d p) : ∀ p ∈ (a,v) :: l, Fine d p :=
  fun p m => (List.mem_cons.mp m).elim (fun h => h ▸ is) (rest p)

/-- Bald writes no other tags, besides those that the command asks for by a name, that of `-z unique`, and the packed relocations of Android. -/
theorem known (s : Slice OutputSection) (shared : Bool) (init fini : Option Std.U64) (l : bald_output_dyn_tags.TableLayout) (plain : l.packed_size = none) :
    ∀ p ∈ tags s shared false init fini l, p ∈ names l.dynamic.metadata ∨ Fine l.dynamic p := by
  have rest : ∀ p ∈ symbols s l.dynamic ++ debug s l.dynamic shared ++ relative l ++ hooks s l.dynamic.layout init fini ++ relocations s l false ++ plt s l ++
      versions s l.dynamic ++ flags l.dynamic, Fine l.dynamic p := by
    simp only [symbols,debug,relative,hooks,relocations,plt,versions,flags,pool,extent,plain,Bool.false_eq_true,ite_false]
    repeat' first
      | exact fine_none
      | refine fine_append ?_ ?_
      | refine fine_cons (.inl (by decide)) ?_
      | refine fine_cons (.inr (.inl (by decide))) ?_
      | refine fine_cons (.inr (.inr ⟨rfl,by assumption⟩)) ?_
      | refine fine_about fun _ => ?_
      | refine fine_perhaps fun _ => ?_
      | refine fine_option fun _ => ?_
      | split
      | dsimp only [Option.elim]
  intro p m
  simp only [tags,List.append_assoc] at m
  rcases List.mem_append.mp m with m | m
  · exact .inl m
  · exact .inr (rest p (by simpa only [List.append_assoc] using m))

/-- Nothing in every table. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact ()
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.map.HashMap _ _)
  | exact (⟨[]⟩ : std.collections.hash.set.HashSet _) | constructor!)

def nothing : bald_output_dyn_tags.TableLayout := by blank
def section_ : OutputSection := by blank

/-- Room for nine tags. -/
def bare : bald_output_dyn_tags.TableLayout :=
  { nothing with dynamic := { nothing.dynamic with layout := { nothing.dynamic.layout with dyn_count := 9#u64 } } }

/-- One section that can be written, which stands for each table. -/
def one : Slice OutputSection := .from [{ section_ with addr := 4096#u64, size := 24#u64, flags := 3#u64 }] (by simp; scalar_tac)

/-- The assumptions of `listed` can hold together. -/
theorem plain_bare : Plain bare ∧ bare.dynamic.layout.dyn_count.val ≤ Std.Usize.max :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp only [bare]; scalar_tac⟩

-- Bald's code gives the symbols, their size, the strings, their size and DT_DEBUG.
#guard (match (bald_output_dyn_tags.entries .X86_64 one false false none none bare).match with
  | .ok (.Ok v) => some (rows v) | _ => none) = some [(6,4096),(11,24),(5,4096),(10,0),(21,0),(0,0),(0,0),(0,0),(0,0)]

#print axioms listed
#print axioms plain_bare
#print axioms known
end DynamicTags
