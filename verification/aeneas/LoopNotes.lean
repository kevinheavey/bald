import IfuncNotes
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the loop over a section notes: for each relocation the uses of symbols and the GOT slots that it asks for, and nothing else. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The name of row `i` of a section. -/
def ident (shndx i : Nat) : bald_input_types.SectionRelocationId := ⟨⟨BitVec.ofNat 32 shndx⟩,⟨BitVec.ofNat 32 i⟩⟩

theorem named_ (n i : Std.Usize) (h : n.val < 2^32) (k : i.val < 2^32) : bald_input_types.SectionRelocationId.from_usize_unchecked n i = ok (ident n.val i.val) := by
  have cut (x : Std.Usize) : (UScalar.cast .U32 x : Std.U32) = ⟨BitVec.ofNat 32 x.val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  obtain ⟨id,rid⟩ := site_id n i h k
  rw [rid]
  simp only [bald_input_types.SectionRelocationId.from_usize_unchecked,bald_input_types.SectionId.from_usize_unchecked,bald_input_types.RelocationId.from_usize_unchecked,
    bald_input_types.SectionRelocationId.new,lift,bind_ok,bind_tc_ok] at rid
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have : (core.num.U32.MAX).val = 2^32-1 := rfl; scalar_tac)
  have a : massert (n ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize)) = ok () := Straight.holds _ (by change n.val ≤ _; rw [top]; omega)
  have b : massert (i ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize)) = ok () := Straight.holds _ (by change i.val ≤ _; rw [top]; omega)
  simp only [a,b,bind_ok,bind_tc_ok,cut] at rid
  exact rid.symm

section
open Scan.Slots

theorem stays_inside (x : X86) (s : Full) (soft : s.flags &&& WEAK = 0#u8 ∨ s.rtype.val ∈ [4,31]) (moving : match s.gidx with
    | some _ => s.flags &&& 14#u8 ≠ 2#u8
    | none => ∀ x, s.cx.obj.symbols.val[s.si.val]? = some x → x.st_shndx.val ≠ 0xfff1) : X86.leaves_image x s = ok false := by
  have weak (strong : s.flags &&& WEAK = 0#u8) : local_zero_weak s.flags = ok false := by
    have : s.flags &&& 33#u8 ≠ 32#u8 := by
      have all : ∀ b : BitVec 8, b &&& 32#8 = 0#8 → b &&& 33#8 ≠ 32#8 := by decide +kernel
      intro h
      exact all s.flags.bv ((UScalar.eq_equiv_bv_eq _ _).mp strong) ((UScalar.eq_equiv_bv_eq _ _).mp h)
    simp only [local_zero_weak,GF_UNDEFINED_WEAK,GF_INTERPOSABLE,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
      show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,show (32#u8 ||| 1#u8 : Std.U8) = 33#u8 from by decide,lift,bind_ok,bind_tc_ok,this,decide_false]
  unfold X86.leaves_image
  split
  swap
  · rfl
  obtain ⟨b,rb⟩ : ∃ b : Bool, (match s.rtype with
      | 2#uscalar => ok true | 4#uscalar => ok true | 24#uscalar => ok true | 13#uscalar => ok true | 15#uscalar => ok true | 25#uscalar => ok true
      | 31#uscalar => ok true | _ => ok false : Result Bool) = ok b := by split <;> exact ⟨_,rfl⟩
  refine (Straight.pass rb _).trans ?_
  cases b
  · rfl
  simp only [ite_true]
  cases gi : s.gidx with
  | some g =>
    simp only [gi] at moving
    have absolute : absolute_global s.flags = ok false := by
      simp only [absolute_global,GF_RELAXABLE,GF_BASE_REL,GF_DYNAMIC,show (1#u8 <<< 1#i32 : Result Std.U8) = ok 2#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (1#u8 <<< 2#i32 : Result Std.U8) = ok 4#u8 by rw [Straight.shl _ _ (by decide)]; rfl,show (1#u8 <<< 3#i32 : Result Std.U8) = ok 8#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (2#u8 ||| 4#u8 : Std.U8) = 6#u8 from by decide,show (6#u8 ||| 8#u8 : Std.U8) = 14#u8 from by decide,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,moving,decide_false]
    obtain ⟨w,rw_⟩ : ∃ w, local_zero_weak s.flags = ok w := by
      simp only [local_zero_weak,GF_UNDEFINED_WEAK,GF_INTERPOSABLE,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift,bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩
    rcases soft with strong | call
    · simp only [weak strong,absolute,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · simp only [rw_,absolute,bind_ok,bind_tc_ok]
      cases w
      · rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at call
      rcases call with h | h
      · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq h]; exact (ite_eq_left rfl).trans ((Straight.pass (x := true) rfl _).trans rfl)
      · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq h]; exact (ite_eq_left rfl).trans ((Straight.pass (x := true) rfl _).trans rfl)
  | none =>
    simp only [gi] at moving
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) s.cx.obj.symbols s.si = ok s.cx.obj.symbols.val[s.si.val]? := rfl
    simp only [get,bind_ok,bind_tc_ok]
    cases row_ : s.cx.obj.symbols.val[s.si.val]? with
    | none => rfl
    | some y =>
      have := moving y row_
      have other : ¬y.st_shndx = bald_elf_abi.SHN_ABS := by
        simp only [bald_elf_abi.SHN_ABS]
        exact fun h => this (by rw [h]; rfl)
      simp only [core.option.Option.is_some_and,X86.leaves_image.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SymBool.call_once,bald_elf_abi.Sym.is_abs,other,decide_false]

/-- A type with a full class takes the full path, except for a call that an executable rewrites. -/
theorem full_path (x : X86) {z : Site} {s : Full} (at_ : Site_ z s) (text : X86Section) (weak : weak_without_plt z text = ok false) (c : Std.U8) (high : c &&& 12#u8 ≠ 0#u8)
    {a a' : Demands} (quiet : Noted c z a a') (away : s.rtype.val ∉ [19,20]) (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) :
    X86.site x c z text a = X86.full x s text a' (ident z.shndx.val z.index.val) := by
  obtain ⟨u,ru,si⟩ := at_.symbol
  have rtype : Site.rtype z = ok s.rtype := by rw [Site.rtype,← at_.row]; exact at_.type_
  have si_ : Site.si z = ok s.si := by
    simp only [Site.si,← at_.row,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,si]
  have gidx : Site.gidx z = ok s.gidx := by
    simp only [Site.gidx,si_,bind_ok,bind_tc_ok,← at_.file]
    exact at_.global
  have flags_ : Site.flags z = ok s.flags := by
    simp only [Site.flags,gidx,bind_ok,bind_tc_ok,← at_.file]
    exact at_.flags
  have built : bald_reloc_scan_x86_64.full_site z = ok s := by
    simp only [bald_reloc_scan_x86_64.full_site,rtype,si_,gidx,flags_,bind_ok,bind_tc_ok,← at_.file,← at_.row]
  have rewrites : X86.rewrites_call x z = ok false := by
    have n1 : s.rtype ≠ 19#u32 := fun e => away (by rw [e]; decide)
    have n2 : s.rtype ≠ 20#u32 := fun e => away (by rw [e]; decide)
    unfold X86.rewrites_call
    simp only [Site.shared,rtype,bind_ok,bind_tc_ok]
    split
    · simp only [n1,bald_elf_types.R_X86_64_TLSGD,ite_false]
    · split
      · rename_i h; exact absurd h n1
      · rename_i h; exact absurd h n2
      · rfl
  have rid := named_ z.shndx z.index small.1 small.2
  unfold Noted at quiet
  unfold X86.site
  simp only [(kind_exact c).1,(kind_exact c).2,lift,quiet,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
    show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,high,rid,rewrites,built]

/-- The mask on a global rules out interposition, undefined weak
references, absolute targets and IFUNCs. -/
private theorem image_flags (f : Std.U8) (eq : f &&& 61#u8 = 4#u8) :
    f.val % 2 = 0 ∧ f &&& 32#u8 = 0#u8 ∧ f &&& 14#u8 ≠ 2#u8 ∧ f &&& 16#u8 = 0#u8 := by
  have all : ∀ b : BitVec 8, b &&& 61#8 = 4#8 →
      b.toNat % 2 = 0 ∧ b &&& 32#8 = 0#8 ∧ b &&& 14#8 ≠ 2#8 ∧ b &&& 16#8 = 0#8 := by decide +kernel
  obtain ⟨even,strong,moving,plain⟩ := all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp eq)
  exact ⟨even,(UScalar.eq_equiv_bv_eq _ _).mpr strong,fun e => moving ((UScalar.eq_equiv_bv_eq _ _).mp e),
    (UScalar.eq_equiv_bv_eq _ _).mpr plain⟩

private theorem image_not_ifunc {cx : FileCx} {r : bald_elf_abi.Rela}
    (image : imageTarget cx true (row r).symbol = true) : ifuncsOf cx r = [] := by
  have none_ : ifuncAt cx r = none := by
    unfold imageTarget at image
    unfold ifuncAt
    cases e : globalAt cx (row r).symbol with
    | some g =>
      cases f : cx.global_flags.val[g.val]? with
      | none => simp [e,f] at image
      | some flags =>
        simp [e,f] at image
        simp only [f,Option.getD,(image_flags flags image).2.2.2,ite_true]
    | none =>
      cases s : cx.obj.symbols.val[(row r).symbol]? with
      | none => simp [e,s] at image
      | some sym =>
        simp [e,s] at image
        simp [image.2]
  simp [ifuncsOf,none_]

/-- On the full path a PC32 or PLT32 relocation with this target
has no error, no dynamic relocation and no GOT entry. -/
private theorem image_full (x : X86) (s : Full) (text : X86Section) (a : Demands)
    (id : bald_input_types.SectionRelocationId) (pc : s.rtype.val = 2 ∨ s.rtype.val = 4)
    (strong : s.flags &&& 32#u8 = 0#u8) (free : Full.interposable s = ok none)
    (stays : X86.leaves_image x s = ok false) :
    X86.full x s text a id = ok (.Ok 0#usize,a) := by
  have shared : Full.shared s = ok s.cx.shared := rfl
  have weak : Full.settled_weak s text.executable = ok false := by
    unfold Full.settled_weak
    simp only [shared,bind_ok,bind_tc_ok,weak_flag,WEAK,strong,bne_self_eq_false,lift,Bool.false_eq_true,ite_false,ite_self]
  have pc' : s.rtype = 2#u32 ∨ s.rtype = 4#u32 := pc.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  have reject : X86.reject_pie_absolute x s = ok (.Ok false) := by
    unfold X86.reject_pie_absolute
    rcases pc' with h | h <;> rw [h] <;> split
    all_goals first | rfl | (refine (Straight.pass (x := false) rfl _).trans rfl)
  have no_slot : X86.record_got_need x s text a = ok (.Ok 0#usize,a) := by
    unfold X86.record_got_need
    rcases pc' with h | h <;> rw [h] <;> rfl
  have short : s.rtype ≠ bald_elf_types.R_X86_64_PC64 := by rcases pc' with h | h <;> rw [h,bald_elf_types.R_X86_64_PC64] <;> decide
  unfold X86.full
  simp only [shared,reject,weak,stays,free,no_slot,short,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
  split
  · rcases pc' with h | h <;> rw [h] <;> exact (Straight.pass (x := false) rfl _).trans rfl
  · rfl


/-- The bypass has the same effect as running the ordinary relocation
site for any class byte, including one that selects the full path. -/
theorem image_site (ifuncs : Bool) (x : X86) (z : Site) (known : Listed z.cx)
    (text : X86Section) (c : Std.U8) (a : Demands) (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32)
    (skip : skipPC ifuncs z.cx z.rela = true) :
    X86.site x c z text a = ok (.Ok 0#usize,a) := by
  simp only [skipPC,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at skip
  obtain ⟨⟨⟨_,pc⟩,direct⟩,image⟩ := skip
  obtain ⟨u,ru,vu⟩ := symbol z.rela
  obtain ⟨t,rt,vt⟩ := code z.rela
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have : u.val < 2^32 := u.hBounds; scalar_tac)
  obtain ⟨g,rg,mem⟩ := listed z.cx (UScalar.cast .Usize u)
  have glob : globalAt z.cx (row z.rela).symbol = g := by
    rw [global_exact,cast] at rg
    simpa using rg
  unfold imageTarget at image
  rw [glob] at image
  have flag : ∀ k, g = some k → ∀ f, z.cx.global_flags.val[k.val]? = some f → f &&& 61#u8 = 4#u8 := by
    intro k found f flags_
    simpa [found,flags_] using image
  have even := fun k e f at_ => (image_flags f (flag k e f at_)).1
  obtain ⟨f,rf,clean,strong,moving⟩ := flag_of z.cx known.known g mem
    (fun f => f.val % 2 = 0 ∧ f &&& 32#u8 = 0#u8 ∧ f &&& 14#u8 ≠ 2#u8) (by decide)
    (fun k e f at_ => by
      obtain ⟨one,two,three,_⟩ := image_flags f (flag k e f at_)
      exact ⟨one,two,three⟩)
  let s : Full := ⟨z.cx,z.rela,t,UScalar.cast .Usize u,g,f⟩
  have at_ : Site_ z s := ⟨⟨rt,⟨u,ru,rfl⟩,rg,rf⟩,rfl,rfl⟩
  have gidx : Site.gidx z = ok g := by
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
  have flags_ : Site.flags z = ok f := by simp only [Site.flags,gidx,bind_ok,bind_tc_ok]; exact rf
  have weak := strong_name z text flags_ strong
  have quiet : Noted c z a a := by unfold Noted; rw [local_call_same a z (by simpa using direct),ite_self]
  by_cases low : c &&& 12#u8 = 0#u8
  · have free : Site.interposable z = ok none := by
      simp only [Site.interposable,gidx,bind_ok,bind_tc_ok]
      exact no_flag z.cx known.known g mem even
    unfold X86.site
    unfold Noted at quiet
    simp only [(kind_exact c).1,(kind_exact c).2,lift,quiet,weak,shift.1,shift.2,bind_ok,bind_tc_ok,
      Bool.false_eq_true,ite_false,show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,low,ite_true,free]
  have types : s.rtype.val = 2 ∨ s.rtype.val = 4 := by rw [show s.rtype.val = (row z.rela).code from vt]; exact pc
  have away : s.rtype.val ∉ [19,20] := by rcases types with h | h <;> rw [h] <;> decide
  rw [full_path x at_ text weak c low quiet away small]
  apply image_full x s text a _ types strong (Scan.Static.interposable s clean)
  apply stays_inside x s (.inl strong)
  dsimp only [s]
  cases g with
  | some _ => exact moving
  | none =>
    intro sym found
    rw [cast] at found
    simp [found] at image
    exact image.1

#print axioms stays_inside
#print axioms image_site


end

/-- One relocation adds these uses of symbols and these slots, and `left` to the fields that the loader may have to write. -/
structure Notes (uses : List (Id × ImportKind)) (new : List GotEntry) (left : List bald_input_types.SectionRelocationId) (a b : Demands) : Prop where
  honest : Honest b
  uses : ∀ x, x ∈ b.imports.val ↔ x ∈ a.imports.val ∨ x ∈ uses
  got : b.got.val = a.got.val ++ new
  grown : b.imports.val.length ≤ a.imports.val.length + 2
  words : b.absolute.val = a.absolute.val ++ left
  consumed : b.consumed_deferred = a.consumed_deferred
  named : b.relaxed_imports.val.length ≤ a.relaxed_imports.val.length + 1
  calls : called b ≤ called a + 1
  ifuncs : b.ifunc_targets = a.ifunc_targets ∧ b.canonical_ifuncs = a.canonical_ifuncs

theorem Notes.none {a : Demands} (h : Honest a) : Notes [] [] [] a a :=
  ⟨h,by simp,by simp,by omega,by simp,rfl,by omega,by omega,rfl,rfl⟩

/-- The lists have room for what `k` more relocations add. -/
structure Room (a : Demands) (k : Nat) : Prop where
  got : a.got.val.length + k ≤ Std.Usize.max
  uses : a.imports.val.length + 2 * k ≤ Std.Usize.max
  words : a.absolute.val.length + 2 * k ≤ Std.Usize.max
  noted : noted a + k ≤ Std.Usize.max
  relaxed : a.relaxed_imports.val.length + 2 * k ≤ Std.Usize.max
  calls : called a + k ≤ Std.Usize.max
  ifuncs : a.ifunc_targets.val.length + k ≤ Std.Usize.max
  stubs : stubs a + k ≤ Std.Usize.max

/-- A row behind a relaxed access asks for no slot and no use of its symbol. -/
theorem reference_adds (cx : FileCx) (listed_ : Listed cx) (shndx : Std.Usize) (r : bald_elf_abi.Rela) (out : Demands)
    (room : noted out < Std.Usize.max) (room' : out.relaxed_imports.val.length < Std.Usize.max) : ∃ b, note_reference cx shndx r out = ok b ∧
      b.got = out.got ∧ b.absolute = out.absolute ∧ b.imports = out.imports ∧ b.filter = out.filter ∧ b.gnu_hidden_calls = out.gnu_hidden_calls ∧
        (b.ifunc_targets = out.ifunc_targets ∧ b.canonical_ifuncs = out.canonical_ifuncs) ∧ noted b ≤ noted out + 1 ∧ b.relaxed_imports.val.length ≤ out.relaxed_imports.val.length + 1 := by
  have dynamic : bald_reloc_scan.GF_DYNAMIC = ok 8#u8 := by
    simp only [bald_reloc_scan.GF_DYNAMIC]; rw [Straight.shl _ _ (by decide)]; rfl
  obtain ⟨n,rn⟩ : ∃ n, bald_elf_abi.Rela.sym r = ok n := (symbol r).elim fun n h => ⟨n,h.1⟩
  obtain ⟨o,ro,mem⟩ := listed cx (UScalar.cast .Usize n)
  unfold note_reference
  simp only [rn,ro,lift,bind_ok,bind_tc_ok]
  cases o with
  | none => exact ⟨out,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,by omega,by omega⟩
  | some g =>
    have g_ := mem g rfl
    have at_ : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
    obtain ⟨f,rf,_⟩ := Straight.result (Slice.index_usize_spec cx.global_flags (UScalar.cast .Usize g) (by rw [at_]; exact listed_.known g g_))
    obtain ⟨x,rx⟩ : ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) cx.common.resolution.globals
        (UScalar.cast .Usize g) = ok x := by
      obtain ⟨x,rx,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec cx.common.resolution.globals (UScalar.cast .Usize g) (by rw [at_]; exact listed_.named g g_))
      exact ⟨x,by simpa using rx⟩
    obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec out.relaxed_imports g (by omega))
    have size : v.val.length = out.relaxed_imports.val.length + 1 := by simp [is]
    simp only [bald_input_types.GlobalId.index,rf,dynamic,rx,push,bind_ok,bind_tc_ok]
    cases (f &&& 8#u8 != 0#u8) <;> cases kind : x.def <;> simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    case false.DeferredUndef | true.DeferredUndef =>
      cases kept : out.consumed_deferred with
      | none =>
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (Std.Usize × Std.U64)) (shndx,r.r_offset) (by simp; scalar_tac))
        refine ⟨_,by simp only [core.option.Option.get_or_insert_with,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,Box.Insts.CoreDefaultDefault.default,
            alloc.vec.Vec.Insts.CoreDefaultDefault.default,uncurry,push,bind_ok,bind_tc_ok]; rfl,?_⟩
        refine ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,?_,by simp only [size]; omega⟩
        simp [noted,is,kept]
      | some old =>
        have few : old.val.length < Std.Usize.max := by simpa [noted,kept] using room
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec old (shndx,r.r_offset) few)
        refine ⟨_,by simp only [core.option.Option.get_or_insert_with,uncurry,push,bind_ok,bind_tc_ok]; rfl,?_⟩
        refine ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,?_,by simp only [size]; omega⟩
        simp [noted,is,kept]
    all_goals exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,by simp only [noted]; omega,by (try simp only [size]); omega⟩

/-- The one row that a relaxed access consumed. -/
theorem consumed_adds (cx : FileCx) (listed_ : Listed cx) (shndx : Std.Usize) (rows : Relocations) (one : count rows = 1) (out : Demands)
    (room : noted out < Std.Usize.max) (room' : out.relaxed_imports.val.length < Std.Usize.max) : ∃ b, note_consumed cx shndx rows out = ok b ∧
      b.got = out.got ∧ b.absolute = out.absolute ∧ b.imports = out.imports ∧ b.filter = out.filter ∧ b.gnu_hidden_calls = out.gnu_hidden_calls ∧
        (b.ifunc_targets = out.ifunc_targets ∧ b.canonical_ifuncs = out.canonical_ifuncs) ∧ noted b ≤ noted out + 1 ∧ b.relaxed_imports.val.length ≤ out.relaxed_imports.val.length + 1 := by
  obtain ⟨len,rl,vl⟩ := len_exact rows
  obtain ⟨r,here,_⟩ := read rows 0#usize (by rw [one]; decide)
  obtain ⟨b,rb,rest⟩ := reference_adds cx listed_ shndx r out room room'
  refine ⟨b,?_,rest⟩
  obtain ⟨j,add,add',vj⟩ := Straight.plusSize 0#usize 1#usize (by change 0 + 1 ≤ _; scalar_tac)
  have more : (0#usize : Std.Usize) < len := by change 0 < len.val; omega
  have over : ¬j < len := by change ¬j.val < len.val; rw [vj]; change ¬0 + 1 < _; omega
  unfold note_consumed note_consumed_loop
  refine (LoopRounds.more (y := (b,j)) ?_).trans (LoopRounds.last ?_)
  · simp only [note_consumed_loop.body,rl,more,ite_true,Relocations.at,here,core.option.Option.expect,Result.ofOption,uncurry,rb,add,add',lift,bind_ok,bind_tc_ok]
  · simp only [note_consumed_loop.body,rl,over,ite_false,bind_ok,bind_tc_ok]

/-- What the scan does with row `i`: it adds these uses and slots, and consumes `n` more rows. It lists every 64-bit word as a field that the loader may
have to write, and `left` says whether it does so for another reason. -/
structure Ready (x : X86) (cx : FileCx) (shndx : Std.Usize) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela)
    (uses : List (Id × ImportKind)) (new : List GotEntry) (n : Std.Usize) (left : Bool) : Prop where
  class_ : ∃ c, X86.class_of x cx.obj r = ok (.Ok c) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x c = ok (decide ((Scan.Static.row r).code = 1)) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x cx c = ok true ∧ ∀ a, Honest a → a.got.val.length < Std.Usize.max →
        a.imports.val.length + 1 < Std.Usize.max → a.absolute.val.length < Std.Usize.max → called a < Std.Usize.max → a.relaxed_imports.val.length < Std.Usize.max →
          ∃ b, X86.site x c ⟨cx,shndx,rows,i,r,true⟩ text a = ok (.Ok n,b) ∧ Notes uses new (if left then [ident shndx.val i.val] else []) a b
  few : new.length ≤ 1
  once : (Scan.Static.row r).code = 1 → left = false
  takes : n.val = 0 ∨ n.val = 1 ∧ i.val + 1 < count rows

private theorem still : 1#usize + 0#usize = ok 1#usize ∧ Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := by
  obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 0#usize (by change 1 ≤ _; scalar_tac)
  have : z = 1#usize := UScalar.eq_of_val_eq v
  subst this
  exact ⟨a,b⟩

private theorem two : 1#usize + 1#usize = ok 2#usize ∧ Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
  obtain ⟨z,a,b,v⟩ := Straight.plusSize 1#usize 1#usize (by change 2 ≤ _; scalar_tac)
  have : z = 2#usize := UScalar.eq_of_val_eq v
  subst this
  exact ⟨a,b⟩

/-- One round of the loop. -/
theorem round (ifuncs : Bool) (x : X86) (cx : FileCx) (listed_ : Listed cx) (machine : cx.obj.e_machine.val = 62) {head : bald_elf_abi.Shdr} (shndx : Std.Usize) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela)
    (here : Relocations.get rows i = ok (some r)) (lt : i.val < count rows) (small : shndx.val < 2^32 ∧ count rows < 2^32) (sec : cx.obj.sections.val[shndx.val]? = some head)
    {uses : List (Id × ImportKind)} {new : List GotEntry} {n : Std.Usize} {left : Bool} (ready : Ready x cx shndx text rows i r uses new n left)
    (a : Demands) (h : Honest a) (k : Nat) (room : Room a (k + 1 + n.val)) :
    ∃ m b, scan_relocation ifuncs (target (σ := σ)) x text cx (shndx,rows,i) true a = ok (.Ok m,x,text,b) ∧ m.val = 1 + n.val ∧
      Honest b ∧ (∀ y, y ∈ b.imports.val ↔ y ∈ a.imports.val ∨ y ∈ uses) ∧ b.got.val = a.got.val ++ new ∧
        b.absolute.val = a.absolute.val ++ (if decide ((Scan.Static.row r).code = 1) || left then [ident shndx.val i.val] else []) ∧
        b.ifunc_targets.val = a.ifunc_targets.val ++ (if ifuncs then ifuncsOf cx r else []) ∧
          (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++ (if ifuncs then stubsOf cx head r else []) ∧ Room b k := by
  obtain ⟨g0,u0,w0,n0,r0,c0,f0,s0⟩ := room
  have whole : count rows ≤ Std.Usize.max := by obtain ⟨len,_,vl⟩ := len_exact rows; rw [← vl]; scalar_tac
  obtain ⟨r',here',scratch⟩ := read rows i lt
  have : r' = r := by have := here'.symm.trans here; simpa using this
  subst this
  obtain ⟨_,at_⟩ := scratch none
  obtain ⟨c,cls,isWord,site⟩ := ready.class_
  have ordinary_class := classify_exact x cx r' true (ifuncs := ifuncs) c cls
  by_cases skip : skipPC ifuncs cx r' = true
  · -- The shortcut visits exactly one row. The site and IFUNC
    -- calculations it omits would have left every demand unchanged.
    simp only [skip,ite_true] at ordinary_class
    have quiet := image_site ifuncs x ⟨cx,shndx,rows,i,r',true⟩ listed_ text c a
      ⟨small.1,by change i.val < _; omega⟩ skip
    obtain ⟨b,run,adds⟩ := site.2 a h (by omega) (by omega) (by omega) (by omega) (by omega)
    have same : n = 0#usize ∧ b = a := by
      have := run.symm.trans quiet
      simpa using this
    obtain ⟨rfl,eq⟩ := same
    subst b
    have pc : (row r').code = 2 ∨ (row r').code = 4 := by
      simp only [skipPC,Bool.and_eq_true,decide_eq_true_eq] at skip
      exact skip.1.1.2
    have no_word : (row r').code ≠ 1 := by omega
    refine ⟨1#usize,a,?_,rfl,h,adds.uses,adds.got,?_,?_,?_,?_⟩
    · unfold scan_relocation
      simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,
        Bool.false_eq_true,ite_false,ordinary_class,quiet_debug,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.map_err]
    · simpa only [no_word,decide_false,Bool.false_or] using adds.words
    · cases ifuncs
      · simp
      simp [skipPC] at skip
      simp [image_not_ifunc skip.2.2]
    · cases ifuncs
      · simp
      simp [skipPC] at skip
      simp [stubsOf,image_not_ifunc skip.2.2]
    · constructor <;> omega
  simp only [skip,ite_false] at ordinary_class
  have rid := named_ shndx i small.1 (by omega)
  obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; omega)
  replace vj : j.val = i.val + 1 := vj
  have once := ready.once
  have isWord' := isWord
  generalize ew : decide ((Scan.Static.row r').code = 1) = word at isWord ⊢
  obtain ⟨a1,push1,same1,is1⟩ : ∃ a1 : Demands, (if word then (do
        let sri ← bald_input_types.SectionRelocationId.from_usize_unchecked shndx i
        let v ← alloc.vec.Vec.push a.absolute sri
        ok { a with absolute := v }) else ok a) = ok a1 ∧ a1 = {a with absolute := a1.absolute} ∧
          a1.absolute.val = a.absolute.val ++ (if word then [ident shndx.val i.val] else []) := by
    cases word
    · exact ⟨a,rfl,rfl,by simp⟩
    · obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute (ident shndx.val i.val) (by omega))
      exact ⟨{ a with absolute := v },by simp only [ite_true,rid,push,bind_ok,bind_tc_ok],rfl,by simp [is]⟩
  have few1 : a1.absolute.val.length ≤ a.absolute.val.length + 1 := by rw [is1]; cases word <;> simp
  have h1 : Honest a1 := by rw [same1]; exact h
  have e1 : a1.got = a.got ∧ a1.imports = a.imports ∧ a1.consumed_deferred = a.consumed_deferred ∧ a1.relaxed_imports = a.relaxed_imports ∧
      a1.gnu_hidden_calls = a.gnu_hidden_calls ∧ a1.ifunc_targets = a.ifunc_targets ∧ a1.canonical_ifuncs = a.canonical_ifuncs := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [same1]
  obtain ⟨eg,eu,en,er,ec,ef,es⟩ := e1
  have called1 : called a1 = called a := by simp only [called,ec]
  have noted1 : noted a1 = noted a := by simp only [noted,en]
  obtain ⟨need,run⟩ := site
  -- The IFUNC is noted before the rest.
  obtain ⟨a2,first,same2,if2,st2⟩ : ∃ a2, (if ifuncs then scan_ifunc (target (σ := σ)) x c ⟨cx,shndx,rows,i,r',true⟩ a1 else ok (.Ok (),a1)) = ok (.Ok (),a2) ∧
      a2 = {a1 with ifunc_targets := a2.ifunc_targets, canonical_ifuncs := a2.canonical_ifuncs} ∧ a2.ifunc_targets.val = a.ifunc_targets.val ++ (if ifuncs then ifuncsOf cx r' else []) ∧
        (a2.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++ (if ifuncs then stubsOf cx head r' else []) := by
    cases ifuncs
    · exact ⟨a1,rfl,rfl,by simp [ef],by simp [es]⟩
    · obtain ⟨b,run,same,x1,x2⟩ := ifunc_row (σ := σ) x c cx listed_ machine shndx rows i r' isWord' sec a1 (by rw [ef]; omega) (by simp only [stubs,es]; simp only [stubs] at s0; omega)
      rw [ef] at x1
      rw [es] at x2
      exact ⟨b,run,same,x1,x2⟩
  have e2 : a2.got = a1.got ∧ a2.imports = a1.imports ∧ a2.absolute = a1.absolute ∧ a2.consumed_deferred = a1.consumed_deferred ∧ a2.relaxed_imports = a1.relaxed_imports ∧
      a2.gnu_hidden_calls = a1.gnu_hidden_calls := by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [same2]
  obtain ⟨fg,fu,fw,fn_,fr,fc⟩ := e2
  have h2 : Honest a2 := by rw [same2]; exact h1
  have few_ : (if ifuncs then ifuncsOf cx r' else []).length ≤ 1 := by
    split
    · unfold ifuncsOf; split
      · simp
      · cases ifuncAt cx r' <;> simp
    · simp
  have fewer : (if ifuncs then stubsOf cx head r' else []).length ≤ 1 := by
    split
    · unfold stubsOf; split
      · unfold ifuncsOf; split
        · simp
        · cases ifuncAt cx r' <;> simp
      · simp
    · simp
  have size (d : Demands) : stubs d = ((d.canonical_ifuncs.map (·.val)).getD []).length := by
    unfold stubs
    cases d.canonical_ifuncs <;> rfl
  have fb : a2.ifunc_targets.val.length ≤ a.ifunc_targets.val.length + 1 := by rw [if2,List.length_append]; omega
  have sb : stubs a2 ≤ stubs a + 1 := by rw [size,size,st2,List.length_append]; omega
  replace eg : a2.got = a.got := fg.trans eg
  replace eu : a2.imports = a.imports := fu.trans eu
  replace en : a2.consumed_deferred = a.consumed_deferred := fn_.trans en
  replace er : a2.relaxed_imports = a.relaxed_imports := fr.trans er
  replace is1 : a2.absolute.val = a.absolute.val ++ (if word then [ident shndx.val i.val] else []) := by rw [fw]; exact is1
  replace few1 : a2.absolute.val.length ≤ a.absolute.val.length + 1 := by rw [fw]; exact few1
  replace called1 : called a2 = called a := by simp only [called,fc] at called1 ⊢; exact called1
  obtain ⟨b,site,adds⟩ := run a2 h2 (by rw [eg]; omega) (by rw [eu]; omega) (by omega) (by rw [called1]; omega) (by rw [er]; omega)
  have ib : b.ifunc_targets.val = a.ifunc_targets.val ++ (if ifuncs then ifuncsOf cx r' else []) := by rw [adds.ifuncs.1]; exact if2
  have cb : (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++ (if ifuncs then stubsOf cx head r' else []) := by rw [adds.ifuncs.2]; exact st2
  have fb : b.ifunc_targets.val.length ≤ a.ifunc_targets.val.length + 1 := by rw [adds.ifuncs.1]; exact fb
  have sb : stubs b ≤ stubs a + 1 := by simp only [stubs,adds.ifuncs.2] at sb ⊢; exact sb
  have gb : b.got.val.length ≤ a.got.val.length + 1 := by rw [adds.got,eg,List.length_append]; have := ready.few; omega
  have ub := adds.grown
  have wb : b.absolute.val.length ≤ a.absolute.val.length + 2 := by rw [adds.words,is1]; cases word <;> cases left <;> simp
  have both : b.absolute.val = a.absolute.val ++ (if word || left then [ident shndx.val i.val] else []) := by
    rw [adds.words,is1]
    cases word
    · simp
    · rw [once (by simpa using ew)]
      simp
  have kb := adds.calls
  rw [called1] at kb
  have nb : noted b = noted a := by simp only [noted,adds.consumed,en]
  have rb := adds.named
  rw [er] at rb
  rw [eu] at ub
  rcases ready.takes with zero | ⟨one,more⟩
  · have : n = 0#usize := UScalar.eq_of_val_eq zero
    subst this
    refine ⟨1#usize,b,?_,rfl,adds.honest,fun y => by rw [adds.uses,eu],by rw [adds.got,eg],both,ib,cb,?_⟩
    · unfold scan_relocation
      cases ifuncs
      · have : a1 = a2 := by simpa using first
        subst this
        simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ordinary_class,quiet_debug,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,need,add,add',lift,ite_true,scan_exact,site,bne_self_eq_false,still.1,still.2]
      · have first : scan_ifunc (target (σ := σ)) x c ⟨cx,shndx,rows,i,r',true⟩ a1 = ok (.Ok (),a2) := first
        simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ordinary_class,quiet_debug,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,need,add,add',lift,ite_true,scan_exact,site,bne_self_eq_false,still.1,still.2,first]
    · constructor
      · omega
      · omega
      · omega
      · rw [nb]; omega
      · omega
      · omega
      · omega
      · omega
  · have : n = 1#usize := UScalar.eq_of_val_eq one
    subst this
    replace g0 : a.got.val.length + (k + 1 + 1) ≤ _ := g0
    replace u0 : a.imports.val.length + 2 * (k + 1 + 1) ≤ _ := u0
    replace w0 : a.absolute.val.length + 2 * (k + 1 + 1) ≤ _ := w0
    replace n0 : noted a + (k + 1 + 1) ≤ _ := n0
    replace c0 : called a + (k + 1 + 1) ≤ _ := c0
    replace f0 : a.ifunc_targets.val.length + (k + 1 + 1) ≤ _ := f0
    replace s0 : stubs a + (k + 1 + 1) ≤ _ := s0
    replace r0 : a.relaxed_imports.val.length + 2 * (k + 1 + 1) ≤ _ := r0
    obtain ⟨p,q,rp,rq,cq⟩ := taken rows j 1#usize (by change j.val + 1 ≤ _; omega)
    obtain ⟨b',rcb,g,w,u,f,h',ifs,m,l⟩ := consumed_adds cx listed_ shndx q cq b (by rw [nb]; omega) (by omega)
    refine ⟨2#usize,b',?_,rfl,?_,fun y => by rw [u,adds.uses,eu],by rw [g,adds.got,eg],by rw [w]; exact both,by rw [ifs.1]; exact ib,by rw [ifs.2]; exact cb,?_⟩
    · unfold scan_relocation
      cases ifuncs
      · have : a1 = a2 := by simpa using first
        subst this
        simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ordinary_class,quiet_debug,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,need,add,add',lift,ite_true,scan_exact,site,
          show ((1#usize : Std.Usize) != 0#usize) = true by decide,rp,rq,rcb,two.1,two.2]
      · have first : scan_ifunc (target (σ := σ)) x c ⟨cx,shndx,rows,i,r',true⟩ a1 = ok (.Ok (),a2) := first
        simp only [core.mem.maybe_uninit.MaybeUninit.uninit,at_,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ordinary_class,quiet_debug,
          core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,isWord,push1,need,add,add',lift,ite_true,scan_exact,site,
          show ((1#usize : Std.Usize) != 0#usize) = true by decide,rp,rq,rcb,two.1,two.2,first]
    · intro keys is
      rw [u]
      exact adds.honest keys (f ▸ is)
    · constructor
      · rw [g]; omega
      · rw [u]; omega
      · rw [w]; omega
      · omega
      · omega
      · have : called b' = called b := by simp only [called,h']
        rw [this]; omega
      · rw [ifs.1]; omega
      · have : stubs b' = stubs b := by simp only [stubs,ifs.2]
        rw [this]; omega

/-- The demands `b` are `a` with these uses, slots, fields for the loader, IFUNCs that need a slot, and IFUNCs that need a PLT entry with their address, and have room for what `k` more relocations add. -/
structure Grows (uses : List (Id × ImportKind)) (new : List GotEntry) (left : List bald_input_types.SectionRelocationId)
    (ifuncs stub : List bald_got_key.GotTarget) (k : Nat) (a b : Demands) : Prop where
  honest : Honest b
  uses : ∀ y, y ∈ b.imports.val ↔ y ∈ a.imports.val ∨ y ∈ uses
  got : b.got.val = a.got.val ++ new
  words : b.absolute.val = a.absolute.val ++ left
  ifuncs : b.ifunc_targets.val = a.ifunc_targets.val ++ ifuncs
  stub : (b.canonical_ifuncs.map (·.val)).getD [] = (a.canonical_ifuncs.map (·.val)).getD [] ++ stub
  room : Room b k

/-- What all rows of a section ask for. -/
def whole {α : Type} (rows : Relocations) (f : Nat → List α) : List α := (List.range (count rows)).flatMap f

/-- The fields that the loader may have to write. -/
def fields (shndx : Nat) (left : Nat → Bool) (i : Nat) : List bald_input_types.SectionRelocationId := if left i then [ident shndx i] else []

/-- **A loaded section.** The scan adds exactly the uses and the slots that its relocations ask for, in their order. The row that a rewritten
call consumes asks for nothing of its own. -/
theorem section_notes (ifuncs : Bool) (x : X86) (cx : FileCx) (listed_ : Listed cx) (machine : cx.obj.e_machine.val = 62) (once : cx.common.all_errors = false) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (n : Nat → Std.Usize) (left : Nat → Bool)
    (named stub : Nat → List bald_got_key.GotTarget)
    (ready : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (∀ j, j + 1 = i.val → (n j).val = 0) →
      ∃ other, left i.val = (decide ((Scan.Static.row r).code = 1) || other) ∧ Ready x cx shndx text rows i r (uses i.val) (new i.val) (n i.val) other ∧
        named i.val = (if ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if ifuncs then stubsOf cx head r else []))
    (quiet : ∀ i, (n i).val = 1 → uses (i + 1) = [] ∧ new (i + 1) = [] ∧ (n (i + 1)).val = 0 ∧ left (i + 1) = false ∧ named (i + 1) = [] ∧ stub (i + 1) = [])
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations ifuncs (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows named) (whole rows stub) more out b := by
  let keep (i : Nat) (x' : X86) (s : X86Section) (b : Demands) : Prop :=
    x' = x ∧ s = text ∧ i ≤ count rows ∧ (∀ j, j + 1 = i → (n j).val = 0) ∧ Honest b ∧ b.got.val = out.got.val ++ (List.range i).flatMap new ∧
      (∀ y, y ∈ b.imports.val ↔ y ∈ out.imports.val ∨ ∃ k < i, y ∈ uses k) ∧ b.absolute.val = out.absolute.val ++ (List.range i).flatMap (fields shndx.val left) ∧
        b.ifunc_targets.val = out.ifunc_targets.val ++ (List.range i).flatMap named ∧
          (b.canonical_ifuncs.map (·.val)).getD [] = (out.canonical_ifuncs.map (·.val)).getD [] ++ (List.range i).flatMap stub ∧ Room b (count rows + more - i)
  suffices steps : ∀ x' s a (i : Std.Usize), i.val < count rows → keep i.val x' s a → ∃ m x'' s' a',
      scan_relocation ifuncs (target (σ := σ)) x' s cx (shndx,rows,i) true a = ok (.Ok m,x'',s',a') ∧
        1 ≤ m.val ∧ i.val + m.val ≤ count rows ∧ keep (i.val + m.val) x'' s' a' by
    obtain ⟨x',s,b,run,same,still,_,_,h,got,use,words,names_,stubs_,last⟩ := scan_keeps ifuncs target cx shndx rows true head is loaded once keep steps x text out
      ⟨rfl,rfl,Nat.zero_le _,by simp,honest,by simp,by simp,by simp,by simp,by simp,room⟩
    refine ⟨b,by rw [run,same,still],h,fun y => ?_,got,words,names_,stubs_,by rw [Nat.add_sub_cancel_left] at last; exact last⟩
    rw [use]
    simp only [whole,List.mem_flatMap,List.mem_range]
  rintro x' s a i lt ⟨rfl,still,_,before,h,got,use,words,names_,stubs_,room⟩
  replace still : s = text := still
  subst still
  obtain ⟨r,here,_⟩ := read rows i lt
  obtain ⟨other,isLeft,ready,isNamed,isStub⟩ := ready i r here before
  have fits : i.val + 1 + (n i.val).val ≤ count rows := by rcases ready.takes with z | ⟨z,_⟩ <;> omega
  obtain ⟨m,b,run,vm,hb,ub,gb,kb,ib,cb,rb⟩ := round ifuncs x' cx listed_ machine shndx s rows i r here lt small is ready a h (count rows + more - (i.val + 1 + (n i.val).val))
    (by rw [show count rows + more - (i.val + 1 + (n i.val).val) + 1 + (n i.val).val = count rows + more - i.val by omega]; exact room)
  refine ⟨m,x',s,b,run,by omega,by omega,rfl,rfl,by omega,?_,hb,?_,?_,?_,?_,?_,by rw [show i.val + m.val = i.val + 1 + (n i.val).val by omega]; exact rb⟩
  · intro j e
    rcases ready.takes with z | ⟨z,_⟩
    · have : j = i.val := by omega
      rw [this]; exact z
    · have : j = i.val + 1 := by omega
      rw [this]; exact (quiet _ z).2.2.1
  · rcases ready.takes with z | ⟨z,_⟩
    · rw [gb,got,show i.val + m.val = i.val + 1 by omega,List.range_succ]
      simp
    · rw [gb,got,show i.val + m.val = i.val + 1 + 1 by omega,List.range_succ,List.range_succ]
      simp [(quiet _ z).2.1]
  · intro y
    rw [ub,use]
    rcases ready.takes with z | ⟨z,_⟩
    · rw [show i.val + m.val = i.val + 1 by omega]
      simp only [Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left,or_assoc]
    · rw [show i.val + m.val = i.val + 1 + 1 by omega]
      simp only [Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left,or_assoc,(quiet _ z).1,List.not_mem_nil,or_false]
  · rw [← isLeft] at kb
    rcases ready.takes with z | ⟨z,_⟩
    · rw [kb,words,show i.val + m.val = i.val + 1 by omega,List.range_succ]
      simp [fields]
    · rw [kb,words,show i.val + m.val = i.val + 1 + 1 by omega,List.range_succ,List.range_succ]
      simp [fields,(quiet _ z).2.2.2.1]
  · rw [← isNamed] at ib
    rcases ready.takes with z | ⟨z,_⟩
    · rw [ib,names_,show i.val + m.val = i.val + 1 by omega,List.range_succ]
      simp
    · rw [ib,names_,show i.val + m.val = i.val + 1 + 1 by omega,List.range_succ,List.range_succ]
      simp [(quiet _ z).2.2.2.2.1]
  · rw [← isStub] at cb
    rcases ready.takes with z | ⟨z,_⟩
    · rw [cb,stubs_,show i.val + m.val = i.val + 1 by omega,List.range_succ]
      simp
    · rw [cb,stubs_,show i.val + m.val = i.val + 1 + 1 by omega,List.range_succ,List.range_succ]
      simp [(quiet _ z).2.2.2.2.2]

#print axioms section_notes
end Scan.Loop
