import LibraryNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan notes for a field with the size of a symbol. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Scan.Slots Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The types with the size of a symbol. -/
def sizes : List Nat := [32,33]

/-- The uses of a symbol that the loader binds, and whether the loader writes its size. `f` has the flags of the symbol, `v` its visibility. GNU mode knows the
size of a protected symbol of this file, and a weak name without a definition has the size zero in an executable. LLD mode copies a library's variable
if the section is read-only. -/
def sizeUses (cx : FileCx) (writes : Bool) (f v : Std.U8) : List ImportKind × Bool :=
  if cx.common.lld = false ∧ f &&& 8#u8 = 0#u8 ∧ v = 3#u8 then ([],false)
  else if f &&& 32#u8 ≠ 0#u8 ∧ (cx.common.pic = false ∨ cx.common.lld = false ∧ cx.shared = false) then ([],false)
  else if cx.common.lld = true ∧ cx.shared = false ∧ writes = false ∧ f &&& 8#u8 ≠ 0#u8 then ([.Size,.Direct],false)
  else ([.Size],true)

/-- The uses of a field with a size, and whether the loader writes it. -/
inductive Sizes (cx : FileCx) (text : X86Section) (r : bald_elf_abi.Rela) : List (Id × ImportKind) → Bool → Prop
  | own : Home cx (row r).symbol → (row r).code ∈ sizes → Sizes cx text r [] false
  | bound {g f x v} : Names cx r g → cx.global_flags.val[g.val]? = some f → f &&& 1#u8 ≠ 0#u8 → f &&& IFUNC = 0#u8 → cx.common.resolution.globals.val[g.val]? = some x →
      x.visibility = v → (row r).code ∈ sizes → Sizes cx text r ((sizeUses cx text.writable f v).1.map (g,·)) (sizeUses cx text.writable f v).2

theorem Sizes.other {cx : FileCx} {text : X86Section} {r : bald_elf_abi.Rela} {uses late} (h : Sizes cx text r uses late) : (row r).code ≠ 1 := by
  have type_ : (row r).code ∈ sizes := by cases h <;> assumption
  intro e; rw [e] at type_; exact absurd type_ (by decide)

/-- The field with the size of a symbol that the loader binds. -/
theorem size_noted (s : Full) (g : Id) {x : bald_resolve_types.Global} (at_ : s.cx.common.resolution.globals.val[g.val]? = some x) (text : X86Section) (id : bald_input_types.SectionRelocationId)
    (a : Demands) (h : Honest a) (space : a.absolute.val.length < Std.Usize.max) (room : a.imports.val.length + 1 < Std.Usize.max) (relaxed : a.relaxed_imports.val.length < Std.Usize.max) :
    ∃ b, size_need s g text a id = ok b ∧
      Notes ((sizeUses s.cx text.writable s.flags x.visibility).1.map (g,·)) [] (if (sizeUses s.cx text.writable s.flags x.visibility).2 then [id] else []) a b := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) s.cx.common.resolution.globals (UScalar.cast .Usize g) = ok x := by
    have : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
    simp [alloc.vec.Vec.index_usize,this,at_]
  have still : ∃ b, (ok a : Result Demands) = ok b ∧ Notes [] [] [] a b := ⟨a,rfl,Notes.none h⟩
  have pushed : ∃ b, (do let v ← alloc.vec.Vec.push a.relaxed_imports g; ok { a with relaxed_imports := v } : Result Demands) = ok b ∧ Notes [] [] [] a b := by
    obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.relaxed_imports g relaxed)
    exact ⟨{a with relaxed_imports := v},by simp only [push,bind_ok,bind_tc_ok],h,by simp,by simp,by simp,by simp,rfl,by simp [is],by simp [called],rfl,rfl⟩
  have copied : ∃ b, (do let a1 ← Demands.import a g .Size; Demands.import a1 g .Direct) = ok b ∧ Notes [(g,.Size),(g,.Direct)] [] [] a b := by
    obtain ⟨b,rb,xb⟩ := import_adds a h (by omega) g .Size
    obtain ⟨c,rc,xc⟩ := import_adds b xb.honest (by have := xb.grown; simp at this; omega) g .Direct
    exact ⟨c,by simp only [rb,rc,bind_ok,bind_tc_ok],adds_notes (xb.trans xc) (by simp)⟩
  have loaded : ∃ b, loader_site a id g .Size = ok b ∧ Notes [(g,.Size)] [] [id] a b := by
    obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute id space)
    obtain ⟨b,rb,adds⟩ := import_adds {a with absolute := v} h (by change a.imports.val.length < _; omega) g .Size
    refine ⟨b,by simp only [loader_site,push,rb,bind_ok,bind_tc_ok],adds.honest,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro y; rw [adds.listed]; simp [Prod.ext_iff]
    · rw [adds.rest]; simp
    · have := adds.grown; simp at this ⊢; omega
    · rw [adds.rest]; simp [is]
    · rw [adds.rest]
    · rw [adds.rest]; exact Nat.le_succ _
    · rw [adds.rest]; exact Nat.le_succ _
    · constructor <;> rw [adds.rest]
  have wf : GF_UNDEFINED_WEAK = ok 32#u8 := weak_flag
  have df : GF_DYNAMIC = ok 8#u8 := dynamic_flag
  unfold size_need sizeUses
  simp only [Full.shared,wf,df,read,bald_input_types.GlobalId.index,bald_resolve_types.Global.impl.visibility,lift,bind_ok,bind_tc_ok]
  generalize s.flags &&& 32#u8 = weak
  generalize s.flags &&& 8#u8 = dynamic
  by_cases w : weak = 0#u8 <;> by_cases d : dynamic = 0#u8 <;> by_cases v : x.visibility = 3#u8 <;> cases s.cx.common.lld <;> cases s.cx.common.pic <;> cases s.cx.shared <;> cases text.writable <;>
    simp only [w,d,v,ne_eq,not_true_eq_false,not_false_eq_true,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,Bool.false_eq_true,Bool.true_eq_false,bne_self_eq_false,bne_iff_ne,
      ite_true,ite_false,List.map_nil,List.map_cons,bind_ok,bind_tc_ok] <;>
    first | exact still | exact pushed | exact copied | exact loaded

/-- The class of a size. -/
theorem size_class (pie shared absolute : Bool) : ∀ n ∈ sizes, (Scan.Classes.specOf pie shared absolute n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) = 241 := by
  cases pie <;> cases shared <;> cases absolute <;> decide

/-- What the scan does with a field with a size. -/
theorem size_ready (x : X86) (pie shared absolute : Bool) (table : bald_reloc_scan_x86_64_classes.build_rclass pie shared true false absolute = ok x.classes)
    (cx : FileCx) (listed_ : Listed cx) (shndx : Std.Usize) (text : X86Section) (rows : Relocations) (small : shndx.val < 2^32 ∧ count rows < 2^32) (i : Std.Usize) (r : bald_elf_abi.Rela)
    (lt : i.val < count rows) {uses late} (asked : Sizes cx text r uses late) : Ready x cx shndx text rows i r uses [] 0#usize late := by
  have type_ : (row r).code ∈ sizes := by cases asked <;> assumption
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table pie shared true absolute
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  have value : Scan.Classes.look x.classes (row r).code = 241 := by rw [looks]; exact size_class _ _ _ _ type_
  obtain ⟨c,cls,is⟩ := known x cx.obj r (by rw [value])
  obtain rfl : c = 241#u8 := UScalar.eq_of_val_eq (is.trans value)
  have other : (row r).code ≠ 1 := by revert type_; generalize (row r).code = n; revert n; decide
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  refine ⟨⟨_,cls,word_is _ _ (by simp [other]) x,some_bits x cx _ (by decide),fun a honest r1 r2 r3 _ r5 => ?_⟩,by simp,fun one => absurd (by simpa using one) other,.inl rfl⟩
  have weak : weak_without_plt z text = ok false := near_weak z text (by change (row r).code ∉ _; revert type_; generalize (row r).code = n; revert n; decide)
  have noted : Noted 241#u8 z a a := by
    unfold Noted
    rw [ite_eq_right (by simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK,bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL]; decide)]
  have rid := named_ shndx i small.1 (by omega)
  cases asked with
  | own home =>
    refine ⟨a,?_,Notes.none honest⟩
    obtain ⟨u,ru,vu⟩ := symbol r
    obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
    have none_ : Site.interposable z = ok none := by
      simp only [Site.interposable,Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
      exact no_flag cx listed_.known g mem (home.even vu rg)
    unfold Noted at noted
    change X86.site x 241#u8 z text a = _
    unfold X86.site
    simp only [(kind_exact 241#u8).1,(kind_exact 241#u8).2,lift,noted,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
      show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,show (241#u8 &&& 12#u8 : Std.U8) = 0#u8 from by decide,ite_true,none_]
  | @bound g f y v names flags_ on plain_ at_ see =>
    obtain ⟨s,site,vt,_,gi,cxs,_,fs,_,j⟩ := reads_flags z rfl names flags_ on plain_
    obtain ⟨b,run,notes⟩ := size_noted s g (x := y) (by rw [cxs]; exact at_) text (ident shndx.val i.val) a honest r3 r2 r5
    rw [cxs,fs,see] at notes
    refine ⟨b,(need_site x z site weak j 241#u8 (by decide) noted rid).trans ?_,notes⟩
    have settled : settles_weak 7#u8 s text = ok false := by
      unfold settles_weak
      simp only [Full.shared,bind_ok,bind_tc_ok]
      by_cases pc : s.rtype = bald_elf_types.R_X86_64_PC64
      · rw [pc] at vt
        have vt : 24 = (row r).code := by simpa [bald_elf_types.R_X86_64_PC64] using vt
        rw [← vt] at type_; exact absurd type_ (by decide)
      simp only [pc,ite_false,weak_flag,lift,bind_ok,bind_tc_ok]
      repeat' split
      all_goals first | rfl | (rename_i e; exact absurd (congrArg (·.val) e) (by decide)) | simp_all
    obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte 241#u8
    obtain rfl : k = 7#u8 := UScalar.eq_of_val_eq vk
    unfold import_need
    simp only [sh,sh',mask,settled,run,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    rfl

#print axioms size_noted
#print axioms size_ready
end Scan.Loop
