import DsoHeaders
import DsoTableLoop

/-! `SharedObject::parse_with_policy`: where each part of what Bald knows about a library comes from. -/
open Aeneas Aeneas.Std Result ParseRun
namespace bald_dynamic
open bald_elf_abi (Sym Shdr Ehdr)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What nothing says before the first entry. -/
def Says.nothing : Says := ⟨false,none,[],[],[],[]⟩

/-- The layouts of the records, as `bytemuck` casts bytes to them. -/
structure Layouts (σ : Type) [Foreign σ] [Calls σ] : Prop where
  file : Casts σ Ehdr.Insts.BytemuckPodPod 64 EhdrOf
  section_ : Casts σ Shdr.Insts.BytemuckPodPod 64 ShdrOf
  sym : Casts σ bald_elf_abi.Sym.Insts.BytemuckPodPod 24 SymOf
  dyn : Casts σ bald_elf_abi.Dyn.Insts.BytemuckPodPod 16 DynOf
  program : Casts σ bald_elf_abi.Phdr.Insts.BytemuckPodPod 56 PhdrOf

/-- The program headers of the file. -/
def Programs (d : List Std.U8) (e : Ehdr) (hs : List bald_elf_abi.Phdr) : Prop :=
  hs.length = e.e_phnum.val ∧ (hs = [] ∨ e.e_phentsize.val = 56 ∧ Table 56 PhdrOf d e.e_phoff.val hs)

/-- What the parser returns, from the headers `e` and `hs` of the file, the versions that it defines and the version of each symbol.
Its requests are those of the symbols, in order, and of the entries for needed libraries. -/
structure Comes (lld : Bool) (content : cell.MapCell (σ := σ) → Option Map) (d fallback : Slice Std.U8) (u : SharedObject (σ := σ)) (e : Ehdr) (hs : Slice Shdr)
    (names : alloc.vec.Vec (Option (Slice Std.U8))) (index : Option (Slice Std.U16)) : Prop where
  headers : Headers d.val e hs.val
  defines : ∃ nm, parse_verdef (σ := σ) nm d hs = ok (.Ok names)
  marks : ∃ nm, parse_versym (σ := σ) nm d hs = ok (.Ok index)
  machine : u.e_machine = e.e_machine
  kept : e.e_machine ≠ bald_elf_types.EM_PPC → u.sections.headers = hs
  tables : ∀ g h, hs.val.filter (fun s => s.sh_type.val = 11) = [h] → hs.val.filter (fun s => s.sh_type.val = 6) = [g] →
    ∃ (l : Library (σ := σ)) (t : Tables) (s : Source (σ := σ)) (x : Says),
      l.data = d ∧ l.sections = hs ∧ l.ehdr = e ∧ l.versym = index ∧ l.versions.val = names.val ∧ l.lld = lld ∧
      Programs d.val e l.phdrs.val ∧
      Read content l h t u.defs s ∧
      Asked lld s.lookup (needsOf l).val (List.range' 1 (t.syms.val.length - 1)) ((named_refs u.refs).filter bySymbol) ∧ Adds6 l g .nothing x ∧
      u.soname.val = x.soname.getD fallback.val ∧ u.needed.val.map (·.val) = x.needed ∧
      u.runpath.val.map (·.val) = if x.runpath = [] then x.rpath else x.runpath

theorem nothing_ok {d : DynamicEntries} (h : DynamicEntries.Insts.CoreDefaultDefault.default = ok d) : d.says = .nothing := by
  unfold DynamicEntries.Insts.CoreDefaultDefault.default at h
  peel h with b one
  peel h with o two
  peel h with v three
  peel h with v1 four
  cases same h
  cases same one
  cases same two
  cases same three
  cases same four
  rfl

theorem fallback_ok {o : Option (alloc.vec.Vec Std.U8)} {fallback : Slice Std.U8} {v}
    (h : core.option.Option.unwrap_or_else SharedObject.parse_with_policy.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecU8 o fallback = ok v) :
    v.val = (o.map (·.val)).getD fallback.val := by
  unfold core.option.Option.unwrap_or_else at h
  cases o with
  | some x => cases same h; rfl
  | none => exact copied h

theorem searched_ok {a b v : alloc.vec.Vec (Slice Std.U8)} (h : searched a b = ok v) :
    v.val.map (·.val) = if a.val.map (·.val) = [] then b.val.map (·.val) else a.val.map (·.val) := by
  unfold searched at h
  peel h with e blank
  have blank : e = true ↔ a.val = [] := by
    unfold alloc.vec.Vec.is_empty at blank
    rw [← same blank]; simp
  rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
  · rw [← same h,ite_eq_left (by simp [blank.mp yes])]
  · have : a.val ≠ [] := fun h => no (blank.mpr h)
    rw [← same h,ite_eq_right (by simpa using this)]

theorem parse_ok (host : Host σ) (joins : Joins σ) (arena : Arena σ) (layouts : Layouts σ) {content} (allocates : Allocates σ content)
    (held : ∀ {T : Type} {copy : core.marker.Copy T} {o v s}, bald_arena_core.StorageOwner.retain_copy_slice (σ := σ) copy o v = ok s → s.val = v.val)
    {par storage nm fallback} {d : Slice Std.U8} {needed lld} (small : d.val.length < 24 * 2^32) {u}
    (run : SharedObject.parse_with_policy (σ := σ) par storage nm fallback d needed lld = ok (.Ok u)) :
    ∃ e hs names index, Comes lld content d fallback u e hs names index := by
  unfold SharedObject.parse_with_policy at run
  peel run with s label_
  peel run with r top
  peel run with cf go
  obtain ⟨⟨e,hs⟩,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual run).elim
  have headers := headers_ok host layouts.file layouts.section_ top
  dsimp only at run
  rcases tested run with ⟨none_,run⟩ | ⟨_,run⟩
  case' inl =>
    peel run with phdrs empty_
    have programs : Programs d.val e phdrs.val := by
      cases same empty_
      exact ⟨by rw [none_]; rfl,.inl rfl⟩
  case' inr =>
    peel run with n1 cast1
    peel run with n2 size
    peel run with b0 same_
    skip run with stride
    peel run with n3 cast2
    peel run with r0 rows
    peel run with cf go
    obtain ⟨phdrs,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    have programs : Programs d.val e phdrs.val := by
      obtain ⟨len,table⟩ := cast_ok host layouts.program rows (by decide)
      have n1_ : n1.val = e.e_phentsize.val := by rw [← same cast1]; simp
      have n2_ := layouts.program.size n2 size
      have equal : n1 = n2 := by
        by_contra no
        rw [decide_eq_false no] at same_
        exact stride (same same_).symm
      exact ⟨len.trans (by rw [← same cast2]; simp),.inr ⟨by rw [← n1_,equal,n2_],table⟩⟩
  all_goals
    peel run with r1 valid
    peel run with r2 kept
    peel run with cf go
    obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    peel run with so owner
    peel run with r3 defs
    peel run with cf go
    obtain ⟨names,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    peel run with versions keep
    peel run with r4 marks
    peel run with cf go
    obtain ⟨index,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    on_goal 1 =>
      peel run with r5 checked
      peel run with cf go
      obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
      on_goal 2 => exact (residual run).elim
  all_goals
    peel run with symbols start
    peel run with dynamic start2
    peel run with q read
    obtain ⟨r5,symbols1,dynamic1⟩ := q
    peel run with cf go
    obtain ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    peel run with soname named
    peel run with runpath search
    peel run with b1 x1
    peel run with b2 x2
    peel run with b3 x3
    peel run with b4 x4
    peel run with i1 x5
    peel run with i2 x6
    peel run with i3 x7
    peel run with r6 x8
    peel run with cf go
    obtain ⟨secs,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
    case inr => exact (residual run).elim
    peel run with set x9
    cases same run
    refine ⟨e,hs,names,index,headers,⟨_,defs⟩,⟨_,marks⟩,rfl,fun other => sections_ok arena other x8,fun g h one two => ?_⟩
    obtain ⟨⟨t,s,found,asks_⟩,xs,strings,t6,a1,a2,a3,a4,a5,a6,a7,a8⟩ := tables_ok host joins layouts.sym layouts.dyn allocates small one two read
    obtain ⟨asks,more,all⟩ := asks_
    have none_ : dynamic.asked = [] := congrArg (fun s : Says => s.refs.filter bySymbol) (nothing_ok start2)
    obtain rfl : dynamic1.asked = asks := by rw [more,none_,List.nil_append]
    refine ⟨_,t,s,dynamic1.says.bare,rfl,rfl,rfl,rfl,held keep,rfl,programs,found,all,⟨xs,strings,t6,a1,a2,a3,a4,a5,a6,a7,by rw [a8,nothing_ok start2]; rfl⟩,
      fallback_ok named,rfl,searched_ok search⟩

#print axioms parse_ok

end bald_dynamic
