import MachoInputHeld
import CollectOnce

/-! **Bald's record of an object stands for the Lean linker's.** -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (Nlist64 RelocationInfo Section64 MachHeader64)
open MachoLink.Bald (Held SameSection joined debug)
open MachoLink.Read (Command Header)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ## The load commands of the Lean linker -/

theorem only_ok {h : Header} {code : Nat} {x} (run : h.only code = .ok x) : h.commands.toList.filter (·.code == code) = x.toList := by
  unfold Header.only at run
  obtain ⟨_,few,run⟩ := CoreLink.bind_ok.mp run
  have few := CoreLink.require_ok.mp few
  cases run
  have e : (h.commands.filter (·.code == code)).toList = h.commands.toList.filter (·.code == code) := by simp
  rw [← e]
  generalize h.commands.filter (·.code == code) = l at few
  obtain ⟨l⟩ := l
  match l, few with
  | [], _ => rfl
  | [c], _ => rfl
  | _ :: _ :: _, few => simp at few

/-- One section after another as Bald and the Lean linker read them. -/
def Paired (d : List Std.U8) (s : List MachoSection) (r : List Std.U32) (parts : List (MachoLink.Section × Nat × Nat)) : Prop :=
  parts.length = s.length ∧ r.length = s.length ∧ ∀ (k : Nat) (x : MachoSection), s[k]? = some x → ∃ head sc q, head.length = 80 ∧ SectionOf head sc ∧ Pushed d sc x ∧
    r[k]? = some sc.reserved1 ∧ parts[k]? = some q ∧ MachoLink.Read.readSection (bytes d) (bytes head) = .ok q

theorem Paired.append {d s r parts s' r' parts'} (a : Paired d s r parts) (b : Paired d s' r' parts') : Paired d (s++s') (r++r') (parts++parts') := by
  obtain ⟨a1,a2,a3⟩ := a
  obtain ⟨b1,b2,b3⟩ := b
  refine ⟨by simp [a1,b1],by simp [a2,b2],fun k x h => ?_⟩
  by_cases lt : k < s.length
  · rw [List.getElem?_append_left lt] at h
    obtain ⟨head,sc,q,h1,h2,h3,h4,h5,h6⟩ := a3 k x h
    exact ⟨head,sc,q,h1,h2,h3,by rw [List.getElem?_append_left (by omega)]; exact h4,by rw [List.getElem?_append_left (by omega)]; exact h5,h6⟩
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨head,sc,q,h1,h2,h3,h4,h5,h6⟩ := b3 _ x h
    exact ⟨head,sc,q,h1,h2,h3,by rw [List.getElem?_append_right (by omega),a2]; exact h4,by rw [List.getElem?_append_right (by omega),a1]; exact h5,h6⟩

theorem sections_same {d : List Std.U8} {cs : List Command} {s r} (all : Sectioned d cs s r) : ∀ {found out : Array (MachoLink.Section × Nat × Nat)},
    cs.foldlM (init := found) (fun found (c : Command) => do
      if c.code != MachoLink.Read.segment then return found
      let table ← CoreLink.slice c.data 72 (80*(← CoreLink.field c.data 64 4))
      let more ← (Array.range (table.size/80)).mapM fun i => do MachoLink.Read.readSection (bytes d) (← CoreLink.slice table (80*i) 80)
      return found++more) = .ok out → ∃ parts, out.toList = found.toList ++ parts ∧ Paired d s r parts := by
  induction all with
  | nil => intro found out h; cases h; exact ⟨[],by simp,rfl,rfl,by simp⟩
  | @other c rest s r is more ih =>
    intro found out h
    rw [List.foldlM_cons] at h
    obtain ⟨x,step,h⟩ := CoreLink.bind_ok.mp h
    rw [ite_eq_left (by simpa [MachoLink.Read.segment] using is)] at step
    cases step
    exact ih h
  | @segment c rest s r s1 r1 command is data room added more ih =>
    intro found out h
    rw [List.foldlM_cons] at h
    obtain ⟨x,step,h⟩ := CoreLink.bind_ok.mp h
    rw [ite_eq_right (by simp [MachoLink.Read.segment,is])] at step
    obtain ⟨n,hn,step⟩ := CoreLink.bind_ok.mp step
    obtain ⟨table,cut,step⟩ := CoreLink.bind_ok.mp step
    obtain ⟨here,read,step⟩ := CoreLink.bind_ok.mp step
    cases step
    rw [← data] at hn cut
    obtain rfl := field_num hn
    obtain ⟨_,rfl⟩ := slice_bytes cut
    rw [show (bytes (field command 72 (80*num command 64 4))).size/80 = num command 64 4 by rw [bytes_size,field_length room]; omega] at read
    obtain ⟨parts,eq,rest_⟩ := ih h
    refine ⟨here.toList ++ parts,by rw [eq]; simp,Paired.append ?_ rest_⟩
    obtain ⟨long,each⟩ := MachoLink.Bald.array_mapM_ok read
    obtain ⟨s2,r2,rfl,rfl,l1,l2,one⟩ := added
    refine ⟨by rw [long]; simp; omega,by omega,fun k x hx => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨sc,h1,h2,h3⟩ := one k x hx
    have lt : k < num command 64 4 := by omega
    obtain ⟨q,h4,h5⟩ := each k k (by simp [lt])
    obtain ⟨hd,cut,h5⟩ := CoreLink.bind_ok.mp h5
    obtain ⟨fits,rfl⟩ := slice_bytes cut
    have part : field (field command 72 (80*num command 64 4)) (80*k) 80 = field command (72+80*k) 80 := field_field _ _ _ _ _ (by omega)
    refine ⟨_,sc,q,field_length fits,by rw [part]; simpa using h1,h2,h3,by simpa using h4,h5⟩

/-! ## The rows of the symbol table -/

theorem text_same {l : List Std.U8} {p : Nat} {x} (h : MachoLink.Read.tableName (bytes l) p = .ok x) : x = textAt l p := by
  unfold MachoLink.Read.tableName at h
  unfold textAt
  by_cases z : p = 0
  · simp only [z,beq_self_eq_true,ite_true] at h ⊢; cases h; rfl
  · rw [ite_eq_right (by simpa using z)] at h
    rw [ite_eq_right z]
    unfold MachoLink.Read.name at h
    obtain ⟨_,test,h⟩ := CoreLink.bind_ok.mp h
    have test := CoreLink.require_ok.mp test
    cases h
    rw [Nat.min_self] at test ⊢
    have inside : p ≤ l.length := by
      by_contra c
      rw [CoreLink.findZero,ite_eq_right (by simp; omega)] at test
      simp at test
    have := cut_name l p (l.length-p) (by omega)
    rw [show p+(l.length-p) = (bytes l).size by simp; omega] at this
    rw [this,named]
    congr 3
    simp [field]

theorem rows_same {d : List Std.U8} {start n p size : Nat} {ys : List Nlist64} (rowed : Rowed d start n 0 [] ys) {rows}
    (lean : (Array.range ((bytes (field d start (16*n))).size/16)).mapM (fun i => MachoLink.Read.readRow (bytes (field d start (16*n))) (bytes (field d p size)) (16*i)) = .ok rows)
    (room : start + 16*n ≤ d.length) : rows.toList = ys.map (rowOf (field d p size)) := by
  obtain ⟨_,rfl,long,row⟩ := rowed
  obtain ⟨len,each⟩ := MachoLink.Bald.array_mapM_ok lean
  have width : (bytes (field d start (16*n))).size/16 = n := by rw [bytes_size,field_length room]; omega
  rw [width] at len each
  have len : rows.size = n := by simpa using len
  apply List.ext_getElem?
  intro k
  cases e : ys[k]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp e
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
  | some y =>
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have lt : k < n := by omega
    obtain ⟨r,there,run⟩ := each k k (by simp [lt])
    have is := row k y e
    obtain ⟨type,h1,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨value,h2,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨other,h3,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨at_,h4,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨text,h5,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨sect,h6,run⟩ := CoreLink.bind_ok.mp run
    obtain ⟨desc,h7,run⟩ := CoreLink.bind_ok.mp run
    cases run
    unfold MachoLink.Read.otherName at h3
    have part (a w : Nat) (fits : a+w ≤ 16) : num (field d start (16*n)) (16*k+a) w = num (field d (start+16*(0+k)) 16) a w := by
      rw [num_part _ _ _ _ _ (by omega),num_part _ _ _ _ _ fits,show start+(16*k+a) = start+16*(0+k)+a by omega]
    have h1 := (field_num h1).trans ((part 4 1 (by decide)).trans is.n_type.symm)
    have h2 := (field_num h2).trans ((part 8 8 (by decide)).trans is.n_value.symm)
    have h4 := (field_num h4).trans ((part 0 4 (by decide)).trans is.n_strx.symm)
    have h6 := (field_num h6).trans ((part 5 1 (by decide)).trans is.n_sect.symm)
    have h7 := (field_num h7).trans ((part 6 2 (by decide)).trans is.n_desc.symm)
    subst h1 h2 h4 h6 h7
    have h5 := text_same h5
    subst h5
    rw [Array.getElem?_toList,there,List.getElem?_map,e,Option.map_some]
    split at h3
    · rename_i alias_
      obtain ⟨t,h8,h3⟩ := CoreLink.bind_ok.mp h3
      cases h3
      rw [text_same h8,rowOf,ite_eq_left (by simpa using alias_)]
    · rename_i alias_
      cases h3
      rw [rowOf,ite_eq_right (by simpa using alias_)]

/-! ## Everything together -/

/-- The section of a symbol, whose number counts from one. -/
theorem home_ok {y : Nlist64} {p : bald_macho_ids.InputSectionId} {u}
    (h : parse_bytes_impl.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1Nlist64InputSectionId.call_mut () y = ok (p,u)) : UScalar.val p = y.n_sect.val - 1 := by
  simp only [parse_bytes_impl.closure_2.Insts.CoreOpsFunctionFnMutTupleShared1Nlist64InputSectionId.call_mut] at h
  peel h with i less
  peel h with i1 wide
  peel h with q made
  cases same h
  have high := y.n_sect.hBounds
  simp only [UScalarTy.numBits] at high
  have i_ : i.val = y.n_sect.val - 1 := by
    rw [← same less]
    change (BitVec.ofNat 8 (max 0 (y.n_sect.val - 1))).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have i1_ : i1.val = i.val := by rw [← same wide]; simp
  have narrow : (UScalar.cast .U32 i1 : Std.U32).val = i1.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  rw [← i_,← i1_]
  unfold bald_macho_ids.InputSectionId.from_usize_unchecked at made
  first
  | (peel made with i2 cast_
     cases same made
     rw [← same cast_]; exact narrow)
  | (peel made with lim c1
     peel made with u fits
     peel made with i2 cast_
     cases same made
     rw [← same cast_]; exact narrow)

theorem deref_same {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- What goes from the tables into the object as it is. -/
structure Carried (t : Tables) (o : MachoObject) : Prop where
  options : o.linker_options = t.linker_options
  hints : o.optimization_hints = t.optimization_hints
  codes : o.data_in_code = t.data_in_code
  platform : o.platform = t.platform
  minimum : o.minimum_os = t.minimum_os

theorem tail_ok {nm : Str} {d : Slice Std.U8} {o : MachoObject} (h : parse_bytes_impl (σ := σ) nm d = ok (.Ok o)) :
    ∃ hdr t, read_tables (σ := σ) nm d = ok (.Ok (hdr,t)) ∧ o.data = d ∧ o.cputype = hdr.cputype ∧ o.cpusubtype = hdr.cpusubtype ∧ o.flags = hdr.flags ∧
      o.sections = t.sections ∧ o.symbols = t.symbols ∧ (o.strtab_off,o.strtab_len) = t.strings ∧ Carried t o ∧
      List.Forall₂ (fun (y : Nlist64) (p : bald_macho_ids.InputSectionId) => UScalar.val p = y.n_sect.val - 1) t.symbols.val o.sym_sect.val := by
  unfold parse_bytes_impl at h
  peel h with r read
  pass h with v e
  subst e
  obtain ⟨hdr,t⟩ := v
  refine ⟨hdr,t,read,?_⟩
  peel h with r1 _a
  peel h with r2 _a
  pass h with v1 _a
  peel h with r3 _a
  peel h with r4 _a
  pass h with v2 _a
  peel h with stop _a
  peel h with strings _a
  peel h with r5 _a
  pass h with kinds _a
  peel h with r6 _a
  pass h with references _a
  peel h with names _a
  peel h with empty _a
  peel h with i3 start
  cases same start
  peel h with m start
  cases same start
  peel h with v made
  repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
  cases same h
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  have each := CollectRuns.collected (f := ()) (fun _ _ _ _ => rfl) (core.iter.traits.iterator.Iterator.Yields.ofSlice _ 0) made
  rw [List.drop_zero] at each
  refine (deref_same t.symbols ▸ each).imp fun y p e => home_ok e

theorem tables_ok {nm : Str} {d : Slice Std.U8} {hdr : MachHeader64} {t : Tables} (h : read_tables (σ := σ) nm d = ok (.Ok (hdr,t))) :
    ∃ (t1 : Tables) (s' : Slice MachoSection), bald_macho_read.read_header (σ := σ) d = ok (.Ok hdr) ∧ read_commands (σ := σ) nm d hdr = ok (.Ok t1) ∧
      add_slots (σ := σ) nm d (decide (hdr.magic = bald_macho_types.MH_MAGIC)) t1.indirect (alloc.vec.Vec.len t1.symbols) t1.sections.slice t1.reserved1.deref = ok (.Ok (),s') ∧
      t = { t1 with sections := ⟨s'⟩ } := by
  unfold read_tables at h
  peel h with b magic
  need h with yes
  skip h with long
  peel h with r head
  pass h with v e
  subst e
  skip h with object
  peel h with r1 commands
  pass h with t1 e
  subst e
  peel h with y back
  obtain ⟨s,db⟩ := y
  cases same back
  peel h with y slots
  obtain ⟨r2,s2⟩ := y
  pass h with u e
  subst e
  cases same h
  exact ⟨t1,s2,head,commands,slots,rfl⟩

theorem fresh_ok {t : Tables} (h : Tables.Insts.CoreDefaultDefault.default = ok t) :
    t.sections.val = [] ∧ t.reserved1.val = [] ∧ t.symbols.val = [] ∧ t.indirect = none := by
  unfold Tables.Insts.CoreDefaultDefault.default at h
  peel h with a ha
  peel h with b hb
  peel h with c hc
  peel h with p _p
  peel h with o ho
  repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
  cases same h
  cases same ha
  cases same hb
  cases same hc
  cases same ho
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The symbol table and where its names are. -/
theorem symbols_same (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : MachHeader64} (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC) {head : Header} {t0 t : Tables}
    (all : Steps σ nm d hdr t0 head.commands.toList t) (none_ : t0.symbols.val = []) {rows} (lean : head.rows (bytes d.val) = .ok rows) :
    rows.toList = t.symbols.val.map (rowOf (field d.val t.strings.1.val t.strings.2.val)) := by
  unfold Header.rows at lean
  obtain ⟨x,one,lean⟩ := CoreLink.bind_ok.mp lean
  have one := only_ok one
  obtain ⟨zero,single⟩ := steps_symbols pods wide all
  cases x with
  | none =>
    cases lean
    rw [(zero one).1,none_]; rfl
  | some c =>
    obtain ⟨command,data,room,rowed,e1,e2,_⟩ := single c one
    dsimp only at lean
    rw [← data] at lean
    obtain ⟨start,h1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨n,h2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨table,h3,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨p,h4,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨size,h5,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨names,h6,lean⟩ := CoreLink.bind_ok.mp lean
    obtain rfl := field_num h1
    obtain rfl := field_num h2
    obtain rfl := field_num h4
    obtain rfl := field_num h5
    obtain ⟨_,rfl⟩ := slice_bytes h3
    obtain ⟨_,rfl⟩ := slice_bytes h6
    rw [none_] at rowed
    rw [e1,e2]
    exact rows_same rowed lean room

theorem indirect_same (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {hdr : MachHeader64} (wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC) {head : Header} {t0 t : Tables}
    (all : Steps σ nm d hdr t0 head.commands.toList t) (none_ : t0.indirect = none) {table} (lean : head.indirect (bytes d.val) = .ok table) :
    ∃ a n : Std.U32, (∀ x, t.indirect = some x → x = (a,n)) ∧ a.val + 4*n.val ≤ d.val.length ∧ table = bytes (field d.val a.val (4*n.val)) := by
  unfold MachoLink.Read.Header.indirect at lean
  obtain ⟨x,one,lean⟩ := CoreLink.bind_ok.mp lean
  have one := only_ok one
  obtain ⟨zero,single⟩ := steps_indirect pods wide all
  cases x with
  | none =>
    cases lean
    exact ⟨0#u32,0#u32,(fun x is => by rw [zero one,none_] at is; cases is),by simp,rfl⟩
  | some c =>
    obtain ⟨command,a,n,data,is,e1,e2⟩ := single c one
    refine ⟨a,n,(fun x is' => by rw [is] at is'; cases is'; rfl),?_⟩
    dsimp only at lean
    rw [← data] at lean
    obtain ⟨start,h1,lean⟩ := CoreLink.bind_ok.mp lean
    obtain ⟨n,h2,lean⟩ := CoreLink.bind_ok.mp lean
    obtain rfl := field_num h1
    obtain rfl := field_num h2
    rw [e1,e2]
    exact slice_bytes lean

/-- What the steps after the parser use of an object. -/
structure Ready (o : MachoObject) : Prop where
  arch : ∃ arch, MachoLink.Read.archOf o.cputype.bv.toNat o.cpusubtype.bv.toNat = some arch
  sections : ∀ s ∈ o.sections.val, Orderly o.data.val s
  places : List.Forall₂ (fun (y : Nlist64) (p : bald_macho_ids.InputSectionId) => UScalar.val p = y.n_sect.val - 1) o.symbols.val o.sym_sect.val

theorem parse_both (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {o : MachoObject} {path : String} {f : MachoLink.ObjectFile} (h : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (bytes d.val) = .ok f) : (held o).Means f ∧ Ready o := by
  obtain ⟨hdr,t,h,e1,e2,e3,e4,e5,e6,e7,_,e8⟩ := tail_ok h
  obtain ⟨t1,s',head_,commands,slots,rfl⟩ := tables_ok h
  obtain ⟨head,parts,rows,indirect,all⟩ := MachoLink.Bald.parsed lean
  obtain ⟨cpu,subtype,_,_,_,magic,hc,hs,known,_,_,_,_,_,hf⟩ := MachoLink.Read.header_walk all.header
  have magic := (field_num magic).symm
  obtain ⟨_,is⟩ := header_ok pods.toReads head_ magic
  have wide : ¬ hdr.magic = bald_macho_types.MH_MAGIC := by
    intro no
    have := is.magic.trans magic
    rw [no] at this
    unfold bald_macho_types.MH_MAGIC at this
    exact absurd this (by decide)
  obtain ⟨t0,fresh,steps⟩ := commands_ok pods is all.header commands
  obtain ⟨f1,f2,f3,f4⟩ := fresh_ok fresh
  obtain ⟨s,r,sectioned,hs1,hr1⟩ := steps_sections pods wide steps
  rw [f1,List.nil_append] at hs1
  rw [f2,List.nil_append] at hr1
  subst hs1 hr1
  have rows_ := symbols_same pods wide steps f3 all.rowsRead
  obtain ⟨parts_,eq,paired⟩ := sections_same sectioned (by
    have := all.sectionsRead
    unfold Header.sections at this
    rw [← Array.foldlM_toList] at this
    exact this)
  have eq : parts.toList = parts_ := by simpa using eq
  subst eq
  obtain ⟨p1,p2,p3⟩ := paired
  obtain ⟨a,n,known_,listed,table⟩ := indirect_same pods wide steps f4 all.indirectRead
  have fresh' : ∀ x ∈ t1.sections.slice.val, x.extras = none := by
    intro x m
    obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨_,_,_,_,_,pushed,_⟩ := p3 k x h
    exact pushed.extras
  -- The pointers of the indirect symbol table.
  have slotted : s'.val.length = t1.sections.val.length ∧ ∃ o : bald_macho_indirect_slots.Object, o.data = d ∧ o.is32 = false ∧ o.indirect = (a,n) ∧
      o.symbol_count.val = t1.symbols.val.length ∧ o.ranges.val = t1.sections.val.map (fun x => (x.addr,x.size)) ∧
      ∀ (k : Nat) x y z, t1.sections.val[k]? = some x → s'.val[k]? = some y → t1.reserved1.val[k]? = some z → Slotted σ o z x y := by
    rw [show decide (hdr.magic = bald_macho_types.MH_MAGIC) = false from decide_eq_false wide] at slots
    rcases add_slots_ok fresh' slots with ⟨rfl,no⟩ | ⟨a',n',ranges,is_,_,r1,r2,r3⟩
    · refine ⟨rfl,⟨nm,d,false,(a,n),alloc.vec.Vec.len t1.symbols,Slice.from (t1.sections.val.map (fun x => (x.addr,x.size))) (by simp)⟩,rfl,rfl,rfl,by simp,by simp,fun k x y z hx hy _ => ?_⟩
      have hy : t1.sections.val[k]? = some y := hy
      rw [hx] at hy
      cases hy
      exact .inl ⟨rfl,no x (List.mem_of_getElem? hx)⟩
    · cases known_ _ is_
      exact ⟨r2,_,rfl,rfl,rfl,by simp,r1,fun k x y z hx hy hz => r3 k x y z hx hy (by simpa [seen] using hz)⟩
  obtain ⟨count,os,o1,o2,o3,o4,o5,slotted⟩ := slotted
  have p1' : parts.size = t1.sections.val.length := by simpa using p1
  have size_ : (parts.map (·.1)).size = t1.sections.val.length := by simpa using p1
  have sections (k : Nat) (x y : MachoSection) (hx : t1.sections.val[k]? = some x) (hy : s'.val[k]? = some y) : ∃ p, f.sections[k]? = some p ∧
      SameSection (sectionOf d.val y) p ∧ (¬debug p → joined head.arch (·.target (parts.map (·.1)).size (MachoLink.Read.numbering rows.toList 0).toArray) none
        ((y.relocs.val.map recordOf).map MachoLink.Bald.raw) = .ok p.fixups.toList) := by
    obtain ⟨hd,sc,⟨q,start,cnt⟩,h1,h2,h3,h4,h5,h6⟩ := p3 k x hx
    obtain ⟨p,there,run⟩ := all.sections.2 k q start cnt (by simpa using h5)
    refine ⟨p,there,section_ok pods h2 h1 h3 (slotted k x y _ hx hy h4) h6 run (by rw [o1]) o2 (by rw [o3]; exact listed) (by rw [o3]; exact table) ?_ ?_⟩
    · rw [o5]
      apply List.ext_getElem?
      intro k
      cases e : t1.sections.val[k]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp e
        rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
      | some x =>
        obtain ⟨hd,sc,⟨q,start,cnt⟩,h1,h2,h3,_,h5,h6⟩ := p3 k x e
        obtain ⟨same_,_⟩ := header_same h2 h1 h3 h6
        have h5 : parts[k]? = some (q,start,cnt) := by simpa using h5
        simp [e,h5,same_.address,same_.size,sectionOf]
    · rw [o4]
      simp [MachoLink.Read.numbering_length,rows_]
  -- The same for Bald's object.
  have b1 : (held o).rows = rows.toList := by
    rw [rows_,held,e1,e6]
    have : o.strtab_off = t1.strings.1 ∧ o.strtab_len = t1.strings.2 := by
      have e7 : (o.strtab_off,o.strtab_len) = t1.strings := e7
      rw [← e7]; exact ⟨rfl,rfl⟩
    rw [this.1,this.2]
  have b2 : (held o).sections = s'.val.map (sectionOf d.val) := by rw [held,e1,e5]; rfl
  have b3 : (held o).records = s'.val.map fun s => s.relocs.val.map recordOf := by rw [held,e5]; rfl
  have b4 : (held o).sections.length = (parts.map (·.1)).size := by rw [b2,size_,← count]; simp
  have b5 : (held o).arch = head.arch := by
    rw [held,e2,e3,is.cputype,is.cpusubtype,← field_num hc,← field_num hs,known]; rfl
  have there (k : Nat) (y : MachoSection) (hy : s'.val[k]? = some y) : ∃ x, t1.sections.val[k]? = some x :=
    ⟨_,List.getElem?_eq_getElem (by rw [← count]; exact (List.getElem?_eq_some_iff.mp hy).1)⟩
  have total : f.sections.size = parts.size := by simpa using all.sections.1
  have ready : Ready o := by
    refine ⟨⟨head.arch,by rw [e2,e3,is.cputype,is.cpusubtype,← field_num hc,← field_num hs]; exact known⟩,fun y m => ?_,by rw [e6]; exact e8⟩
    rw [e5] at m
    obtain ⟨k,hy⟩ := List.mem_iff_getElem?.mp m
    have hy : s'.val[k]? = some y := hy
    obtain ⟨x,hx⟩ := there k y hy
    obtain ⟨hd,sc,⟨q,start,cnt⟩,h1,h2,h3,h4,h5,h6⟩ := p3 k x hx
    obtain ⟨p,_,run⟩ := all.sections.2 k q start cnt (by simpa using h5)
    rw [e1]
    exact orderly_ok h2 h1 h3 (slotted k x y _ hx hy h4) h6 run (by rw [o1]) o2
  refine ⟨?_,ready⟩
  refine ⟨by rw [all.arch,b5],?_,?_,by rw [b2,b3]; simp,?_,?_,?_,by rw [b1]; exact all.total⟩
  · rw [all.atoms,held,e4,is.flags,← field_num hf]
  · rw [total,b4]; simp
  · intro k s p hs hp
    rw [b2,List.getElem?_map] at hs
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨x,hx⟩ := there k y hy
    obtain ⟨p',at_,same_,_⟩ := sections k x y hx hy
    rw [hp] at at_; cases at_
    exact same_
  · intro k rs p hs hp used
    rw [b3,List.getElem?_map] at hs
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨x,hx⟩ := there k y hy
    obtain ⟨p',at_,_,same_⟩ := sections k x y hx hy
    rw [hp] at at_; cases at_
    unfold Held.target
    rw [b5,b4,b1]
    exact same_ used
  · intro k r hr plain
    unfold Held.number
    rw [b1] at hr ⊢
    rcases MachoLink.Read.numbering_some 0 hr with ⟨_,no⟩ | ⟨i,number,_⟩
    · rw [plain] at no; cases no
    obtain ⟨_,r',at_,_,kept⟩ := MachoLink.Read.numbering_kept number
    rw [hr] at at_; cases at_
    obtain ⟨s,hs,read⟩ := all.symbols i r (by simpa using kept)
    refine ⟨i,s,by rw [number]; rfl,hs,MachoLink.Bald.symbol_same (by simpa using b4) (fun n x y hx hy => ?_) read⟩
    rw [Array.getElem?_map] at hx
    obtain ⟨⟨q,start,cnt⟩,hq,rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [List.getElem?_toArray,b2,List.getElem?_map] at hy
    obtain ⟨y,hy',rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨x,hx⟩ := there n y hy'
    obtain ⟨hd,sc,q',h1,h2,h3,h4,h5,h6⟩ := p3 n x hx
    have h5 : parts[n]? = some q' := by simpa using h5
    rw [hq] at h5; cases h5
    obtain ⟨same_,_⟩ := header_same h2 h1 h3 h6
    have place : y.addr = x.addr ∧ y.size = x.size := by
      rcases slotted n x y _ hx hy' h4 with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ <;> exact ⟨rfl,rfl⟩
    simp only [same_.address,same_.size,sectionOf,place,and_self]

/-- **What Bald reads from an object stands for what the Lean linker reads from it,** if both accept the file. -/
theorem parse_ok (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {o : MachoObject} {path : String} {f : MachoLink.ObjectFile} (h : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (bytes d.val) = .ok f) : (held o).Means f := (parse_both pods h lean).1

/-- The object is ready to be cut. -/
theorem parse_ready (pods : Pods σ) {nm : Str} {d : Slice Std.U8} {o : MachoObject} {path : String} {f : MachoLink.ObjectFile} (h : parse_bytes_impl (σ := σ) nm d = ok (.Ok o))
    (lean : MachoLink.ObjectFile.parse path (bytes d.val) = .ok f) : Ready o := (parse_both pods h lean).2

#print axioms parse_ok
#print axioms parse_ready

end MachoInput
