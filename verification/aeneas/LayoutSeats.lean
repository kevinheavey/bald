import ImagePacking
import PltSizes
import CopyPlaces
/-! The sections of the slots that Bald adds itself, in the words of the claim about the layout (`SystemLink.Stages.LayoutRooms.Seat`): the GOT, the PLT with its
relocations, the code and the words for IFUNCs, and the copies of a library's variables. `GotSizes`, `PltSizes` and `CopyPlaces` say which sections the
translated functions make. This is for links where no input has a section with the name of one of these tables. -/
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace LayoutSeats
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_plt bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies
open PayloadSections GotSizes PltSizes CopyPlaces
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open SystemLink.Stages (LayoutRoom Setting Extra)
open SystemLink.Stages.LayoutRooms (Seat)

/-- A table that Bald makes, what the claim calls it, and its section. -/
structure Row where
  kind : SystemLink.Stages.Table
  called : List Std.U8
  flags : Std.U64
  type : Std.U32
  id : OutputSectionId
  size : Std.U64
  align : Std.U64

/-- The tables come one after the other. -/
inductive Chain : OutSecs → List Row → OutSecs → Prop
  | nil (out : OutSecs) : Chain out [] out
  | cons {before mid after : OutSecs} {r : Row} {rest : List Row} (label : Slice Std.U8) (named : label.val = r.called) (table : Table before mid label r.flags r.type r.id r.size r.align)
      (more : Chain mid rest after) : Chain before (r::rest) after

/-- No section has the name. -/
def Fresh (out : OutSecs) (n : List Std.U8) : Prop := ∀ (k : Nat) s, out.secs.val[k]? = some s → s.name.val ≠ n

/-- Later steps leave the section as it is. -/
def Stays (before after : OutSecs) (k : Nat) : Prop := ∀ s, before.secs.val[k]? = some s → ∃ t, after.secs.val[k]? = some t ∧ Alike s t ∧ t.sh_type = s.sh_type

/-- The section of a table is new, and has what Bald asked for. -/
def Row.Has (r : Row) (out : OutSecs) : Prop := ∃ s, out.secs.val[r.id.val]? = some s ∧ s.name.val = r.called ∧ s.size = r.size ∧ s.align.val = max 1 r.align.val ∧
  s.flags &&& 1031#u64 = r.flags &&& 1031#u64 ∧ s.sh_type = r.type

theorem Stays.trans {a b c : OutSecs} {k : Nat} (x : Stays a b k) (y : Stays b c k) : Stays a c k := by
  intro s at_
  obtain ⟨t,there,⟨h1,h2,h3,h4⟩,h5⟩ := x s at_
  obtain ⟨u,last,⟨g1,g2,g3,g4⟩,g5⟩ := y t there
  exact ⟨u,last,⟨g1.trans h1,g2.trans h2,g3.trans h3,g4.trans h4⟩,g5.trans h5⟩

theorem Row.Has.stay {r : Row} {a b : OutSecs} (h : r.Has a) (stays : Stays a b r.id.val) : r.Has b := by
  obtain ⟨s,at_,name_,size,align,flags,type_⟩ := h
  obtain ⟨t,there,⟨h1,h2,h3,h4⟩,h5⟩ := stays s at_
  exact ⟨t,there,by rw [h3,name_],by rw [h1,size],by rw [h2,align],by rw [h4,flags],h5.trans type_⟩

theorem Chain.stay {a b : OutSecs} {rows : List Row} (h : Chain a rows b) : ∀ (k : Nat), (∀ s, a.secs.val[k]? = some s → ∀ r ∈ rows, s.name.val ≠ r.called) → Stays a b k := by
  induction h with
  | nil => exact fun k _ s at_ => ⟨s,at_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  | @cons a mid b r rest label named table more ih =>
    intro k other s at_
    have ne : k ≠ r.id.val := by
      rintro rfl
      obtain ⟨t,-,-,-,-,old⟩ := table.here
      exact other s at_ r (by simp) (by rw [(old s at_).2.2,named])
    obtain ⟨t,there,⟨h1,h2,h3,h4⟩,h5⟩ := table.others k s ne at_
    obtain ⟨u,last,⟨g1,g2,g3,g4⟩,g5⟩ := ih k (fun x y q m => by
      obtain rfl : t = x := Option.some.inj (there.symm.trans y)
      rw [h3]; exact other s at_ q (by simp [m])) t there
    exact ⟨u,last,⟨g1.trans h1,g2.trans h2,g3.trans h3,g4.trans h4⟩,g5.trans h5⟩

/-- **Each table has a section of its own**, if the names are new and differ. -/
theorem Chain.has {a b : OutSecs} {rows : List Row} (h : Chain a rows b) (fresh : ∀ r ∈ rows, Fresh a r.called) (differ : (rows.map (·.called)).Nodup) : ∀ r ∈ rows, r.Has b := by
  induction h with
  | nil => simp
  | @cons a mid b r rest label named table more ih =>
    rw [List.map_cons,List.nodup_cons] at differ
    obtain ⟨t,there,name_,size,new,old⟩ := table.here
    have name_ : t.name.val = r.called := by rw [name_,named]
    have out : a.secs.val.length ≤ r.id.val := by
      by_contra c
      have at_ := List.getElem?_eq_getElem (by omega : r.id.val < a.secs.val.length)
      exact fresh r (by simp) _ _ at_ (by rw [(old _ at_).2.2,named])
    have still (q : Row) (m : q ∈ rest) : r.called ≠ q.called := fun e => differ.1 (by rw [e]; exact List.mem_map_of_mem m)
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨align,flags,type_⟩ := new out
      refine Row.Has.stay ⟨t,there,name_,size,align,flags,type_⟩ (more.stay _ fun s at_ q m => ?_)
      obtain rfl : t = s := Option.some.inj (there.symm.trans at_)
      rw [name_]; exact still q m
    · refine ih (fun q m k s at_ => ?_) differ.2 q m
      by_cases e : k = r.id.val
      · subst e
        obtain rfl : t = s := Option.some.inj (there.symm.trans at_)
        rw [name_]; exact still q m
      by_cases i : k < a.secs.val.length
      · have was := List.getElem?_eq_getElem i
        obtain ⟨u,z,⟨_,_,h3,_⟩,_⟩ := table.others k _ e was
        obtain rfl : u = s := Option.some.inj (z.symm.trans at_)
        rw [h3]; exact fresh q (by simp [m]) k _ was
      · exact absurd (table.sole k (by omega) (List.getElem?_eq_some_iff.1 at_).1) e

/-- Two tables never share a section. -/
theorem apart {out : OutSecs} {rows : List Row} (has : ∀ r ∈ rows, r.Has out) (differ : (rows.map (·.called)).Nodup) : rows.Pairwise fun q r => q.id.val ≠ r.id.val := by
  have := List.pairwise_map.mp differ
  refine this.imp_of_mem fun {q r} mq mr ne e => ne ?_
  obtain ⟨s,a,b,_⟩ := has q mq
  obtain ⟨t,c,d,_⟩ := has r mr
  rw [e] at a
  rw [← b,← d,Option.some.inj (a.symm.trans c)]

/-- Room `r` of the claim is the finished section `s`, which has tables of kind `t`. -/
structure Shown (q : Setting) (t : SystemLink.Stages.Table) (r : LayoutRoom) (s : OutputSection) : Prop where
  size : r.size = s.size.val
  align : s.align.val ∣ r.align
  code : r.code = s.flags.val.testBit 2
  zero : r.zero = true → s.sh_type = bald_elf_types.SHT_NOBITS
  thread : r.thread = s.flags.val.testBit 10
  change : r.change = t.change q
  head : r.head = 0 ∨ r.head = t.head q
  note : s.sh_type = bald_elf_types.SHT_NOTE → r.note = true

private theorem bit {a b : Std.U64} (h : a &&& 1031#u64 = b &&& 1031#u64) {i : Nat} (on : Nat.testBit 1031 i = true) : a.val.testBit i = b.val.testBit i := by
  have := congrArg (fun x : Std.U64 => x.val.testBit i) h
  simpa [UScalar.val_and,Nat.testBit_and,on] using this

/-- What Bald asks for fits the claim. -/
def Row.Suits (r : Row) : Prop := r.align.val ≠ 0 ∧ r.flags.val.testBit 2 = r.kind.code ∧ r.flags.val.testBit 10 = false ∧ r.type ≠ bald_elf_types.SHT_NOBITS ∧
  (r.kind.note = true → r.type = bald_elf_types.SHT_NOTE)

def Row.extra (r : Row) : Extra := ⟨r.kind,r.size.val,r.align.val⟩

/-- **The section of a table is a room for it.** -/
theorem Row.Has.seat {q : Setting} {r : Row} {last : OutSecs} (h : r.Has last) (suits : r.Suits) {rooms : Array LayoutRoom} {at_ : Nat → Nat}
    (shown : ∀ s, last.secs.val[r.id.val]? = some s → ∃ room, rooms[at_ r.id.val]? = some room ∧ Shown q r.kind room s) :
    ∃ room, Seat q rooms r.extra (at_ r.id.val) 0 room := by
  obtain ⟨s,there,-,size,align,flags,type_⟩ := h
  obtain ⟨pos,code,thread,bytes,note⟩ := suits
  obtain ⟨room,is,S⟩ := shown s there
  have size_ : r.size.val = room.size := by rw [S.size,size]
  refine ⟨room,is,⟨pos,?_,Nat.dvd_zero _⟩,by show 0 + r.size.val ≤ _; omega,fun _ => ⟨?_,fun z => ?_,?_,fun n => ?_,S.change.symm,?_⟩,fun _ => ⟨rfl,size_⟩⟩
  · have : s.align.val = r.align.val := by rw [align]; omega
    show r.align.val ∣ _
    exact this ▸ S.align
  · rw [S.code,bit flags (by decide)]; exact code.symm
  · exact absurd (type_.symm.trans (S.zero z)) bytes
  · rw [S.thread,bit flags (by decide)]; exact thread
  · exact S.note (type_.trans (note n))
  · exact S.head.imp_right fun h => ⟨h.symm,rfl⟩

/-- All tables of one step have their rooms. -/
theorem Chain.seats {q : Setting} {a b last : OutSecs} {rows : List Row} (h : Chain a rows b) (fresh : ∀ r ∈ rows, Fresh a r.called) (differ : (rows.map (·.called)).Nodup)
    (suits : ∀ r ∈ rows, r.Suits) (stays : ∀ r ∈ rows, Stays b last r.id.val) {rooms : Array LayoutRoom} {at_ : Nat → Nat}
    (shown : ∀ r ∈ rows, ∀ s, last.secs.val[r.id.val]? = some s → ∃ room, rooms[at_ r.id.val]? = some room ∧ Shown q r.kind room s) :
    (∀ r ∈ rows, ∃ room, Seat q rooms r.extra (at_ r.id.val) 0 room) ∧ rows.Pairwise fun q r => q.id.val ≠ r.id.val :=
  ⟨fun r m => ((h.has fresh differ r m).stay (stays r m)).seat (suits r m) (shown r m),apart (h.has fresh differ) differ⟩

/-- The bytes of a name. -/
def text (s : String) : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩

/-- A table with its name, size and alignment. -/
abbrev Told := SystemLink.Stages.Table × List Std.U8 × Nat × Nat
def Row.told (r : Row) : Told := (r.kind,r.called,r.size.val,r.align.val)

/-- What a step returns: its tables have the sections `ids` of their own. -/
def Makes (before after : OutSecs) (told : List Told) (ids : List OutputSectionId) : Prop :=
  ∃ rows : List Row, rows.map Row.told = told ∧ rows.map (·.id) = ids ∧ Chain before rows after ∧ ∀ r ∈ rows, r.Suits

theorem Chain.append {a b c : OutSecs} {l k : List Row} (h : Chain a l b) (g : Chain b k c) : Chain a (l++k) c := by
  induction h with
  | nil => exact g
  | cons label named table _ ih => exact .cons label named table (ih g)

theorem Makes.nothing (out : OutSecs) : Makes out out [] [] := ⟨[],rfl,rfl,.nil _,by simp⟩

/-- One step after the other. -/
theorem Makes.append {a b c : OutSecs} {t u : List Told} {i j : List OutputSectionId} (h : Makes a b t i) (g : Makes b c u j) : Makes a c (t++u) (i++j) := by
  obtain ⟨l,rfl,rfl,x,p⟩ := h
  obtain ⟨k,rfl,rfl,y,q⟩ := g
  exact ⟨l++k,List.map_append,List.map_append,x.append y,fun r m => (List.mem_append.mp m).elim (p r) (q r)⟩

/-- A step leaves the sections of other names as they are. -/
theorem Makes.stay {a b : OutSecs} {told : List Told} {ids : List OutputSectionId} (h : Makes a b told ids) (k : Nat) (other : ∀ s, a.secs.val[k]? = some s → ∀ t ∈ told, s.name.val ≠ t.2.1) : Stays a b k := by
  obtain ⟨rows,rfl,-,chain,-⟩ := h
  exact chain.stay k fun s at_ r m => other s at_ _ (List.mem_map_of_mem m)

/-- So do the copies with the sections that have none. -/
theorem copies_stay {scripted : Bool} {a b : OutSecs} {slots : List Slot} {ks : List OutputSectionId} {offsets : List Std.U64} (h : Placed scripted a b slots ks offsets)
    (k : Nat) (other : ∀ i ∈ ks, i.val ≠ k) : Stays a b k := by
  intro s at_
  obtain ⟨t,there,-,same⟩ := h.kept k s at_
  exact ⟨t,there,(same other).1,(same other).2⟩

/-- **The rooms of a step's tables.** -/
theorem Makes.seats {q : Setting} {a b last : OutSecs} {told : List Told} {ids : List OutputSectionId} (h : Makes a b told ids) (fresh : ∀ t ∈ told, Fresh a t.2.1)
    (differ : (told.map (·.2.1)).Nodup) (stays : ∀ i ∈ ids, Stays b last i.val) {rooms : Array LayoutRoom} {at_ : Nat → Nat}
    (shown : ∀ e ∈ told.zip ids, ∀ s, last.secs.val[e.2.val]? = some s → ∃ room, rooms[at_ e.2.val]? = some room ∧ Shown q e.1.1 room s) :
    (∀ e ∈ told.zip ids, ∃ room, Seat q rooms ⟨e.1.1,e.1.2.2.1,e.1.2.2.2⟩ (at_ e.2.val) 0 room) ∧ ids.length = told.length ∧ (ids.map (·.val)).Nodup := by
  obtain ⟨rows,rfl,rfl,chain,suits⟩ := h
  have fresh : ∀ r ∈ rows, Fresh a r.called := fun r m => fresh _ (List.mem_map_of_mem m)
  have differ : (rows.map (·.called)).Nodup := by rw [List.map_map] at differ; exact differ
  have has := chain.has fresh differ
  have pairs : (rows.map Row.told).zip (rows.map (·.id)) = rows.map fun r => (r.told,r.id) := by rw [List.zip_map']
  refine ⟨?_,by simp,by rw [List.map_map]; exact List.pairwise_map.mpr (apart has differ)⟩
  rw [pairs] at shown ⊢
  intro e m
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
  exact ((has r mr).stay (stays _ (List.mem_map_of_mem mr))).seat (suits r mr) (shown _ m)

private theorem types : bald_elf_types.SHT_PROGBITS ≠ bald_elf_types.SHT_NOBITS ∧ bald_elf_types.SHT_RELA ≠ bald_elf_types.SHT_NOBITS := by
  unfold bald_elf_types.SHT_PROGBITS bald_elf_types.SHT_NOBITS bald_elf_types.SHT_RELA; decide

private theorem suited (t : SystemLink.Stages.Table) (f : Std.U64) (ok_ : (f.val.testBit 2 == t.code && !f.val.testBit 10) = true) {n type_ id size} {a : Std.U64} (pos : a.val ≠ 0)
    (bytes : type_ ≠ bald_elf_types.SHT_NOBITS) (note : t.note = true → type_ = bald_elf_types.SHT_NOTE := by intro h; cases h) : Row.Suits ⟨t,n,f,type_,id,size,a⟩ := by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok_
  exact ⟨pos,ok_.1,ok_.2,bytes,note⟩

/-- A step with one table. -/
theorem single (t : SystemLink.Stages.Table) {before after : OutSecs} {label : Slice Std.U8} {f : Std.U64} {type_ : Std.U32} {k : OutputSectionId} {size a : Std.U64}
    (h : Table before after label f type_ k size a) (ok_ : (f.val.testBit 2 == t.code && !f.val.testBit 10) = true) (pos : a.val ≠ 0)
    (bytes : type_ ≠ bald_elf_types.SHT_NOBITS) (note : t.note = true → type_ = bald_elf_types.SHT_NOTE := by intro h; cases h) : Makes before after [(t,label.val,size.val,a.val)] [k] :=
  ⟨[⟨t,label.val,f,type_,k,size,a⟩],rfl,rfl,.cons label rfl h (.nil _),by simpa using suited t f ok_ pos bytes note⟩

/-- The words of the GOT. -/
theorem got {before after : OutSecs} {dot : Slice Std.U8} {k : OutputSectionId} {size word : Std.U64} (name_ : dot.val = text ".got")
    (h : Table before after dot 3#u64 bald_elf_types.SHT_PROGBITS k size word) (pos : word.val ≠ 0) : Makes before after [(.words,text ".got",size.val,word.val)] [k] :=
  name_ ▸ single .words h (by decide) pos types.1

/-- The tables for `count` functions that the program calls and `records` relocations of the loader. -/
def calls (count records : Nat) (entries retpoline now ibt : Bool) : List Told :=
  (.callRelocations,text ".rela.plt",records*24,8) :: if entries then
    (if ibt && !retpoline then [(.lazyCode,text ".plt",16+count*16,16)] else []) ++
      [(.callCode,if ibt && !retpoline then text ".plt.sec" else text ".plt",(geometry retpoline now ibt).1+count*(geometry retpoline now ibt).2,16),(.callWords,text ".got.plt",(3+count)*8,8)]
    else []

/-- The sections that `configure_plt_relocations` returns, in the order of `calls`. -/
def callIds (l : PltLayout) : List OutputSectionId := l.relocations.toList ++ match l.sections with
  | none => []
  | some s => s.lazy.toList ++ [s.code,s.got]

theorem plt {before after : OutSecs} {count records : Nat} {entries retpoline now ibt : Bool} {l : PltLayout} (h : PltTables before after count records entries retpoline now ibt l) :
    Makes before after (calls count records entries retpoline now ibt) (callIds l) := by
  obtain ⟨rela,k,x,one,rela_,k_,x_,first,rest⟩ := h
  let a : Row := ⟨.callRelocations,text ".rela.plt",2#u64,bald_elf_types.SHT_RELA,k,x,8#u64⟩
  have a_ : a.Suits := suited _ _ (by decide) (by decide) types.2
  cases entries with
  | false =>
    obtain ⟨none_,rfl⟩ := rest
    exact ⟨[a],by simp [calls,Row.told,a,x_],by simp [callIds,k_,none_,a],.cons rela rela_ first (.nil _),by simpa using a_⟩
  | true =>
    obtain ⟨s,two,three,code,table,y,z,s_,-,shape,-,lazy_,code_,y_,second,table_,z_,third⟩ := rest
    let b : Row := ⟨.callCode,code.val,6#u64,bald_elf_types.SHT_PROGBITS,s.code,y,16#u64⟩
    let c : Row := ⟨.callWords,text ".got.plt",3#u64,bald_elf_types.SHT_PROGBITS,s.got,z,8#u64⟩
    have b_ : b.Suits := suited _ _ (by decide) (by decide) types.1
    have c_ : c.Suits := suited _ _ (by decide) (by decide) types.1
    have shape1 := congrArg Prod.fst shape
    have shape2 := congrArg Prod.snd shape
    dsimp only at shape1 shape2
    rw [shape1,shape2] at y_
    split at lazy_
    · rename_i split_
      obtain ⟨label,j,w,label_,j_,w_,zeroth⟩ := lazy_
      let d : Row := ⟨.lazyCode,text ".plt",6#u64,bald_elf_types.SHT_PROGBITS,j,w,16#u64⟩
      have d_ : d.Suits := suited _ _ (by decide) (by decide) types.1
      rw [ite_eq_left split_] at code_
      refine ⟨[a,d,b,c],?_,by simp [callIds,k_,s_,j_,a,b,c,d],.cons rela rela_ first (.cons label label_ zeroth (.cons code rfl second (.cons table table_ third (.nil _)))),?_⟩
      · simp only [calls,split_,ite_true,List.map_cons,List.map_nil,Row.told,a,b,c,d,x_,w_,y_,z_,code_]; rfl
      · simpa using ⟨a_,d_,b_,c_⟩
    · rename_i split_
      obtain ⟨j_,rfl⟩ := lazy_
      rw [ite_eq_right split_] at code_
      refine ⟨[a,b,c],?_,by simp [callIds,k_,s_,j_,a,b,c],.cons rela rela_ first (.cons code rfl second (.cons table table_ third (.nil _))),?_⟩
      · simp only [calls,split_,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.map_nil,Row.told,a,b,c,x_,y_,z_,code_]; rfl
      · simpa using ⟨a_,b_,c_⟩

/-- The tables for `n` functions whose address a resolver of this file chooses. -/
def resolvers (n : Nat) (retpoline static : Bool) : List Told :=
  (.resolverCode,text ".iplt",n*16+(if retpoline then 32 else 0),16) :: (.resolverWords,text ".igot",n*8,8) :: if static then [(.startupRelocations,text ".rela.iplt",n*24,8)] else []

theorem ifuncs {before after : OutSecs} {n : Nat} {retpoline static : Bool} {s : bald_layout_types.IfuncSections} (h : IfuncTables before after n retpoline static s) :
    Makes before after (resolvers n retpoline static) ([s.iplt,s.igot] ++ s.rela_iplt.toList) := by
  obtain ⟨stubs,words,one,two,x,y,stubs_,words_,x_,y_,first,second,rest⟩ := h
  let a : Row := ⟨.resolverCode,text ".iplt",6#u64,bald_elf_types.SHT_PROGBITS,s.iplt,x,16#u64⟩
  let b : Row := ⟨.resolverWords,text ".igot",3#u64,bald_elf_types.SHT_PROGBITS,s.igot,y,8#u64⟩
  have a_ : a.Suits := suited _ _ (by decide) (by decide) types.1
  have b_ : b.Suits := suited _ _ (by decide) (by decide) types.1
  cases static with
  | false =>
    obtain ⟨none_,rfl⟩ := rest
    exact ⟨[a,b],by simp only [resolvers,List.map_cons,List.map_nil,Row.told,a,b,x_,y_]; rfl,by simp [none_,a,b],.cons stubs stubs_ first (.cons words words_ second (.nil _)),by simpa using ⟨a_,b_⟩⟩
  | true =>
    obtain ⟨relocations,k,z,relocations_,k_,z_,third⟩ := rest
    let c : Row := ⟨.startupRelocations,text ".rela.iplt",2#u64,bald_elf_types.SHT_RELA,k,z,8#u64⟩
    have c_ : c.Suits := suited _ _ (by decide) (by decide) types.2
    exact ⟨[a,b,c],by simp only [resolvers,List.map_cons,List.map_nil,Row.told,a,b,c,x_,y_,z_]; rfl,by simp [k_,a,b,c],
      .cons stubs stubs_ first (.cons words words_ second (.cons relocations relocations_ third (.nil _))),by simpa using ⟨a_,b_,c_⟩⟩

/-- The tables of one step have different names. -/
theorem calls_differ (count records : Nat) (entries retpoline now ibt : Bool) : ((calls count records entries retpoline now ibt).map (·.2.1)).Nodup := by
  cases entries <;> cases retpoline <;> cases ibt <;> simp only [calls,Bool.and_true,Bool.and_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_nil,List.nil_append,List.cons_append] <;> decide

theorem resolvers_differ (n : Nat) (retpoline static : Bool) : ((resolvers n retpoline static).map (·.2.1)).Nodup := by
  cases static <;> simp only [resolvers,ite_true,ite_false,Bool.false_eq_true,List.map_cons,List.map_nil] <;> decide

/-- What the claim calls a room for a copy. -/
def copied (r : Slot) : Extra := ⟨if r.readonly then .constantCopy else .copy,r.size.val,r.alignment.val⟩

/-- **Each copy has its place**, behind the inputs of the section and the copies before it. The inputs have no code and no thread-local data there, and those of
`.data.rel.ro` have bytes in the file. -/
theorem copies {q : Setting} {scripted : Bool} {before after last : OutSecs} {slots : List Slot} {ks : List OutputSectionId} {offsets : List Std.U64}
    (h : Placed scripted before after slots ks offsets) (powers : ∀ r ∈ slots, Aligned r)
    (data : ∀ k ∈ ks, ∀ s, before.secs.val[k.val]? = some s → s.flags &&& 1028#u64 = 0#u64 ∧ (s.name.val = readonly_ → s.sh_type ≠ bald_elf_types.SHT_NOBITS))
    (stays : ∀ k ∈ ks, Stays after last k.val) (power : ∀ k ∈ ks, ∀ s, last.secs.val[k.val]? = some s → ∃ i, s.align.val = 2^i)
    {rooms : Array LayoutRoom} {at_ : Nat → Nat}
    (shown : ∀ (i : Nat) r k, slots[i]? = some r → ks[i]? = some k → ∀ s, last.secs.val[k.val]? = some s → ∃ room, rooms[at_ k.val]? = some room ∧ Shown q (copied r).table room s) :
    ∀ (i : Nat) r k a, slots[i]? = some r → ks[i]? = some k → offsets[i]? = some a → ∃ room, Seat q rooms (copied r) (at_ k.val) a.val room := by
  intro i r k a hr hk ha
  have mk := List.mem_of_getElem? hk
  obtain ⟨starts,⟨t,there,name_,inside,align⟩,-⟩ := h.inside i r k a hr hk ha
  obtain ⟨u,fin,⟨h1,h2,h3,h4⟩,h5⟩ := stays k mk t there
  obtain ⟨room,is,S⟩ := shown i r k hr hk u fin
  obtain ⟨flags,type_⟩ := h.kinds _ t there
  have flags := flags fun s x => (data k mk s x).1
  have clear {i : Nat} (on : Nat.testBit 1028 i = true) : t.flags.val.testBit i = false := by
    have := congrArg (fun x : Std.U64 => x.val.testBit i) flags
    simpa [UScalar.val_and,Nat.testBit_and,on] using this
  obtain ⟨e,pow⟩ := powers r (List.mem_of_getElem? hr)
  obtain ⟨f,pow'⟩ := power k mk u fin
  have pos : r.alignment.val ≠ 0 := by rw [pow]; exact (Nat.pow_pos (by decide)).ne'
  have table : (copied r).table.code = false ∧ (copied r).table.note = false ∧ (copied r).table.header = none := by
    unfold copied; cases r.readonly <;> exact ⟨rfl,rfl,rfl⟩
  refine ⟨room,is,⟨pos,?_,starts⟩,?_,fun _ => ⟨?_,fun z => ?_,?_,fun n => ?_,S.change.symm,?_⟩,fun x => ?_⟩
  · refine Nat.dvd_trans ?_ S.align
    have le : r.alignment.val ≤ u.align.val := by rw [h2]; exact align
    show r.alignment.val ∣ _
    rw [pow,pow'] at le ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)
  · rw [S.size,h1]; exact inside
  · rw [table.1,S.code,h4]; exact (clear (by decide)).symm
  · by_cases ro : r.readonly = true
    · have t_ := type_ (by rw [name_]; unfold title; rw [ite_eq_left ro]) fun s x => by
        by_cases n : s.name.val = readonly_
        · exact (data k mk s x).2 n
        · obtain ⟨v,w,g,_⟩ := h.kept _ s x
          obtain rfl : t = v := Option.some.inj (there.symm.trans w)
          refine absurd ?_ n
          rw [← g.1,name_]; unfold title; rw [ite_eq_left ro]
      exact absurd (h5.symm.trans (S.zero z)) t_
    · unfold copied; rw [ite_eq_right ro]; rfl
  · rw [S.thread,h4]; exact clear (by decide)
  · exact absurd (table.2.1.symm.trans n) (by decide)
  · refine .inl (S.head.elim id fun h => h.trans ?_)
    unfold copied; cases r.readonly <;> rfl
  · rw [table.2.2] at x; exact absurd x (by decide)

#print axioms Makes.seats
#print axioms got
#print axioms plt
#print axioms ifuncs
#print axioms calls_differ
#print axioms resolvers_differ
#print axioms copies
end LayoutSeats
