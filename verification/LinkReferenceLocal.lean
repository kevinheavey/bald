import LinkReferenceWeak
import LinkReferenceAbsolute

/-! A file-qualified local use cannot pick another object's declaration
or a different slot with the same spelling. A live ordinary winner is
backed by that file's physical section and fits in its load. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {a : Site} {k : Nat} {d : Defn}

def Retained (j : Job) (id : Nat) :=
  id = 0 ∨ (∃ p ∈ j.parts, p.block.id = id) ∨ (∃ c ∈ j.absolute, c.defn.sectionId = id)

private theorem retains_use (ok : prepare r = .ok j) {p : Part} (mem : p ∈ j.parts)
    (used : (∃ a ∈ p.block.sites, a.key = some k) ∨ ∃ m ∈ p.block.markers, m.key = k)
    (win : lookup j.source.input k = some d) : Retained j d.sectionId := by
  obtain ⟨ms,_,input⟩ := prepared_inputs ok
  have parts := (parse_origin input).1
  obtain ⟨⟨i,ps,abs⟩,_,rest⟩ := bind_read input
  dsimp only [selectParts,LinkResolve.winners] at rest
  split at rest <;> try contradiction
  obtain ⟨_,_,next⟩ := bind_read rest
  obtain ⟨_,checkedTargets,extra⟩ := bind_read next
  obtain ⟨_,_,h⟩ := bind_read extra
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst j
  dsimp only at parts mem win ⊢
  have test := (Bool.and_eq_true _ _).mp (checked checkedTargets)
  obtain ⟨before,fields⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp test.2 p mem)
  have markers := ((Bool.and_eq_true ..).mp before).2
  rcases used with ⟨a,slot,named⟩ | ⟨m,slot,named⟩
  case' inl =>
    have hit := List.all_eq_true.mp fields a slot
    simp only [named,Option.all] at hit
  case' inr =>
    have hit := List.all_eq_true.mp markers m slot
    rw [named] at hit
  all_goals
    simp only [win,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
      List.any_eq_true,lookup_oracle,← parts,List.mem_map] at hit
    rcases hit with (zero|⟨id,atPart,same⟩)|constant
    · exact .inl zero
    · obtain ⟨t,atT,rfl⟩ := atPart
      exact .inr (.inl ⟨t,by rwa [lookup_oracle],same⟩)
    · exact .inr (.inr constant)

theorem retains_target (ok : prepare r = .ok j)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) : Retained j d.sectionId := by
  obtain ⟨ms,_,input⟩ := prepared_inputs ok
  have parts := (parse_origin input).1
  rw [sites,← parts] at live
  obtain ⟨block,member,slot⟩ := List.mem_flatMap.mp live
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp member
  exact retains_use ok mem (.inl ⟨a,slot,named⟩) win

theorem retains_marker (ok : prepare r = .ok j) {p : Part} (active : p ∈ j.parts)
    {m : Ref} (row : m ∈ p.block.markers) (win : lookup j.source.input m.key = some d) :
    Retained j d.sectionId :=
  retains_use ok active (.inr ⟨m,row,rfl⟩) win

theorem local_winner (ok : prepare r = .ok j) {ms : List ByteArray} {idx i : Nat} {b : ByteArray} {f : FileInfo} {sym : Objects.Symbol}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (slot : f.symbols[i]? = some sym)
    (win : lookup j.source.input (localKey idx i) = some d) :
    d = fromSymbol idx i sym ∧ sym.binding = 0 ∧ defines f sym ∧ sym.kind ≤ 3 ∧
      (sym.sect = inputAbs ∨ ∃ sec, f.sections[sym.sect]? = some sec ∧ sym.value + sym.size ≤ sec.size) := by
  obtain ⟨other,loaded,_,_,_,_,rows⟩ := input_declarations ok
  rw [archive] at loaded
  cases loaded
  obtain ⟨_,_,_,sameFile,_,defs,_⟩ := rows idx b member
  rw [read] at sameFile
  cases sameFile
  have small := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp slot).choose defs.count
  obtain ⟨identity,origin⟩ := winner_origin ok win
  rcases origin with ⟨v,_,eq⟩ | ⟨ms',archive',n,bytes,g,m,s,origin,parsed,table,row,limit,yes,bounds,span,eq⟩ |
      ⟨c,live,rfl⟩
  · subst d
    exact False.elim (separate_names v.name.small idx i identity)
  case inr.inr =>
    obtain ⟨key,smallName⟩ := common_name ok live
    exact False.elim (separate_names smallName idx i (key.trans identity))
  rw [archive] at archive'
  cases archive'
  subst d
  simp only [fromSymbol] at identity
  split at identity
  · rename_i loc
    obtain ⟨rfl,rfl⟩ := (local_unique limit small).mp identity
    rw [origin] at member
    cases member
    rw [parsed] at read
    cases read
    rw [row] at slot
    cases slot
    refine ⟨rfl,loc,yes,(bounds.2 yes).2.1.resolve_right (by simp [loc]),span.imp_right ?_⟩
    rintro ⟨sec,atRow,_,within⟩
    exact ⟨sec,atRow,within⟩
  · obtain ⟨_,_,_,_,_,_,_,_,short⟩ := table.symbol row
    exact False.elim (separate_names short idx i identity)

theorem section_target (ok : prepare r = .ok j) (file : Implements j l out)
    {ms : List ByteArray} {idx : Nat} {b : ByteArray} {f : FileInfo}
    {sym : Objects.Symbol} {sec : Section}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f)
    (sectionAt : f.sections[sym.sect]? = some sec) (positive : 0 < sym.sect)
    (range : sym.value + sym.size ≤ sec.size)
    (retained : Retained j (sym.sect + LinkIndex.stride * idx)) :
    sym.sect < 0x100000000 ∧ ∃ p ∈ j.parts, Origin (r.regular ++ ms) p idx b f sec ∧
      p.block.id = sym.sect + LinkIndex.stride * idx ∧
      (atId l p.block.id).address + sym.value + sym.size < 2^47 := by
  have raw := tables read
  have limit := Nat.lt_trans (Array.getElem?_eq_some_iff.mp sectionAt).choose raw.2.1
  refine ⟨limit,?_⟩
  rcases retained with unused | ⟨p,m,id⟩ | ⟨c,m,id⟩
  · omega
  · obtain ⟨_,loaded,_,_,parts⟩ := prepared ok
    rw [archive] at loaded
    cases loaded
    rcases parts p m with ⟨c,_,rfl⟩ | ⟨n,src,g,s,origin⟩
    · simp only [commonPart,Common.defn,LinkIndex.stride,inputCommon] at id
      omega
    obtain ⟨si,sectionSlot⟩ := List.mem_iff_getElem?.mp origin.2.2.1
    rw [Array.getElem?_toList] at sectionSlot
    have table := tables origin.2.1
    have idxEq := (table.2.2.1 _ _ sectionSlot).2.1
    have lt := Nat.lt_trans (Array.getElem?_eq_some_iff.mp sectionSlot).choose table.2.1
    have actual := origin.2.2.2.1
    rw [idxEq] at actual
    obtain ⟨obj,row⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega)
      (by unfold LinkIndex.stride; omega)).mp (id.symm.trans actual)
    rw [← row] at sectionSlot
    subst n
    rw [origin.1] at member
    cases member
    rw [origin.2.1] at read
    cases read
    rw [sectionSlot] at sectionAt
    cases sectionAt
    refine ⟨p,m,origin,id,?_⟩
    have addr := file.1.extent m
    have size := origin.2.2.2.2.1
    omega
  · obtain ⟨⟨_,_,n,_,_,_,_,_,_,abs,_,eq⟩,_⟩ := absolute_target ok file m
    rw [eq] at id
    simp only [fromSymbol,abs,inputAbs,LinkIndex.stride] at id
    omega

/-- The arithmetic for a physical winning row works for local and nonlocal
bindings. Addresses of absolute rows are independent of the section layout. -/
theorem symbol_address (ok : prepare r = .ok j) (file : Implements j l out)
    {ms : List ByteArray} {idx i : Nat} {b : ByteArray} {f : FileInfo} {sym : Objects.Symbol}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[i]? = some sym)
    (defn : defines f sym) (kind : sym.kind ≤ 3)
    (allocated : sym.sect = inputAbs ∨ ∃ sec, f.sections[sym.sect]? = some sec ∧ sym.value + sym.size ≤ sec.size)
    (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some (fromSymbol idx i sym).key)
    (win : lookup j.source.input (fromSymbol idx i sym).key = some (fromSymbol idx i sym)) :
    let d := fromSymbol idx i sym
    (sym.sect = inputAbs ∧ target l d = sym.value) ∨
    (0 < sym.sect ∧ sym.sect < f.sections.size ∧ target l d + sym.size < 2^47) := by
  dsimp only
  rcases allocated with abs | ⟨s,atSec,range⟩
  · obtain ⟨ms',loaded,input⟩ := prepared_inputs ok
    rw [archive] at loaded
    cases loaded
    let c : Absolute := ⟨fromSymbol idx i sym,sym⟩
    have m : c ∈ j.absolute := (parse_constants input c).mpr
      ⟨⟨idx,b,f,_,member,read,row,abs,by change sym.kind ≠ 4; omega,rfl⟩,
        win⟩
    exact .inl ⟨abs,(absolute_target ok file m).2.2.1⟩
  · have lim := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose (tables read).2.1
    have ordinary : sym.sect ≠ inputAbs := by unfold inputAbs; omega
    simp only [defines,beq_iff_eq,ite_eq_right ordinary,Bool.and_eq_true,bne_iff_ne] at defn
    have positive := Nat.pos_of_ne_zero defn.1
    obtain ⟨_,t,_,_,eq,lt⟩ := section_target ok file archive member read atSec positive range
      (retains_target ok live named win)
    rw [eq] at lt
    exact .inr ⟨positive,(Array.getElem?_eq_some_iff.mp atSec).choose,lt⟩

/-- Compute the winning definition at a known file and symbol slot.
Multiple uses of that slot share its address and declared size. -/
theorem local_address (ok : prepare r = .ok j) (file : Implements j l out)
    {ms : List ByteArray} {idx i : Nat} {b : ByteArray} {f : FileInfo} {sym : Objects.Symbol}
    (archive : r.members = .ok ms) (member : (r.regular ++ ms)[idx]? = some b)
    (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[i]? = some sym) (loc : sym.binding = 0)
    (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some (localKey idx i)) (flags : a.weakUndef = weakZero sym) :
    let d := fromSymbol idx i sym
    sym.kind ≤ 3 ∧ lookup j.source.input (localKey idx i) = some d ∧
      ((sym.sect = inputAbs ∧ target l d = sym.value) ∨
       (0 < sym.sect ∧ sym.sect < f.sections.size ∧ target l d + sym.size < 2^47)) := by
  dsimp only
  cases win : lookup j.source.input (localKey idx i) with
  | none =>
    rw [lookup_oracle] at win
    have weak := (live_binding file.2 live named).2 win
    simp [flags,weakZero,loc] at weak
  | some d =>
    obtain ⟨rfl,_,defn,kind,allocated⟩ := local_winner ok archive member read row win
    refine ⟨kind,rfl,?_⟩
    exact symbol_address ok file archive member read row defn kind allocated live
      (by simpa only [fromSymbol,loc,ite_true] using named)
      (by simpa only [fromSymbol,loc,ite_true] using win)

/-- The symbol slot of a live local relocation is its own definition.
Its base is zero for an absolute and the mapped section base otherwise. -/
theorem local_origin (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (internal : external k = false) :
    ∃ ms p idx b f sec pos sym, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Tables b f ∧ Rela b f sec pos ∧
      f.symbols[number b (pos+12) 4]? = some sym ∧ sym.binding = 0 ∧ sym.kind ≤ 3 ∧
      a.owner = p.block.id ∧ a.addend = signed64 (number b (pos+16) 8) ∧
      k = localKey idx (number b (pos+12) 4) ∧
      let d := fromSymbol idx (number b (pos+12) 4) sym
      lookup j.source.input k = some d ∧
      ((sym.sect = inputAbs ∧ target l d = sym.value) ∨
       (0 < sym.sect ∧ sym.sect < f.sections.size ∧ target l d + sym.size < 2^47)) := by
  obtain ⟨ms,p,idx,b,f,sec,pos,archive,mem,src,real,sym,row,owner,_,_,name,add,flags⟩ :=
    site_origin ok live named
  obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have bounds := (declarations parsed).bounds _ sym row
  have table := tables src.2.1
  have loc : sym.binding = 0 := by
    apply Classical.byContradiction
    intro global
    obtain ⟨_,_,_,_,_,_,_,_,small⟩ := table.symbol row
    have ext := external_key small (bounds.1.resolve_left global).1.2
    rw [named,ite_eq_right global,Option.some.injEq] at name
    rw [name,ext] at internal
    contradiction
  rw [named,ite_eq_left loc,Option.some.injEq] at name
  subst k
  obtain ⟨kind,win,assigned⟩ :=
    local_address ok file archive src.1 src.2.1 row loc live named flags
  refine ⟨ms,p,idx,b,f,sec,pos,sym,archive,mem,src,table,real,row,loc,kind,owner,add,rfl,win,?_⟩
  exact assigned

private theorem original_slot {inputs p idx b f sec} (origin : Origin inputs p idx b f sec) :
    sec.index < 0x100000000 ∧ f.sections[sec.index]? = some sec := by
  obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp origin.2.2.1
  rw [Array.getElem?_toList] at row
  have raw := tables origin.2.1
  have eq := (raw.2.2.1 _ _ row).2.1
  have limit := Nat.lt_trans (Array.getElem?_eq_some_iff.mp row).choose raw.2.1
  rw [eq]
  exact ⟨by omega,row⟩

theorem common_unique {c t : Common} (ok : prepare r = .ok j)
    (left : c ∈ allocations (unmasked j.source.input))
    (right : t ∈ allocations (unmasked j.source.input))
    (same : c.defn.sectionId = t.defn.sectionId) : c = t := by
  have keyEq : c.key = t.key := by simp only [Common.defn,LinkIndex.stride] at same; omega
  obtain ⟨l,sl⟩ := common_name ok left
  obtain ⟨r',sr⟩ := common_name ok right
  have eq := key_unique sl sr (l.trans (keyEq.trans r'.symm))
  exact (allocation_iff.mp left).2.2.trans
    (by rw [keyEq,eq];exact (allocation_iff.mp right).2.2.symm)

theorem ordinary_slot {inputs p idx b f sec} (origin : Origin inputs p idx b f sec) :
    p.block.id % LinkIndex.stride < 0x100000000 := by
  have bound := (original_slot origin).1
  rw [origin.2.2.2.1,(LinkIndex.split (by unfold LinkIndex.stride; omega)).2]
  exact bound

theorem part_unique (ok : prepare r = .ok j) {p q : Part} (left : p ∈ j.parts)
    (right : q ∈ j.parts) (same : p.block.id = q.block.id) : p = q := by
  obtain ⟨_,_,source⟩ := prepared_inputs ok
  have parts := (parse_adjusted source).2.2
  rcases parts _ left with ⟨x,l,rfl⟩ | ⟨i,b,f,s,one,_,_,md,parsed,adjust⟩ <;>
    rcases parts _ right with ⟨y,r',rfl⟩ | ⟨n,c,g,t,two,_,_,md',parsed',adjust'⟩
  · rw [common_unique ok l r' same]
  · have := ordinary_slot two
    simp only [commonPart,Common.defn,inputCommon] at same
    unfold LinkIndex.stride at same this
    omega
  · have := ordinary_slot one
    simp only [commonPart,Common.defn,inputCommon] at same
    unfold LinkIndex.stride at same this
    omega
  obtain ⟨l,slot⟩ := original_slot one
  obtain ⟨r',slot'⟩ := original_slot two
  rw [one.2.2.2.1,two.2.2.2.1] at same
  obtain ⟨files,index⟩ := (LinkIndex.unique (by unfold LinkIndex.stride; omega)
    (by unfold LinkIndex.stride; omega)).mp same
  subst n
  obtain ⟨pos,read,_⟩ := one
  obtain ⟨pos',read',_⟩ := two
  rw [pos] at pos'
  cases pos'
  rw [read] at read'
  cases read'
  rw [index,slot'] at slot
  cases slot
  rw [md] at md'
  cases md'
  rw [parsed] at parsed'
  cases parsed'
  exact adjust.trans adjust'.symm

end LinkReference
