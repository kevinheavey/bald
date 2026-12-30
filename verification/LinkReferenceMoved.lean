import LinkReferenceEquivalence

/-! Whatever the reference does to an input keeps its sections and symbols, up to their
numbers (`Moved`). Each step checks this itself, so here the steps are only put together. -/
namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects LinkObjects

/-- The sections of a file are numbered from 0, and their contents lie in it. -/
theorem read_shape {b : ByteArray} {f : FileInfo} (ok : readInfoAs 8 1 b = .ok f) : (∀ (i : Nat) (s : Section), f.sections[i]? = some s → s.index = i) ∧
    ∀ s ∈ f.sections.toList, s.index ≠ 0 → s.kind ≠ 8 → s.start + s.size ≤ b.size := by
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  generalize all : Array.map _ (List.toArray (List.range _)) = sections at ok
  have same : f.sections = sections ∧ ∀ s ∈ sections.toList, s.index ≠ 0 → s.kind ≠ 8 → s.start + s.size ≤ b.size := by
    clear all
    rw [ite_eq_left (show ((1 : Nat) == 1) = true from rfl)] at ok
    obtain ⟨_,extents,ok⟩ := bind_read ok
    refine ⟨?_,fun s ms some_ loaded => ?_⟩
    · split at ok
      · obtain ⟨_,_,ok⟩ := bind_read ok
        exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
      split at ok
      · split at ok
        · obtain ⟨_,_,ok⟩ := bind_read ok
          obtain ⟨_,_,ok⟩ := bind_read ok
          exact (congrArg FileInfo.sections (Except.ok.inj ok)).symm
        · cases ok
      · cases ok
    · have := List.all_eq_true.mp (checked extents) s ms
      simp [some_,loaded] at this
      exact this.2
  refine ⟨fun i s at_ => ?_,by rw [same.1]; exact same.2⟩
  rw [same.1,← all] at at_
  simp only [Array.getElem?_map,Option.map_eq_some_iff] at at_
  obtain ⟨n,at_,rfl⟩ := at_
  have : n = i := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
    simpa using eq.symm
  rw [this]
  rfl

theorem read_sections {b : ByteArray} {f : FileInfo} (ok : readInfoAs 8 1 b = .ok f) {i : Nat} {s : Section}
    (at_ : f.sections[i]? = some s) : s.index = i := (read_shape ok).1 i s at_

theorem read_single {b : ByteArray} {f : FileInfo} (ok : readInfoAs 8 1 b = .ok f) {s t : Section} (ms : s ∈ f.sections.toList)
    (mt : t ∈ f.sections.toList) (same : s.index = t.index) : s = t := by
  obtain ⟨i,one⟩ := List.mem_iff_getElem?.mp ms
  obtain ⟨j,two⟩ := List.mem_iff_getElem?.mp mt
  rw [Array.getElem?_toList] at one two
  rw [read_sections ok one,read_sections ok two] at same
  subst same
  rw [one] at two
  exact Option.some.inj two

theorem Moved.refl {wrap : List ByteArray} {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) : Moved wrap b b f f id id := by
  have here : ∀ s ∈ f.sections.toList, f.sections[s.index]? = some s := fun s ms => by
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem ms
    have at_ : f.sections[i]? = some f.sections.toList[i] := by simp at lt; simp [lt]
    rw [read_sections read at_]
    exact at_
  refine ⟨⟨rfl,fun _ _ => rfl⟩,fun _ lt => lt,fun _ _ _ _ eq => eq,fun _ _ _ _ _ _ less => less,fun t mt lt => ⟨t,mt,lt,rfl⟩,
    fun s ms ls => ⟨s,here s ms,rfl,?_⟩,fun s ms _ _ t at_ => by rw [show f.sections[id s.index]? = some s from here s ms] at at_; cases at_; rfl,
    fun s ms _ _ t at_ => by rw [show f.sections[id s.index]? = some s from here s ms] at at_; cases at_; exact ⟨rfl,rfl,fun _ _ => ⟨fun _ _ _ _ => rfl,fun x at_ rel => ⟨x,at_,rel,rfl⟩⟩,fun _ => rfl⟩,
    fun r mr rel => ⟨r,mr,rel,rfl⟩,fun i s at_ => ⟨s,at_,.inl ⟨rfl,rfl,rfl,fun _ => rfl⟩⟩,
    fun _ i s t gi at_ => by rw [show f.symbols[id i]? = some s from gi.1] at at_; cases at_; rfl,fun _ _ _ _ _ _ _ lt => lt,fun _ k t gk => ⟨k,t,gk,rfl⟩,
    fun _ => ⟨rfl,fun _ => id,id,fun i s t at_ there => ?_,fun t mt at_ n mn some_ few => ⟨t,mt,at_,rfl,n,mn,some_,few,rfl⟩,
      fun q mq aq m mm some_ _ _ => .inr ⟨q,mq,aq,rfl,mm,some_⟩,fun s ms _ t at_ => ?_,fun s ms _ _ some_ t at_ => ?_,fun s ms _ _ t at_ j _ h => ?_⟩⟩
  rotate_left
  · rw [show f.symbols[id i]? = some s from at_] at there; cases there; exact ⟨rfl,id⟩
  · rw [show f.sections[id s.index]? = some s from here s ms] at at_; cases at_; exact ⟨rfl,fun _ => rfl⟩
  · rw [show f.sections[id s.index]? = some s from here s ms] at at_; cases at_; exact some_
  · rw [show f.sections[id s.index]? = some s from here s ms] at at_; cases at_; exact h
  unfold keeps
  simp [ls]

/-- Without `--wrap`, a symbol of a section with contents was one before. -/
theorem Moved.symbol_home {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (m : Moved [] b new f g place symbol)
    (read : readInfoAs 8 1 b = .ok f) {i : Nat} {s : Relr.Elf.Objects.Symbol} (at_ : f.symbols[i]? = some s) :
    ∃ t, g.symbols[symbol i]? = some t ∧ t.info = s.info ∧ (Has g t.sect → t.sect = place s.sect) := by
  obtain ⟨t,there,⟨info,_,_,sect⟩ | ⟨no,_⟩⟩ := m.symbols i s at_
  · refine ⟨t,there,info,fun h => sect (.inr (.inr ?_))⟩
    obtain ⟨c,here,ls⟩ := ((m.follows rfl).symbols i s t at_ there).2 h
    exact ⟨c,here,read_sections read here,ls⟩
  · rw [untouched] at no; cases no

/-- Without `--wrap`, a member of a group that has contents was a member before. -/
theorem Moved.grouped {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat} (m : Moved [] b new f g place symbol)
    (first : readInfoAs 8 1 b = .ok f) (last : readInfoAs 8 1 new = .ok g) {t : Section} (mt : t ∈ g.sections.toList) (lt : lasting t = true)
    (kind : t.kind = 17) {n : Nat} (mem : n ∈ groupMembers new t) (has : Has g n) :
    ∃ s ∈ f.sections.toList, lasting s = true ∧ s.kind = 17 ∧ t.index = place s.index ∧ ∃ k ∈ groupMembers b s, n = place k := by
  obtain ⟨s,ms,ls,eq⟩ := m.onto t mt lt
  obtain ⟨t₂,at_,same,keep⟩ := m.kept s ms ls
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mt
  rw [Array.getElem?_toList] at here
  obtain rfl : t = t₂ := by
    rw [← eq,read_sections last here,here] at at_
    exact Option.some.inj at_
  unfold keeps at keep
  simp only [Bool.and_eq_true,beq_iff_eq] at keep
  have kind' : s.kind = 17 := keep.1.1.1.1.2.symm.trans kind
  have group := m.groups s ms ls kind' t at_
  unfold groupMembers at mem
  rw [group.size] at mem
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp mj
  obtain ⟨c,here,lc⟩ := (m.follows rfl).members s ms ls kind' t at_ j lt has
  exact ⟨s,ms,ls,kind',eq,_,List.mem_map.mpr ⟨j,mj,rfl⟩,(group.members j lt).1 c here (read_sections first here) lc⟩

/-- What the check of an edit shows. With `--wrap` it also gives the names. -/
def Shown (o : LinkFinish.Options) (b c : ByteArray) : Prop := ∀ f g, readInfoAs 8 1 b = .ok f → readInfoAs 8 1 c = .ok g →
  ∃ place symbol, Moved o.wrap b c f g place symbol ∧ (o.wrap.isEmpty = false → Named o.wrap o.wrapOwn f g symbol)

/-- What the check of an edit shows, and that it does not make a file readable. Without `--wrap` the edit also keeps the relocations. -/
def Checked (o : LinkFinish.Options) (b c : ByteArray) : Prop :=
  Shown o b c ∧ (∀ g, readInfoAs 8 1 c = .ok g → ∃ f, readInfoAs 8 1 b = .ok f) ∧ (o.wrap.isEmpty = true → moved b c = true ∧ keptRows b c = true)

/-- An edit either leaves the file alone or ran the check. -/
theorem object_moved {o : LinkFinish.Options} {name : String} {hide : Bool} {b : ByteArray} {s t : LinkFinish.Inputs} {new : Option ByteArray}
    (ok : (o.object name hide b).run s = .ok (new,t)) : new = none ∨ ∃ c, new = some c ∧ Checked o b c := by
  have one {marked : Bool} {y : LinkEdit.Object} {r : Option ByteArray} (ran : o.edited marked b y = .ok r) : ∃ c, r = some c ∧ Checked o b c := by
    unfold LinkFinish.Options.edited at ran
    obtain ⟨c,_,ran⟩ := bind_read ran
    obtain ⟨_,ok,ran⟩ := bind_read ran
    obtain ⟨_,rows,ran⟩ := bind_read ran
    cases ran
    have ok := checked ok
    refine ⟨c,rfl,fun f g old read => ?_,fun g read => ?_,fun plain => ⟨by simpa only [plain,ite_true] using ok,by simpa [plain] using checked rows⟩⟩
    rotate_left
    · cases plain : o.wrap.isEmpty with
      | true => simp only [plain,ite_true] at ok; exact moved_reads ok read
      | false => simp only [plain,Bool.false_eq_true,ite_false] at ok; exact movedNames_reads ok read
    cases plain : o.wrap.isEmpty with
    | true =>
      simp only [plain,ite_true] at ok
      rw [List.isEmpty_iff.mp plain]
      exact ⟨_,_,moved_sound ok old read,fun no => by cases no⟩
    | false =>
      simp only [plain,Bool.false_eq_true,ite_false] at ok
      obtain ⟨symbol,moved_,named_⟩ := movedNames_sound ok old read
      exact ⟨_,symbol,moved_,fun _ => named_⟩
  have step {α β : Type} {x : LinkFinish.Edit α} {k : α → LinkFinish.Edit β} {u : LinkFinish.Inputs} {r : β × LinkFinish.Inputs}
      (ran : (x >>= k).run u = .ok r) : ∃ a v, x.run u = .ok (a,v) ∧ (k a).run v = .ok r := by
    obtain ⟨⟨a,v⟩,first,rest⟩ := bind_read ran
    exact ⟨a,v,first,rest⟩
  have lift {α : Type} {x : LinkObjects.ResultOf α} {u v : LinkFinish.Inputs} {a : α}
      (ran : (liftM x : LinkFinish.Edit α).run u = .ok (a,v)) : x = .ok a := by
    cases x with
    | error e => cases ran
    | ok y => cases ran; rfl
  have last {r : Option ByteArray} {u v : LinkFinish.Inputs} (ran : (pure r : LinkFinish.Edit _).run u = .ok (new,v)) : r = new := by
    cases ran; rfl
  have plain {r : Option ByteArray} (ran : o.plain name hide b = .ok r) : r = none ∨ ∃ c, r = some c ∧ Checked o b c := by
    unfold LinkFinish.Options.plain at ran
    split at ran
    · exact .inl (Except.ok.inj ran).symm
    have rest (x : LinkEdit.Object) (ran : (do let y ← o.change hide x
                                               if LinkFinish.unchanged x y then return none
                                               o.edited false b y) = .ok r) : r = none ∨ ∃ c, r = some c ∧ Checked o b c := by
      obtain ⟨y,_,ran⟩ := bind_read ran
      split at ran
      · exact .inl (Except.ok.inj ran).symm
      · exact .inr (one ran)
    dsimp only at ran
    split at ran
    · exact rest _ ran
    · split at ran
      · exact .inl (Except.ok.inj ran).symm
      · cases ran
  -- Only the selected edit matters. Keep the continuations opaque when splitting.
  have branch {p : Prop} [Decidable p] {x y : LinkFinish.Edit (Option ByteArray)} {u : LinkFinish.Inputs}
      (ran : (if p then x else y).run u = .ok (new,t)) :
      x.run u = .ok (new,t) ∨ y.run u = .ok (new,t) := by
    split at ran
    · exact .inl ran
    · exact .inr ran
  unfold LinkFinish.Options.object at ok
  rcases branch ok with ok | ok
  · obtain ⟨r,_,first,ok⟩ := step ok
    obtain ⟨_,_,_,ok⟩ := step ok
    rw [← last ok]
    exact plain (lift first)
  rcases branch ok with ok | ok
  · exact .inl (last ok).symm
  obtain ⟨_,_,_,ok⟩ := step ok
  split at ok
  · obtain ⟨_,_,_,ok⟩ := step ok
    exact .inl (last ok).symm
  obtain ⟨_,_,_,ok⟩ := step ok
  obtain ⟨_,_,_,ok⟩ := step ok
  dsimp only at ok
  rcases branch ok with ok | ok
  · rcases branch ok with ok | ok
    · exact .inl (last ok).symm
    · exact .inr (one (lift ok))
  · obtain ⟨_,_,_,ok⟩ := step ok
    obtain ⟨_,_,_,ok⟩ := step ok
    exact .inr (one (lift ok))

theorem finished_moved {o : LinkFinish.Options} {path hide old s t new} (ran : (o.object path hide old).run s = .ok (new,t)) {f g : FileInfo}
    (first : readInfoAs 8 1 old = .ok f) (last : readInfoAs 8 1 (new.getD old) = .ok g) : ∃ place symbol, Moved o.wrap old (new.getD old) f g place symbol := by
  rcases object_moved ran with rfl | ⟨c,rfl,ok⟩
  · rw [show (none.getD old : ByteArray) = old from rfl,first] at last
    cases last
    exact ⟨id,id,.refl first⟩
  · obtain ⟨place,symbol,moved_,_⟩ := ok.1 _ _ first last
    exact ⟨place,symbol,moved_⟩

theorem expand_moved {wrap old b x} {f h : FileInfo} (read : readInfoAs 8 1 b = .ok h) (ran : StaticRelocations.expand b h = .ok x) :
    readInfoAs 8 1 x.1 = .ok x.2 ∧ ((∃ p u, Moved wrap old b f h p u) → ∃ p u, Moved wrap old x.1 f x.2 p u) := by
  unfold StaticRelocations.expand at ran
  dsimp only at ran
  split at ran
  · cases ran; exact ⟨read,id⟩
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,last,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,ok,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  cases ran
  exact ⟨last,fun ⟨_,_,one⟩ => ⟨_,_,one.trans (moved_sound (checked ok) read last)⟩⟩

theorem lower_moved {wrap old b x} {f h : FileInfo} (read : readInfoAs 8 1 b = .ok h) (ran : TlsLower.lower b h = .ok x) :
    readInfoAs 8 1 x.1 = .ok x.2 ∧ ((∃ p u, Moved wrap old b f h p u) → ∃ p u, Moved wrap old x.1 f x.2 p u) := by
  unfold TlsLower.lower at ran
  split at ran
  · cases ran; exact ⟨read,id⟩
  obtain ⟨_,_,ran⟩ := bind_read ran
  split at ran
  · obtain ⟨_,last,ran⟩ := bind_read ran
    obtain ⟨_,_,ran⟩ := bind_read ran
    obtain ⟨_,ok,ran⟩ := bind_read ran
    obtain ⟨_,_,ran⟩ := bind_read ran
    cases ran
    exact ⟨last,fun ⟨_,_,one⟩ => ⟨_,_,one.trans (moved_sound (checked ok) read last)⟩⟩
  · cases ran

theorem rewrite_moved {wrap old b spelt c} {f h g : FileInfo} (read : readInfoAs 8 1 b = .ok h) (ran : StaticVersion.rewrite spelt b h = .ok c)
    (last : readInfoAs 8 1 c = .ok g) (one : ∃ p u, Moved wrap old b f h p u) : ∃ p u, Moved wrap old c f g p u := by
  obtain ⟨p,u,one⟩ := one
  unfold StaticVersion.rewrite at ran
  split at ran
  · cases ran
    rw [read] at last
    cases last
    exact ⟨p,u,one⟩
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  obtain ⟨_,ok,ran⟩ := bind_read ran
  obtain ⟨_,_,ran⟩ := bind_read ran
  cases ran
  exact ⟨_,_,one.trans (moved_sound (checked ok) read last)⟩

theorem prepared_moved {o : LinkFinish.Options} {old new : ByteArray} (steps : Equivalence.Prepared o old new) {f : FileInfo}
    (first : readInfoAs 8 1 old = .ok f) : ∀ {g : FileInfo}, readInfoAs 8 1 new = .ok g → ∃ place symbol, Moved o.wrap old new f g place symbol := by
  intro g last
  cases steps with
  | edited ran => exact finished_moved ran first last
  | relaxed ran read expanded lowered =>
    obtain ⟨read₁,one⟩ := expand_moved read expanded
    obtain ⟨read₂,two⟩ := lower_moved read₁ lowered
    cases read₂.symm.trans last
    exact two (one (finished_moved ran first read))
  | renamed ran read expanded lowered spelt =>
    obtain ⟨read₁,one⟩ := expand_moved read expanded
    obtain ⟨read₂,two⟩ := lower_moved read₁ lowered
    exact rewrite_moved read₂ spelt last (two (one (finished_moved ran first read)))

theorem prepared_reads {o : LinkFinish.Options} {old new : ByteArray} (steps : Equivalence.Prepared o old new) :
    ∀ {g : FileInfo}, readInfoAs 8 1 new = .ok g → ∃ f, readInfoAs 8 1 old = .ok f := by
  have finished {path hide s t new} (ran : (o.object path hide old).run s = .ok (new,t)) {g : FileInfo} (last : readInfoAs 8 1 (new.getD old) = .ok g) :
      ∃ f, readInfoAs 8 1 old = .ok f := by
    rcases object_moved ran with rfl | ⟨c,rfl,ok⟩
    · exact ⟨g,last⟩
    · exact ok.2.1 g last
  intro g last
  cases steps with
  | edited ran => exact finished ran last
  | relaxed ran read => exact finished ran read
  | renamed ran read => exact finished ran read

/-! ## A test

GCC 13 made this object with `-O1 -g1` from a file with an inline function that has a static variable, a string, and
references to an undefined and a defined variable. It has .comment, debug information, a group and .eh_frame. -/

private def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

private def unhex (s : String) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut high := none
  for c in s.toList do
    if c.isWhitespace then continue
    match high with
    | none => high := some (digit c)
    | some h => out := out.push (16*h + digit c).toUInt8; high := none
  return out

def sample : ByteArray := unhex "
7f454c4602010103000000000000000001003e00010000000000000000000000000000000000000018090000000000000000000040000000000040001900180001
00000007000000f30f1efa488d0500000000c3f30f1efa8b05000000008d50018915000000008b15000000008d0450030500000000c30003000000612073747269
6e6700000000ab0000000500010800000000010000000021000000000000000000000000000000002f0000000000000000000000020000000001020c0300000000
010305090300000000000000000472756e000105050000000000000000000000002300000000000000019c8300000005a100000000000000000000001800000000
00000001051900060000000001040d0000000000000000000000000c00000000000000019c070000000001010c000000000300011101250e130b031f1b1f110112
0710170000023400030e3a0b3b0b390b3f193c190000033400030e3a0b3b0b390b3f1902180000042e013f1903083a0b3b0b390b6e0e1101120740187a19011300
00051d00311311011207580b590b570b0000062e003f19030e3a0b3b0b390b6e0e1101120740187a190000072e003f19030e3a0b3b0b390b6e0e200b0000002c00
000002000000000008000000000000000000000000002f000000000000000000000000000000000000000000000060000000050008002a000000010101fb0e0d00
010101010000000100000101011f010000000002011f020f02000000000000000000000514000902000000000000000015051d000204014a052974050b21053746
0523000204010878052a6602010001015f5a35747769636569005f5a3372756e7600636f756e7400776f7264006f74686572005f5a34776f72647600474e552043
2b2b31372031332e332e30202d6d74756e653d67656e65726963202d6d617263683d7838362d3634202d6731202d4f31202d666173796e6368726f6e6f75732d75
6e77696e642d7461626c6573202d66737461636b2d70726f746563746f722d7374726f6e67202d66737461636b2d636c6173682d70726f74656374696f6e202d66
63662d70726f74656374696f6e007477696365002e00742e637070002e00742e63707000742e63707000004743433a20285562756e74752031332e332e302d3675
62756e7475327e32342e30342e32292031332e332e300000000000040000001000000005000000474e5500020000c0040000000300000000000000140000000000
0000017a5200017810011b0c070890010000100000001c000000000000000c00000000000000100000003000000000000000230000000000000000000000000000
0000000000000000000000000000000000010000000400f1ff00000000000000000000000000000000000000000300020000000000000000000000000000000000
0000000003000800000000000000000000000000000000000000000003000a00000000000000000000000000000000000000000003000d00000000000000000000
000000000000000000000003000f000000000000000000000000000000000000000000030010000000000000000000000000000000000007000000000006000000
00000000000000000000000000000c0000001200020000000000000000000c0000000000000015000000120002000c0000000000000023000000000000001d0000
00a1000700000000000000000004000000000000002b00000010000000000000000000000000000000000000003100000011000400000000000000000004000000
0000000000742e637070002e4c4330005f5a34776f726476005f5a3372756e76005f5a5a3574776963656945316e006f7468657200636f756e7400000700000000
0000000200000008000000fcffffffffffffff1200000000000000020000000b000000fcffffffffffffff1b00000000000000020000000b000000fcffffffffff
ffff2100000000000000020000000c000000fcffffffffffffff2a00000000000000020000000d000000fcffffffffffffff08000000000000000a000000040000
0000000000000000000d000000000000000a000000060000002c0000000000000012000000000000000a0000000700000002000000000000001600000000000000
0a0000000700000000000000000000001a00000000000000010000000200000000000000000000002a000000000000000a0000000500000000000000000000002f
000000000000000a000000060000001d0000000000000037000000000000000a0000000600000012000000000000004000000000000000010000000d0000000000
00000000000050000000000000000a000000060000000a00000000000000540000000000000001000000020000000c000000000000006f00000000000000010000
0002000000100000000000000084000000000000000a0000000600000018000000000000008b000000000000000a0000000600000023000000000000008f000000
0000000001000000020000000000000000000000a2000000000000000a00000006000000c100000000000000a9000000000000000a000000060000000000000000
00000006000000000000000a00000003000000000000000000000010000000000000000100000002000000000000000000000022000000000000000a0000000700
000008000000000000002c000000000000000a000000070000000a0000000000000031000000000000000a0000000700000010000000000000003b000000000000
0001000000020000000000000000000000200000000000000002000000020000000000000000000000340000000000000002000000020000000c00000000000000
002e73796d746162002e737472746162002e7368737472746162002e72656c612e74657874002e64617461002e627373002e726f646174612e737472312e31002e
6273732e5f5a5a3574776963656945316e002e72656c612e64656275675f696e666f002e64656275675f616262726576002e72656c612e64656275675f6172616e
676573002e72656c612e64656275675f6c696e65002e64656275675f737472002e64656275675f6c696e655f737472002e636f6d6d656e74002e6e6f74652e474e
552d737461636b002e6e6f74652e676e752e70726f7065727479002e72656c612e65685f6672616d65002e67726f75700000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed000000110000000000000000
000000000000000000000040000000000000000800000000000000160000000b000000040000000000000004000000000000002000000001000000060000000000
0000000000000000000048000000000000002f000000000000000000000000000000010000000000000000000000000000001b0000000400000040000000000000
0000000000000000005005000000000000780000000000000016000000020000000800000000000000180000000000000026000000010000000300000000000000
0000000000000000780000000000000004000000000000000000000000000000040000000000000000000000000000002c00000008000000030000000000000000
000000000000007c000000000000000000000000000000000000000000000001000000000000000000000000000000310000000100000032000000000000000000
0000000000007c00000000000000090000000000000000000000000000000100000000000000010000000000000040000000080000000302000000000000000000
0000000000880000000000000004000000000000000000000000000000040000000000000000000000000000005800000001000000000000000000000000000000
000000008800000000000000af00000000000000000000000000000001000000000000000000000000000000530000000400000040000000000000000000000000
000000c805000000000000980100000000000016000000080000000800000000000000180000000000000064000000010000000000000000000000000000000000
000037010000000000008e000000000000000000000000000000010000000000000000000000000000007700000001000000000000000000000000000000000000
00c5010000000000003000000000000000000000000000000001000000000000000000000000000000720000000400000040000000000000000000000000000000
60070000000000003000000000000000160000000b000000080000000000000018000000000000008b0000000100000000000000000000000000000000000000f5
0100000000000064000000000000000000000000000000010000000000000000000000000000008600000004000000400000000000000000000000000000009007
0000000000006000000000000000160000000d00000008000000000000001800000000000000970000000100000030000000000000000000000000000000590200
0000000000c700000000000000000000000000000001000000000000000100000000000000a2000000010000003000000000000000000000000000000020030000
000000001600000000000000000000000000000001000000000000000100000000000000b200000001000000300000000000000000000000000000003603000000
0000002e00000000000000000000000000000001000000000000000100000000000000bb0000000100000000000000000000000000000000000000640300000000
00000000000000000000000000000000000001000000000000000000000000000000cb000000070000000200000000000000000000000000000068030000000000
002000000000000000000000000000000008000000000000000000000000000000e300000001000000020000000000000000000000000000008803000000000000
4000000000000000000000000000000008000000000000000000000000000000de0000000400000040000000000000000000000000000000f00700000000000030
00000000000000160000001400000008000000000000001800000000000000010000000200000000000000000000000000000000000000c8030000000000005001
0000000000001700000009000000080000000000000018000000000000000900000003000000000000000000000000000000000000001805000000000000370000
00000000000000000000000000010000000000000000000000000000001100000003000000000000000000000000000000000000002008000000000000f4000000
00000000000000000000000001000000000000000000000000000000"

/-- The edit of an object, and then the plain form of its relocations and TLS accesses. -/
def prepare (b : ByteArray) : LinkObjects.ResultOf (ByteArray × ByteArray) := do
  let (new,_) ← (({} : LinkFinish.Options).object "sample.o" false b).run {}
  let some new := new | throw "the object is not edited"
  let f ← readInfoAs 8 1 new
  let (c,h) ← StaticRelocations.expand new f
  return (new,(← TlsLower.lower c h).1)

/-- Whether the statement holds, the new numbers of the sections with contents, and those of the symbols. -/
def outcome (b : ByteArray) : LinkObjects.ResultOf (Bool × List (Nat × Nat) × List Nat) := do
  let (_,new) ← prepare b
  let f ← readInfoAs 8 1 b
  let g ← readInfoAs 8 1 new
  let ps := (f.sections.toList.filter lasting).map fun s => (s.index,places f g s.index)
  return (moved b new,ps,(List.range f.symbols.size).map (symbolIn f g))

-- Section 4 is .data, 6 is .rodata.str1.1 and 20 is .eh_frame. Symbol 9 is the first global one.
#guard (outcome sample).toOption = some (true,
  [(1,1),(2,2),(4,3),(5,4),(6,5),(7,6),(8,7),(10,8),(11,9),(13,10),(15,11),(16,12),(17,13),(18,14),(19,15),(20,16)],
  [0,2,3,4,5,6,7,8,9,11,12,13,14,15])

/-- The check sees a changed byte of a section. -/
def damaged (b : ByteArray) (sect : Nat) : LinkObjects.ResultOf Bool := do
  let (_,new) ← prepare b
  let f ← readInfoAs 8 1 b
  let some s := f.sections[sect]? | throw "no such section"
  return moved (b.set! s.start (b.get! s.start + 1)) new

#guard [4,6,17].all fun n => (damaged sample n).toOption = some false

/-- The check sees a relocation that uses another symbol. Only debug information may do so. -/
def misled (b : ByteArray) (sect : Nat) : LinkObjects.ResultOf Bool := do
  let (_,new) ← prepare b
  let g ← readInfoAs 8 1 new
  let some r := g.sections.toList.find? fun r => r.relocations && r.info == sect | throw "no such table"
  return moved b (new.set! (r.start+12) (new.get! (r.start+12) + 1))

-- Section 2 is .text and 7 is .debug_info.
#guard ([2,7].map fun n => (misled sample n).toOption) = [some false,some true]

/-- The other check sees a changed place, type or addend of a relocation in a loaded section. -/
def altered (b : ByteArray) (sect byte : Nat) : LinkObjects.ResultOf Bool := do
  let (_,new) ← prepare b
  let g ← readInfoAs 8 1 new
  let some r := g.sections.toList.find? fun r => r.relocations && r.info == sect | throw "no such table"
  return keptRows b (new.set! (r.start+byte) (new.get! (r.start+byte) + 1))

#guard (do let (_,new) ← prepare sample; return keptRows sample new : LinkObjects.ResultOf Bool).toOption = some true
#guard [0,8,12,16].all fun byte => (altered sample 2 byte).toOption = some false

/-- An object with one instruction in .init and no symbol table, like the crtn.o of glibc. -/
def bare : ByteArray := unhex "
7f454c4602010100000000000000000001003e00010000000000000000000000000000000000000058000000000000000000000040000000000040000300020090
002e7368737472746162002e696e697400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000b000000010000000600000000000000000000000000000040000000000000000100000000000000000000
0000000000010000000000000000000000000000000100000003000000000000000000000000000000000000004100000000000000110000000000000000000000
0000000001000000000000000000000000000000"

-- It gets a marker with -Map and with --emit-relocs.
#guard [({map := some "map"} : LinkFinish.Options),{emitRelocs := true}].all fun o =>
  match (o.object "crtn.o" false bare).run {} with
  | .ok (some new,_) => moved bare new && keptRows bare new
  | _ => false

/-- With `--wrap=other`, whether the check holds and the new name of the reference to `other`. -/
def wrappedOutcome (b : ByteArray) : LinkObjects.ResultOf (Bool × List Nat) := do
  let (new,_) ← (({wrap := [LinkEdit.ascii "other"]} : LinkFinish.Options).object "sample.o" false b).run {}
  let some new := new | throw "the object is not edited"
  let f ← readInfoAs 8 1 b
  let g ← readInfoAs 8 1 new
  let table := symbolTable [LinkEdit.ascii "other"] true f g
  return (movedNames [LinkEdit.ascii "other"] false true b new,((List.range f.symbols.size).filterMap fun i =>
    if (f.symbols[i]?).any (spelling · == LinkEdit.ascii "other") then (g.symbols[table.getD i 0]?).map (·.name) else none).flatten)

#guard (wrappedOutcome sample).toOption = some (true,("__wrap_other".toUTF8.toList.map (·.toNat)))

#print axioms object_moved
#print axioms read_shape
#print axioms read_single
#print axioms prepared_moved
#print axioms prepared_reads

end LinkReference.Edited
