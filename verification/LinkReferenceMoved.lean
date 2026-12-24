import LinkFinishStage
import LinkStaticInputs

/-! The reference edits most objects before it links them. The editor writes the tables of
relocations behind all other sections and the markers for debug information between the local
and the global symbols. So sections and symbols get new numbers. `Moved` says which, and what
stays the same. `moved` checks it, and the test below runs that on an object from GCC. -/
namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects

/-- A section that is not a table of relocations, symbols or names, nor a hint for profiles. -/
def lasting (s : Section) : Bool :=
  s.index != 0 && !s.relocations && ![2,3,18].contains s.kind && !LinkEdit.hint s.kind

/-- The section has the name .eh_frame. -/
def unwinds (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  (f.sections[sectionNames b]?).any fun t =>
    match nameAt b t (number b (number b 40 8 + 64*s.index) 4) with
    | .ok n => LinkObjects.isUnwind n
    | .error _ => false

/-- Section `s` of the old file still has these contents in the new one, as `t`. -/
def keeps (b new : ByteArray) (f g : FileInfo) (s t : Section) : Bool :=
  lasting t && t.kind == s.kind && t.flags == s.flags && t.stride == s.stride && unwinds new g t == unwinds b f s &&
    -- A group lists section numbers, and repeated CIEs are merged.
    (s.kind == 17 || unwinds b f s || (t.size == s.size &&
      -- TLS accesses in code get shorter forms.
      (s.kind == 8 || (s.flags &&& 4 != 0 && f.sections.toList.any fun r => r.relocations && r.info == s.index) ||
        new.extract t.start (t.start+t.size) == b.extract s.start (s.start+s.size))))

/-- What an edited object keeps, and the new numbers of its sections and symbols. Names of symbols are not
here, because --wrap and symbol versions change them. -/
structure Moved (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
  /-- Reserved numbers, such as SHN_ABS, stay. -/
  fixed : place 0 = 0 ∧ ∀ n, 2^32 ≤ n → place n = n
  small : ∀ n < 2^32, place n < 2^32
  /-- No other number, also outside the file, becomes that of a section with contents. -/
  own : ∀ s ∈ f.sections.toList, lasting s = true → ∀ n, place n = place s.index → n = s.index
  order : ∀ s ∈ f.sections.toList, ∀ t ∈ f.sections.toList, lasting s = true → lasting t = true → s.index < t.index →
    place s.index < place t.index
  onto : ∀ t ∈ g.sections.toList, lasting t = true → ∃ s ∈ f.sections.toList, lasting s = true ∧ t.index = place s.index
  kept : ∀ s ∈ f.sections.toList, lasting s = true → ∃ t, g.sections[place s.index]? = some t ∧ keeps b new f g s t = true
  symbols : ∀ (i : Nat) (s : Relr.Elf.Objects.Symbol), f.symbols[i]? = some s → ∃ t, g.symbols[symbol i]? = some t ∧
    t.info = s.info ∧ t.value = s.value ∧ t.size = s.size ∧
    -- An unused symbol of a table loses its section.
    (s.sect = 0 ∨ 2^32 ≤ s.sect ∨ (∃ c ∈ f.sections.toList, c.index = s.sect ∧ lasting c = true) → t.sect = place s.sect)

/-! ## The numbers of the editor -/

def pairs (f g : FileInfo) : List (Section × Section) := (f.sections.toList.filter lasting).zip (g.sections.toList.filter lasting)

/-- Sections with contents stay in order. All other numbers become 0. -/
def placeIn (ps : List (Section × Section)) (n : Nat) : Nat :=
  if 2^32 ≤ n then n else ((ps.find? (·.1.index == n)).map (·.2.index)).getD 0

/-- Local symbols move behind the marker of the file, and global ones behind all markers. -/
def symbolIn (f g : FileInfo) (i : Nat) : Nat :=
  let more := g.symbols.size - f.symbols.size
  if i == 0 then 0 else if (f.symbols[i]?).any (·.binding == 0) then i + min 1 more else i + more

def moved (b new : ByteArray) (f g : FileInfo) : Bool :=
  let ps := pairs f g
  let place := placeIn ps
  let old := f.sections.toList.filter lasting
  ps.all (fun (s,t) => 0 < s.index && t.index < 2^32) && old.all (fun s => s.index < 2^32) &&
    old.all (fun s => (g.sections[place s.index]?).any fun t => t.index == place s.index && keeps b new f g s t) &&
    (g.sections.toList.filter lasting).all (fun t => old.any fun s => t.index == place s.index) &&
    old.all (fun s => ps.all fun (u,v) => (u.index < s.index || place s.index ≤ v.index) && (u.index == s.index || v.index != place s.index)) &&
    (List.range f.symbols.size).all fun i => (f.symbols[i]?).all fun s => (g.symbols[symbolIn f g i]?).any fun t =>
      t.info == s.info && t.value == s.value && t.size == s.size &&
        (t.sect == place s.sect || !(s.sect == 0 || 2^32 ≤ s.sect || old.any (·.index == s.sect)))

theorem place_cases (ps : List (Section × Section)) (n : Nat) : (2^32 ≤ n ∧ placeIn ps n = n) ∨
    (n < 2^32 ∧ (placeIn ps n = 0 ∨ ∃ p ∈ ps, p.1.index = n ∧ placeIn ps n = p.2.index)) := by
  unfold placeIn
  by_cases big : 2^32 ≤ n
  · exact .inl ⟨big,ite_eq_left big⟩
  refine .inr ⟨Nat.lt_of_not_le big,?_⟩
  rw [ite_eq_right big]
  cases found : ps.find? (·.1.index == n) with
  | none => exact .inl rfl
  | some p => exact .inr ⟨p,List.mem_of_find?_eq_some found,by simpa using List.find?_some found,rfl⟩

theorem moved_sound {b new : ByteArray} {f g : FileInfo} (ok : moved b new f g = true) :
    Moved b new f g (placeIn (pairs f g)) (symbolIn f g) := by
  unfold moved at ok
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_filter,Option.any_eq_true,Option.all_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,List.any_eq_true,and_imp,Prod.forall,Bool.not_eq_true',List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨bounds,tight⟩,kept⟩,onto⟩,order⟩,symbols⟩ := ok
  have cases_ := place_cases (pairs f g)
  have small : ∀ n < 2^32, placeIn (pairs f g) n < 2^32 := fun n lt => by
    rcases cases_ n with ⟨big,_⟩ | ⟨_,none_ | ⟨p,mp,_,eq⟩⟩
    · omega
    · omega
    · rw [eq]; exact (bounds _ _ mp).2
  have some_ : ∀ s ∈ f.sections.toList, lasting s = true → placeIn (pairs f g) s.index ≠ 0 := fun s ms ls => by
    obtain ⟨t,_,at_,keep⟩ := kept s ms ls
    unfold keeps lasting at keep
    simp only [Bool.and_eq_true,bne_iff_ne] at keep
    rw [← at_]
    exact keep.1.1.1.1.1.1.1.1
  have paired : ∀ s ∈ f.sections.toList, lasting s = true → s.index < 2^32 → ∃ p ∈ pairs f g, p.1.index = s.index ∧
      placeIn (pairs f g) s.index = p.2.index := fun s ms ls lt => by
    rcases cases_ s.index with ⟨big,_⟩ | ⟨_,none_ | found⟩
    · omega
    · exact absurd none_ (some_ s ms ls)
    · exact found
  have own : ∀ s ∈ f.sections.toList, lasting s = true → ∀ n, placeIn (pairs f g) n = placeIn (pairs f g) s.index → n = s.index := by
    intro s ms ls n same
    obtain ⟨q,mq,_,eq⟩ := paired s ms ls (tight s ms ls)
    have lt := (bounds _ _ mq).2
    rcases cases_ n with ⟨big,eq'⟩ | ⟨_,none_ | ⟨p,mp,is,eq'⟩⟩
    · omega
    · exact absurd (same.symm.trans none_) (some_ s ms ls)
    · rcases (order s ms ls _ _ mp).2 with done | ne
      · exact is.symm.trans done
      · exact absurd (eq'.symm.trans same) ne
  refine ⟨⟨?_,fun n big => ?_⟩,small,own,fun s ms t mt ls lt less => ?_,?_,?_,?_⟩
  · rcases cases_ 0 with ⟨big,_⟩ | ⟨_,none_ | ⟨p,mp,zero,_⟩⟩
    · omega
    · exact none_
    · have := (bounds _ _ mp).1; omega
  · rcases cases_ n with ⟨_,eq⟩ | ⟨lt,_⟩
    · exact eq
    · omega
  · obtain ⟨q,mq,is,eq⟩ := paired t mt lt (tight t mt lt)
    rcases (order s ms ls _ _ mq).1 with less' | le
    · omega
    · refine Nat.lt_of_le_of_ne (by rw [eq]; exact le) fun same => ?_
      have := own t mt lt s.index same
      omega
  · intro t mt lt
    obtain ⟨s,⟨ms,ls⟩,eq⟩ := onto t mt lt
    exact ⟨s,ms,ls,eq⟩
  · intro s ms ls
    obtain ⟨t,here,_,keep⟩ := kept s ms ls
    exact ⟨t,here,keep⟩
  · intro i s here
    obtain ⟨t,there,⟨⟨a,c⟩,d⟩,e⟩ := symbols i (Array.getElem?_eq_some_iff.mp here).1 s here
    refine ⟨t,there,a,c,d,fun h => ?_⟩
    rcases e with e | e
    · exact e
    · exfalso
      simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne,decide_eq_false_iff_not,List.any_eq_false,beq_iff_eq,List.mem_filter,and_imp] at e
      rcases h with h | h | ⟨c,mc,eq,lc⟩
      · exact e.1.1 h
      · exact e.1.2 h
      · exact e.2 c mc lc eq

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
  return (moved b new f g,(pairs f g).map fun (s,t) => (s.index,t.index),(List.range f.symbols.size).map (symbolIn f g))

-- Section 4 is .data, 6 is .rodata.str1.1 and 20 is .eh_frame. Symbol 9 is the first global one.
#guard (outcome sample).toOption = some (true,
  [(1,1),(2,2),(4,3),(5,4),(6,5),(7,6),(8,7),(10,8),(11,9),(13,10),(15,11),(16,12),(17,13),(18,14),(19,15),(20,16)],
  [0,2,3,4,5,6,7,8,9,11,12,13,14,15])

/-- The check sees a changed byte of a section. -/
def damaged (b : ByteArray) (sect : Nat) : LinkObjects.ResultOf Bool := do
  let (_,new) ← prepare b
  let f ← readInfoAs 8 1 b
  let g ← readInfoAs 8 1 new
  let some s := f.sections[sect]? | throw "no such section"
  return moved (b.set! s.start (b.get! s.start + 1)) new f g

#guard [4,6,17].all fun n => (damaged sample n).toOption = some false

#print axioms moved_sound

end LinkReference.Edited
