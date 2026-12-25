import LibraryThin

/-! **Which files a search passes over.** Bald's verdict on a file is that of the reference. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_target LibraryFormats LibraryMember LibraryThin
open LinkReference.ScriptSource (objectSuits firstMember piece judge fits thinMember nestedMember memberSuits besideArchive)
set_option linter.unusedSimpArgs false
namespace LibraryJudge

/-- The ELF class, byte order and machine field of the machine's objects. -/
def bytes (wanted : SystemLink.Machine) : List UInt8 :=
  let code := [UInt8.ofNat wanted.code,UInt8.ofNat (wanted.code/256)]
  [if wanted.format.word == 8 then 2 else 1,if wanted.format.big then 2 else 1] ++
    if wanted.format.big then code.reverse else code

theorem array4 (m : Array Std.U8 4#usize) : ∃ a b c d, m.val = [a,b,c,d] := by
  have h := m.property
  match k : m.val with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rw [k] at h; simp at h

theorem object_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (h : Array Std.U8 20#usize) : object_suits m h = ok (objectSuits wanted (raw h.val)) := by
  obtain ⟨s,cut,front⟩ := front_run h 4#usize (by decide)
  obtain ⟨m0,n0,_,d0⟩ := at_ m 0#usize (by decide)
  obtain ⟨m1,n1,_,d1⟩ := at_ m 1#usize (by decide)
  obtain ⟨m2,n2,_,d2⟩ := at_ m 2#usize (by decide)
  obtain ⟨m3,n3,_,d3⟩ := at_ m 3#usize (by decide)
  obtain ⟨h4,r4,_,c4⟩ := at_ h 4#usize (by decide)
  obtain ⟨h5,r5,_,c5⟩ := at_ h 5#usize (by decide)
  obtain ⟨h18,r18,_,c18⟩ := at_ h 18#usize (by decide)
  obtain ⟨h19,r19,_,c19⟩ := at_ h 19#usize (by decide)
  have all : raw m.val = [u m0,u m1,u m2,u m3] := by
    change (raw m.val).drop 0 = _ :: (raw m.val).drop 1 at d0
    change (raw m.val).drop 1 = _ :: (raw m.val).drop 2 at d1
    change (raw m.val).drop 2 = _ :: (raw m.val).drop 3 at d2
    change (raw m.val).drop 3 = _ :: (raw m.val).drop 4 at d3
    rw [← List.drop_zero (l := raw m.val),d0,d1,d2,d3,List.drop_eq_nil_of_le (by simp [raw])]
  have a : ((raw h.val).drop 4).take 2 = [u h4,u h5] := by
    change (raw h.val).drop 4 = _ :: (raw h.val).drop 5 at c4
    change (raw h.val).drop 5 = _ :: (raw h.val).drop 6 at c5
    rw [c4,c5]; rfl
  have z : ((raw h.val).drop 18).take 2 = [u h18,u h19] := by
    change (raw h.val).drop 18 = _ :: (raw h.val).drop 19 at c18
    change (raw h.val).drop 19 = _ :: (raw h.val).drop 20 at c19
    rw [c18,c19]; rfl
  have elf : raw ELF.val = [0x7f,69,76,70] := by unfold ELF; decide +kernel
  have right : objectSuits wanted (raw h.val) = (((raw h.val).take 4 != [0x7f,69,76,70]) ||
      ([u h4,u h5] ++ [u h18,u h19] == [u m0,u m1,u m2,u m3])) := by
    rw [← all,is_,← a,← z]; rfl
  have front : raw s.val = (raw h.val).take 4 := front
  rw [right]
  unfold object_suits
  simp only [cut,bind_ok,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,Slice.Insts.CoreCmpPartialEqSlice,same_run,front,elf,
    r4,r5,r18,r19,n0,n1,n2,n3,bne]
  cases (raw h.val).take 4 == [0x7f,69,76,70] with
  | false => simp
  | true =>
    simp only [bind_ok,not_true,decide_false,Bool.not_true,Bool.false_eq_true,ite_false,Bool.false_or,lit]
    by_cases e4 : u h4 = u m0 <;> by_cases e5 : u h5 = u m1 <;> by_cases e18 : u h18 = u m2 <;> by_cases e19 : u h19 = u m3 <;>
      simp [e4,e5,e18,e19]

theorem zero_run (h : Array Std.U8 20#usize) : has_zero h = ok ((raw h.val).contains 0) := by
  have go : ∀ (n : Nat) (i : Std.Usize), i.val ≤ 20 → 20 - i.val = n → has_zero_loop h i = ok (((raw h.val).drop i.val).contains 0) := by
    intro n
    unfold has_zero_loop
    induction n with
    | zero =>
      intro i l k
      have no : ¬ i < 20#usize := by scalar_tac
      rw [loop.eq_def,List.drop_eq_nil_of_le (by simp [raw]; omega)]
      simp only [has_zero_loop.body,no,ite_false,Std.bind_ok]
      rfl
    | succ n ih =>
      intro i l k
      have yes : i < 20#usize := by scalar_tac
      obtain ⟨x,read,_,cut⟩ := at_ h i (show i.val < 20 by omega)
      obtain ⟨j,add,wrap,jv⟩ := step_one i (by omega)
      have zero : x = 0#u8 ↔ u x = 0 := lit x 0#u8
      rw [loop.eq_def,cut,List.contains_cons,← jv]
      by_cases z : x = 0#u8
      · have one : has_zero_loop.body h i = ok (done true) := by simp only [has_zero_loop.body,yes,ite_true,read,z,bind_ok]
        simp only [one,Std.bind_ok,zero.mp z]
        rfl
      · have one : has_zero_loop.body h i = ok (cont j) := by
          simp only [has_zero_loop.body,yes,ite_true,read,z,bind_ok,ite_false,add,wrap,lift]
        have : ((0:UInt8) == u x) = false := beq_eq_false_iff_ne.mpr fun e => z (zero.mpr e.symm)
        simp only [one,Std.bind_ok,this,Bool.false_or]
        exact ih j (by omega) (by omega)
  exact go 20 0#usize (by decide) rfl

variable {L : Type} {inst : Library L} {b : ByteArray} {Good : L → Prop}

theorem object_at_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (reads : Reads inst b Good) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ f', object_at inst m f i = ok ((piece b i.val 20).all (objectSuits wanted),f') ∧ Good f' := by
  obtain ⟨o,f1,run,good1,here⟩ := reads.head f i good
  unfold object_at
  simp only [run,bind_ok,pair,← here]
  cases o with
  | none => exact ⟨f1,rfl,good1⟩
  | some a => simp only [object_run wanted m is_,bind_ok]; exact ⟨f1,rfl,good1⟩

/-- The object at a position that Bald and the reference agree on. -/
theorem met_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (reads : Reads inst b Good) (f : L) (good : Good f) {o : Option Std.Usize} {n : Option Nat} (meets : Meets b o n) :
    ∃ f', (match o with
      | none => ok (true,f)
      | some i => object_at inst m f i) = ok ((n.bind (piece b · 20)).all (objectSuits wanted),f') ∧ Good f' := by
  have meets : n.bind (piece b · 20) = (o.map (·.val)).bind (piece b · 20) := meets.symm
  rw [meets]
  cases o with
  | none => exact ⟨f,rfl,good⟩
  | some i => exact object_at_run wanted m is_ reads f good i

theorem archive_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) :
    ∃ f', archive_suits inst m f = ok (((firstMember b 8).bind (piece b · 20)).all (objectSuits wanted),f') ∧ Good f' := by
  have eight : (Slice.len ARCHIVE).val = 8 := by unfold ARCHIVE; decide +kernel
  obtain ⟨o,f1,run,good1,meets⟩ := member_run reads small f good (Slice.len ARCHIVE)
  rw [eight] at meets
  unfold archive_suits
  simp only [run,bind_ok,pair]
  exact met_run wanted m is_ reads f1 good1 meets

theorem member_suits_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ f', (if i = 0#usize then object_at inst m f 0#usize else nested_suits inst m f i) = ok (memberSuits wanted b i.val,f') := by
  unfold LinkReference.ScriptSource.memberSuits
  by_cases z : i = 0#usize
  · rw [ite_eq_left z]
    obtain ⟨f',run,_⟩ := object_at_run wanted m is_ reads f good 0#usize
    refine ⟨f',?_⟩
    rw [run,z]; rfl
  · rw [ite_eq_right z]
    have : (i.val == 0) = false := beq_eq_false_iff_ne.mpr fun e => z (UScalar.eq_of_val_eq (by simpa using e))
    obtain ⟨o,f1,run,good1,meets⟩ := nested_run reads small f good i
    unfold nested_suits
    simp only [run,bind_ok,pair,this,Bool.false_eq_true,ite_false]
    obtain ⟨f',run',_⟩ := met_run wanted m is_ reads f1 good1 meets
    exact ⟨f',run'⟩

/-- The file with this title in a thin archive at `path`. A file whose title is not UTF-8 counts as absent. -/
def neighbour (files : String → Option ByteArray) (path : String) (title : List UInt8) : Option ByteArray :=
  (String.fromUTF8? ⟨title.toArray⟩).bind fun title => files (besideArchive path title)

/-- `beside` opens these files. -/
def Beside (inst : Library L) (Good : L → Prop) (near : List UInt8 → Option ByteArray) : Prop :=
  ∀ f (title : Slice Std.U8), Good f → ∃ o f', inst.beside f title = ok (o,f') ∧ Good f' ∧
    match o with
    | none => near (raw title.val) = none
    | some g => ∃ c Good', near (raw title.val) = some c ∧ Reads inst c Good' ∧ Good' g ∧ c.size ≤ Std.Usize.max

/-- The verdict of the reference, with the first member of a thin archive at hand. -/
def verdict (wanted : SystemLink.Machine) (files : String → Option ByteArray) (path : String) (b : ByteArray) : Bool :=
  match judge wanted path b with
  | .now ok => ok
  | .file member at_ => (files member).all fun c => memberSuits wanted c at_

theorem member_far (wanted : SystemLink.Machine) {c : ByteArray} {n : Nat} (small : c.size ≤ Std.Usize.max) (large : Std.Usize.max < n) :
    memberSuits wanted c n = true := by
  have none_ : nestedMember c n = none := by
    unfold LinkReference.ScriptSource.nestedMember LinkReference.ScriptSource.headerAt
    rw [piece_none n 60 (by omega)]
    cases piece c 0 20 with
    | none => rfl
    | some x => simp only [Option.bind_eq_bind,Option.bind_some]; split <;> rfl
  have : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold LinkReference.ScriptSource.memberSuits
  simp only [this,Bool.false_eq_true,ite_false,none_]
  rfl

theorem slice_run (v : alloc.vec.Vec Std.U8) (i e : Std.Usize) (lo : i.val ≤ e.val) (hi : e.val ≤ v.val.length) :
    ∃ s : Slice Std.U8, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v { start := i, «end» := e } = ok s ∧
      s.val = (v.val.drop i.val).take (e.val - i.val) := by
  have same : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  obtain ⟨s,run,is_⟩ := cut_run (alloc.vec.Vec.deref v) i e lo (by rw [same]; exact hi)
  have view : alloc.vec.Vec.deref v = v.slice := Slice.ext _ _ (Slice.from_val _ _)
  refine ⟨s,?_,by rw [is_,same]⟩
  rw [view] at run
  exact run

/-- What the reference says about the first member of a thin archive. -/
def thinly (wanted : SystemLink.Machine) (near : List UInt8 → Option ByteArray) (n : Option (List UInt8 × Nat)) : Bool :=
  n.all fun (title,at_) => (near title).all fun c => memberSuits wanted c at_

theorem thin_suits_run (wanted : SystemLink.Machine) (m : Array Std.U8 4#usize) (is_ : raw m.val = bytes wanted)
    (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) {near : List UInt8 → Option ByteArray} (beside : Beside inst Good near)
    (fit : ∀ title c, near title = some c → c.size ≤ Std.Usize.max) (f : L) (good : Good f) :
    ∃ f', thin_suits inst m f = ok (thinly wanted near (thinMember b [] 8),f') ∧ Good f' := by
  have eight : (Slice.len THIN).val = 8 := by unfold THIN; decide +kernel
  obtain ⟨o,f1,run,good1,points⟩ := thin_run reads small f good (Slice.len THIN) (alloc.vec.Vec.new Std.U8)
  have empty : raw (alloc.vec.Vec.new Std.U8).val = [] := by simp [raw]
  rw [eight,empty] at points
  unfold thin_suits thin_member
  simp only [run,bind_ok,pair]
  cases o with
  | none =>
    have : thinly wanted near (thinMember b [] 8) = true := by
      rcases points with no | ⟨title,at_,is2,large⟩
      · rw [no]; rfl
      · rw [is2]
        unfold thinly
        simp only [Option.all_some]
        cases k : near title with
        | none => rfl
        | some c => exact member_far wanted (fit title c k) large
    rw [this]
    exact ⟨f1,rfl,good1⟩
  | some t =>
    obtain ⟨title,at_,is2,names⟩ := points
    obtain ⟨s,cut,sv⟩ := slice_run t.names t.start t.end names.order names.inside
    have sname : raw s.val = title := by rw [sv]; exact names.is_
    obtain ⟨o,f2,open_,good2,near_⟩ := beside f1 s good1
    rw [is2]
    unfold thinly
    simp only [Option.all_some,cut,bind_ok,open_,pair]
    rw [sname] at near_
    cases o with
    | none => simp only at near_; rw [near_]; exact ⟨f2,rfl,good2⟩
    | some g =>
      obtain ⟨c,Good',isc,reads',good',small'⟩ := near_
      obtain ⟨g',mrun⟩ := member_suits_run wanted m is_ reads' small' g good' t.origin
      rw [isc,Option.all_some,← names.origin]
      dsimp only
      by_cases z : t.origin = 0#usize
      · rw [ite_eq_left z] at mrun ⊢
        simp only [mrun,bind_ok,pair]
        exact ⟨f2,rfl,good2⟩
      · rw [ite_eq_right z] at mrun ⊢
        simp only [mrun,bind_ok,pair]
        exact ⟨f2,rfl,good2⟩

/-- **The verdict.** A file whose first bytes are at hand gets the verdict of the
reference. The names are those that the reference takes for the machine's format. -/
theorem judged (wanted : SystemLink.Machine) (files : String → Option ByteArray) (path : String) (m : Array Std.U8 4#usize)
    (is_ : raw m.val = bytes wanted) (format alias_ : Slice Std.U8) (names : ∀ w, named format alias_ w = fits wanted w)
    (first : Array Std.U8 20#usize) (start : raw first.val = (b.extract 0 20).data.toList)
    (reads : Reads inst b Good) (beside : Beside inst Good (neighbour files path)) (small : b.size ≤ Std.Usize.max)
    (all_small : ∀ p c, files p = some c → c.size ≤ Std.Usize.max) (f : L) (good : Good f) :
    ∃ f', suits inst m format alias_ first f = ok (verdict wanted files path b,f') ∧ Good f' := by
  obtain ⟨s,cut,front⟩ := front_run first 8#usize (by decide)
  obtain ⟨s4,cut4,front4⟩ := front_run first 4#usize (by decide)
  have front : raw s.val = (raw first.val).take 8 := front
  have front4 : raw s4.val = (raw first.val).take 4 := front4
  have thin : raw THIN.val = "!<thin>\n".toUTF8.data.toList := by unfold THIN; decide +kernel
  have arch : raw ARCHIVE.val = "!<arch>\n".toUTF8.data.toList := by unfold ARCHIVE; decide +kernel
  have elf : raw ELF.val = [0x7f,69,76,70] := by unfold ELF; decide +kernel
  have long : ¬ (raw first.val).length < 20 := by simp [raw]
  unfold suits verdict judge
  simp only [← start,cut,cut4,bind_ok,same_run,front,front4,thin,arch,elf,long,ite_false]
  cases t : (raw first.val).take 8 == "!<thin>\n".toUTF8.data.toList with
  | true =>
    simp only [ite_true]
    obtain ⟨f',run,good'⟩ := thin_suits_run wanted m is_ reads small beside (fun title c h => by
      unfold neighbour at h
      cases k : String.fromUTF8? ⟨title.toArray⟩ with
      | none => rw [k] at h; cases h
      | some n => rw [k] at h; exact all_small _ _ h) f good
    refine ⟨f',?_,good'⟩
    rw [run]
    congr 2
    unfold thinly
    cases thinMember b [] 8 with
    | none => rfl
    | some x =>
      simp only [Option.all_some]
      unfold neighbour
      cases String.fromUTF8? ⟨x.1.toArray⟩ with
      | none => rfl
      | some n => rfl
  | false =>
  simp only [Bool.false_eq_true,ite_false]
  cases a : (raw first.val).take 8 == "!<arch>\n".toUTF8.data.toList with
  | true =>
    obtain ⟨f',run,good'⟩ := archive_run wanted m is_ reads small f good
    simp only [ite_true,run]
    exact ⟨f',rfl,good'⟩
  | false =>
  simp only [Bool.false_eq_true,ite_false]
  cases e : (raw first.val).take 4 == [0x7f,69,76,70] with
  | true =>
    simp only [ite_true,object_run wanted m is_,bind_ok]
    exact ⟨f,rfl,good⟩
  | false =>
  simp only [Bool.false_eq_true,ite_false,zero_run,bind_ok]
  cases (raw first.val).contains 0 with
  | true => simp only [ite_true,Bool.true_or]; exact ⟨f,rfl,good⟩
  | false =>
    obtain ⟨v,f',run,good',whole⟩ := reads.text f good
    have same : named format alias_ = fits wanted := funext names
    have same_text : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
    simp only [Bool.false_eq_true,ite_false,run,bind_ok,pair,formats_exact,Bool.false_or,same,← whole,same_text]
    exact ⟨f',rfl,good'⟩

/-- The one name of the format on x86-64. -/
theorem names_x86 (w : List UInt8) : fits .x86 w = (w == "elf64-x86-64".toUTF8.data.toList) := by
  rw [Bool.eq_iff_iff,beq_iff_eq]
  constructor
  · intro h
    unfold LinkReference.ScriptSource.fits at h
    cases is_ : String.fromUTF8? ⟨w.toArray⟩ with
    | none => rw [is_] at h; cases h
    | some n =>
      rw [is_,Option.any_some] at h
      unfold LinkReference.ScriptSource.fitsName at h
      have back : n.toUTF8 = ⟨w.toArray⟩ := by
        unfold String.fromUTF8? at is_
        split at is_
        · cases is_; rfl
        · cases is_
      have w_ : w = n.toUTF8.data.toList := by rw [back]
      rw [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨pre,key⟩ := h
      have key : LinkReference.ScriptSource.target n = some 62 := key
      unfold LinkReference.ScriptSource.target at key
      split at key <;> first | (cases key; done) | (exact w_) | (exact absurd pre (by decide +kernel))
  · rintro rfl
    decide +kernel

theorem bytes_x86 : bytes .x86 = [2,1,62,0] := by decide +kernel

/-- What the search does with what it finds at a path. -/
theorem takes_table (inst : Library L) (m : Array Std.U8 4#usize) (format alias_ : Slice Std.U8) :
    bald_library_target.takes inst m format alias_ .Nothing = ok (false,.Nothing) ∧
      bald_library_target.takes inst m format alias_ .Unread = ok (true,.Unread) ∧
      ∀ first f yes g, suits inst m format alias_ first f = ok (yes,g) →
        bald_library_target.takes inst m format alias_ (.File first f) = ok (yes,.File first g) :=
  ⟨rfl,rfl,fun first f yes g run => by simp only [bald_library_target.takes,run,bind_ok,uncurry]⟩

#print axioms takes_table
#print axioms judged
#print axioms names_x86
end LibraryJudge
