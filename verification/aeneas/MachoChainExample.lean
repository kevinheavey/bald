import MachoChainLinks
import MachoChainPatchRows
import MachoChainRelink
import MachoChainReplace
import MachoChainRead
import MachoChainRuns

/-! Chained words, records of imports and a page, for which the assumptions of the theorems about them hold. -/
open Aeneas Aeneas.Std Result
open bald_macho_chain_encoding hiding pack
open bald_macho_chain_encoding.imports
open MachoLink.Tables.Chain (Slot Import encode chain firstStart importFields)
open MachoChainWords MachoChainImports RunSteps MachoChainRuns
namespace MachoChainExample
set_option linter.unusedSimpArgs false

/-! ## Words -/

/-- The first record, with the addend 8 in the word. -/
theorem bind_word : Agrees (bald_macho_chain_encoding.pack (.Bind 0#u32 8#i64) 2#u64) (encode false (slot (.Bind 0#u32 8#i64) none) 2) :=
  plain (.Bind 0#u32 8#i64) 2#u64 (by decide) ⟨by decide,by decide⟩
#print axioms bind_word

def signed : Auth := ⟨2#u8,7#u16,true⟩

/-- A signed pointer in the image. -/
theorem signed_word : Agrees (pack_arm64e (.Rebase 16384#u64) (some signed) 2#u64) (encode true (slot (.Rebase 16384#u64) (some signed)) 2) :=
  arm64e (.Rebase 16384#u64) (some signed) 2#u64 (by decide) trivial
#print axioms signed_word

/-- A signed pointer has no room for an addend. -/
theorem moved : inline_bind_addend_fits true (some signed) 8#i64 = ok false := by
  rw [kept true (some signed) 8#i64 nofun]; rfl
#print axioms moved

/-! ## Records -/

def import_ : Import := ⟨.library 0,"_a",5,true⟩

theorem read_row : ∃ l row, importFields (kind .Addend) 1 import_ = .ok l ∧ read_import .Addend 769#u64 5#u64 = ok row ∧ Says row import_ ∧ row.name_offset.val = 1 := by
  obtain ⟨row,run,right,place⟩ := read .Addend 1 import_ (l := [(4,769),(4,5)]) (by decide +kernel) 769#u64 5#u64 (by decide)
  exact ⟨[(4,769),(4,5)],row,by decide +kernel,run,right,place⟩
#print axioms read_row

/-- The import isn't weak after the patch. -/
theorem strong_row : ∃ y, set_weak .Addend 769#u32 false = ok y ∧ importFields (kind .Addend) 1 { import_ with optional := false } = .ok [(4,y.val),(4,5)] := by
  obtain ⟨y,run,is⟩ := strength .Addend 1 import_ (n := 4) (v := 769) (l := [(4,5)]) (by decide +kernel) 769#u32 (by decide) false
  exact ⟨y,run,by simpa using is⟩
#print axioms strong_row

/-! ## A page -/

def words : Slice (Std.U64 × Std.U64) := .from [(0#u64,9223372036854775808#u64),(8#u64,16384#u64)] (by simp; scalar_tac)
def first : Slot := ⟨true,0,0,0,none⟩
def second : Slot := ⟨false,16384,0,0,none⟩
theorem words_val : words.val = [(0#u64,9223372036854775808#u64),(8#u64,16384#u64)] := by simp [words]
theorem loose : Loose false words.val [first,second] := by
  rw [words_val]
  exact .cons (by decide +kernel) (.cons (by decide +kernel) .nil)

theorem linked_word {s : Slot} {w o d : Std.U64} (made : encode false s 0 = .ok w.val) (one : o.val % 4 = 0) (two : d.val % 4 = 0) (near : d.val < 4096) :
    ∃ r, relink.link w o d false = ok (.Ok r) := by
  have is (x : Std.U64) (h : x.val % 4 = 0) : core.num.U64.is_multiple_of x 4#u64 = ok true := by simp [core.num.U64.is_multiple_of,UScalar.is_multiple_of,h]
  obtain ⟨n,h1,v⟩ := Straight.result (Std.U64.div_spec (x := d) (y := 4#u64) (by decide))
  replace v : n.val = d.val/4 := v
  have small : n.val < 2^12 := by omega
  obtain ⟨r,join,_⟩ := linked false s w n made (by simpa using small)
  refine ⟨r,?_⟩
  unfold relink.link
  simp only [Bool.false_eq_true,ite_false,bind_ok,is o one,is d two,ite_true,h1,stride,ite_eq_left (show n.val < 2^12 from small),join]

/-- **The page is linked**: the first word leads to the second. -/
theorem page : ∃ out, relink.link_page words false 4096#u64 = ok (.Ok 0#u16,out) ∧
    chain ⟨6,false,4,0⟩ 4096 [(0,first),(8,second)] = .ok (writes out.val) := by
  have run : ∃ out, relink.link_page words false 4096#u64 = ok (.Ok 0#u16,out) := by
    obtain ⟨a,la⟩ := linked_word (s := first) (w := 9223372036854775808#u64) (o := 0#u64) (d := 8#u64) (by decide +kernel) (by decide) (by decide) (by decide)
    obtain ⟨b,lb⟩ := linked_word (s := second) (w := 16384#u64) (o := 8#u64) (d := 0#u64) (by decide +kernel) (by decide) (by decide) (by decide)
    let v : Slice (Std.U64 × Std.U64) := .from [(0#u64,a),(8#u64,16384#u64)] (by simp; scalar_tac)
    let w : Slice (Std.U64 × Std.U64) := .from [(0#u64,a),(8#u64,b)] (by simp; scalar_tac)
    have two (s : Slice (Std.U64 × Std.U64)) (h : s.val.length = 2) : Slice.len s = 2#usize := UScalar.eq_of_val_eq (by simp [h])
    have lw := two words (by simp [words_val])
    have lv := two v (by simp [v])
    obtain ⟨one,h1,h1',v1⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
    obtain rfl : one = 1#usize := UScalar.eq_of_val_eq (by rw [v1]; rfl)
    obtain ⟨last,h2,h2',v2⟩ := Straight.plusSize 1#usize 1#usize (by scalar_tac)
    obtain rfl : last = 2#usize := UScalar.eq_of_val_eq (by rw [v2]; rfl)
    obtain ⟨n1,e1,r1⟩ := LoopRounds.number 0#usize 2#usize (by decide)
    obtain rfl : n1 = 1#usize := UScalar.eq_of_val_eq (by rw [e1]; rfl)
    obtain ⟨n2,e2,r2⟩ := LoopRounds.number 1#usize 2#usize (by decide)
    obtain rfl : n2 = 2#usize := UScalar.eq_of_val_eq (by rw [e2]; rfl)
    have r3 := LoopRounds.noNumber 2#usize 2#usize (by decide)
    obtain ⟨x,s1,s1',v3⟩ := Straight.minus64 4096#u64 8#u64 (by decide)
    obtain rfl : x = 4088#u64 := UScalar.eq_of_val_eq (by rw [v3]; rfl)
    obtain ⟨x,s2,s2',v4⟩ := Straight.plus64 0#u64 8#u64 (by scalar_tac)
    obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v4]; rfl)
    obtain ⟨x,s3,s3',v5⟩ := Straight.minus64 8#u64 0#u64 (by decide)
    obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v5]; rfl)
    have da : relink.distance 0#u64 (some 8#u64) 4096#u64 = ok (.Ok 8#u64) := by simp [relink.distance,s1,s1',s2,s2',s3,s3',lift]
    have db : relink.distance 8#u64 none 4096#u64 = ok (.Ok 0#u64) := by simp [relink.distance,s1,s1',lift]
    have i0 : Slice.index_usize words 0#usize = ok (0#u64,9223372036854775808#u64) := by simp [Slice.index_usize,words_val]
    have i1 : Slice.index_usize words 1#usize = ok (8#u64,16384#u64) := by simp [Slice.index_usize,words_val]
    have j1 : Slice.index_usize v 1#usize = ok (8#u64,16384#u64) := by simp [Slice.index_usize,v]
    have k0 : Slice.index_usize w 0#usize = ok (0#u64,a) := by simp [Slice.index_usize,w]
    have m0 : Slice.index_mut_usize words 0#usize = ok ((0#u64,9223372036854775808#u64),words.set 0#usize) := by simp [Slice.index_mut_usize,i0]
    have m1 : Slice.index_mut_usize v 1#usize = ok ((8#u64,16384#u64),v.set 1#usize) := by simp [Slice.index_mut_usize,j1]
    have p0 : words.set 0#usize (0#u64,a) = v := (Slice.eq_iff _ _).mpr (by simp [words_val,v])
    have p1 : v.set 1#usize (8#u64,b) = w := (Slice.eq_iff _ _).mpr (by simp [v,w])
    have some_ : core.slice.Slice.is_empty w = ok false := by simp [core.slice.Slice.is_empty,w,Slice.length]
    refine ⟨w,?_⟩
    unfold relink.link_page relink.link_page_loop
    rw [lw,LoopRounds.more (y := (⟨1#usize,2#usize⟩,v)) (by
        simp only [relink.link_page_loop.body,r1,bind_ok,uncurry_apply_pair,i0,h1,h1',lift,lw]
        rw [ite_eq_left (by decide)]
        simp only [bind_ok,i1,uncurry_apply_pair,da,core.result.Result.Insts.CoreOpsTry.branch,la,m0,p0]),
      LoopRounds.more (y := (⟨2#usize,2#usize⟩,w)) (by
        simp only [relink.link_page_loop.body,r2,bind_ok,uncurry_apply_pair,j1,h2,h2',lift,lv]
        rw [ite_eq_right (by decide)]
        simp only [bind_ok,uncurry_apply_pair,db,core.result.Result.Insts.CoreOpsTry.branch,lb,m1,p1]),
      LoopRounds.last (y := (.Ok 0#u16,w)) (by
        simp only [relink.link_page_loop.body,r3,bind_ok,uncurry_apply_pair,some_,Bool.false_eq_true,ite_false,k0,lift]
        rfl)]
  obtain ⟨out,run⟩ := run
  have is := (link_page (f := ⟨6,false,4,0⟩) rfl rfl (by decide) loose run).1
  rw [words_val] at is
  exact ⟨out,run,is⟩
#print axioms page

/-! ## A table -/

def image : MachoLink.Tables.Image := ⟨.arm64,0x100000000,[⟨"__DATA",0x100000000,0x4000,0,16,true,true,false⟩]⟩
def whole : ByteArray := ⟨#[0,0,0,0,0,0,16,128,8,0,0,0,0,0,0,0]⟩
def span : SegmentSpan := ⟨0#u64,16#u64,0#u64⟩
def spans : Slice SegmentSpan := .from [span] (by simp; scalar_tac)
def pages : Slice (alloc.vec.Vec Std.U16) := .from [.from [0#u16] (by simp; scalar_tac)] (by simp; scalar_tac)
def row : ImportRow := ⟨1#i64,false,1#u32,0#i64⟩
def rows : Slice ImportRow := .from [row] (by simp; scalar_tac)
def names : Slice Std.U8 := .from [0#u8,95#u8,97#u8,0#u8] (by simp; scalar_tac)
def import1 : Import := ⟨.library 0,"_a",0,false⟩
theorem rows_val : rows.val = [row] := by simp [rows]
theorem names_val : MachoOctets.octets names.val = [0,95,97,0] := by simp only [names,Slice.from_val]; rfl
theorem states (k : Nat) (h : k = 1 ∨ k = 3) : List.Forall₂ (fun row i => Says row i ∧ Holds k row.name_offset.val i) rows.val [import1] := by
  rw [rows_val]
  have good (r : CoreLink.Result (List (Nat × Nat))) (h : r.isOk = true) : ∃ l, r = .ok l := by cases r with
    | ok l => exact ⟨l,rfl⟩
    | error => cases h
  exact .cons ⟨⟨by decide,by decide,by decide⟩,good _ (by rcases h with rfl | rfl <;> decide +kernel)⟩ .nil

def starts : List UInt8 := MachoChainTable.starts 16384 6 [(0,[0])]
/-- The pointers: one to an import, and one into the image. -/
def wanted (called_ : String) : List MachoLink.Pointer := [⟨0x100000000,.bind (.library 0) called_ 0 false,none,0,.start⟩,⟨0x100000008,.rebase 0x100000008,none,0,.start⟩]

theorem words_read : MachoLink.Tables.Chain.readStarts whole (MachoLink.Tables.Chain.format image) 16384 0 [0] = .ok [(0,⟨true,0,0,0,none⟩),(8,⟨false,8,0,0,none⟩)] := by
  with_unfolding_all rfl

/-- The reader finds both pointers. -/
theorem reads {place : Nat} {called_ : String} {m names : List UInt8} (made : MachoChainWhole.importBytes 1 [(place,⟨.library 0,called_,0,false⟩)] = .ok m)
    (spelled_ : ∃ n, MachoLink.Tables.nameBytes called_ = .ok n ∧ MachoLink.Tables.Holds (MachoLink.Tables.file names) place (n ++ [0])) :
    MachoLink.Tables.readFixups image (MachoLink.Tables.file (MachoChainWhole.laid 1 1 starts m names)) whole = .ok (wanted called_) :=
  MachoChainRead.laid_reads (image := image) (k := 1) (l := [(0,[0])]) (pairs := [(place,⟨.library 0,called_,0,false⟩)])
    (ps := [(⟨"__DATA",0x100000000,0x4000,0,16,true,true,false⟩,wanted called_)])
    (.inl rfl) rfl (by decide) (by simp) (by simp [MachoChainRead.Fits])
    (.cons (.inr ⟨by decide,rfl,[(0,⟨true,0,0,0,none⟩),(8,⟨false,8,0,0,none⟩)],words_read,by
      simp [MachoLink.Tables.Chain.unplace,MachoLink.Tables.Chain.format,image,wanted,List.mapM_cons,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩) .nil) made
    (fun x m => by rw [List.mem_singleton] at m; subst m; exact spelled_)

theorem table_is : ∃ out, table.write_table 16384#u16 6#u16 spans pages rows names = ok (some out) ∧
    MachoOctets.octets out.val = MachoChainWhole.laid 1 1 starts [1,2,0,0] [0,95,97,0] := by
  obtain ⟨out,run⟩ := MachoChainRuns.table_run (size := 16384#u16) (f := 6#u16) (segs := spans) (ps := pages) (rows := rows) (names := names) (by simp [spans]) (by simp [pages]) (by simp [pages])
    (by simp [rows]) (by simp [rows,row]) (by simp [names])
  obtain ⟨g,m,made,least,is⟩ := MachoChainWhole.write_table (named := [import1]) (by simp [spans,pages]) (by simp [spans]) (by simp [pages]) (by simp [rows]) (states 3 (.inr rfl)) run
  have g1 : kind g = 1 := by
    have : kind g ≤ 1 := least .Plain ((states 1 (.inl rfl)).imp fun _ _ h => h.2)
    cases g <;> simp [kind] at this ⊢
  have shown : (spans.val.zip pages.val).map MachoChainTable.seen = [(0,[0])] := by simp only [spans,pages,Slice.from_val]; rfl
  have one : rows.val.length = 1 := by simp [rows]
  have pairs : MachoChainWhole.places rows.val [import1] = [(1,import1)] := by rw [rows_val]; rfl
  rw [g1,pairs,show MachoChainWhole.importBytes 1 [(1,import1)] = .ok [1,2,0,0] by decide +kernel] at made
  cases made
  exact ⟨out,run,by rw [is,g1,shown,one,names_val]; rfl⟩

theorem spelled (l : List UInt8) (r : List UInt8) (place : Nat) (h : l.length = place) : MachoLink.Tables.Holds (MachoLink.Tables.file (l++r)) place r := by
  have := (MachoLink.Tables.holds_append.mp (MachoLink.Tables.holds_file (l++r))).2
  rwa [Nat.zero_add,h] at this

/-- **The table is written, and the reader finds both pointers.** The import is `_a` of the first library. -/
theorem table : ∃ out, table.write_table 16384#u16 6#u16 spans pages rows names = ok (some out) ∧
    MachoLink.Tables.readFixups image (MachoLink.Tables.file (MachoOctets.octets out.val)) whole = .ok (wanted "_a") := by
  obtain ⟨out,run,is⟩ := table_is
  exact ⟨out,run,by rw [is]; exact reads (place := 1) (by decide +kernel) ⟨[95,97],by decide +kernel,spelled [0] [95,97,0] 1 rfl⟩⟩
#print axioms table

/-- `replace_imports` returns for one import. -/
theorem replace_runs {table1 names : Slice Std.U8} {at_ symbols : Std.Usize} {rows : Slice ImportRow} (one : rows.val.length = 1) (after : 24 ≤ at_.val) (more : at_.val ≤ symbols.val)
    (inside : symbols.val ≤ table1.val.length) (small : table1.val.length ≤ 200) (few : names.val.length ≤ 100) :
    ∃ out, table.replace_imports table1 at_ symbols .Plain rows names = ok (some out) := by
  suffices table.replace_imports table1 at_ symbols .Plain rows names ⦃ r => ∃ out, r = some out ⦄ by
    obtain ⟨r,run,out,rfl⟩ := Straight.result this
    exact ⟨out,run⟩
  have max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [core.num.U32.MAX,U32.rMax,UScalarTy.numBits,h])
  unfold table.replace_imports
  simp only [ImportFormat.width,ImportFormat.raw]
  step*

def row2 : ImportRow := ⟨1#i64,false,4#u32,0#i64⟩
def rows2 : Slice ImportRow := .from [row2] (by simp; scalar_tac)
def names2 : Slice Std.U8 := .from [95#u8,98#u8,0#u8] (by simp; scalar_tac)

/-- **A patch gives the table another import, and the reader finds it**: `_b`, whose name is behind the old ones. -/
theorem patched : ∃ table1 out, table.write_table 16384#u16 6#u16 spans pages rows names = ok (some table1) ∧
    table.replace_imports table1.deref 64#usize 68#usize .Plain rows2 names2 = ok (some out) ∧
    MachoLink.Tables.readFixups image (MachoLink.Tables.file (MachoOctets.octets out.val)) whole = .ok (wanted "_b") := by
  obtain ⟨table1,run,was⟩ := table_is
  have val2 : rows2.val = [row2] := by simp [rows2]
  have long : (MachoChainWhole.laid 1 1 starts [1,2,0,0] [0,95,97,0]).length = 72 := by decide +kernel
  have length : table1.deref.val.length = 72 := by
    have := congrArg List.length was
    rw [long] at this; simpa [MachoOctets.octets,alloc.vec.Vec.deref] using this
  replace was : MachoOctets.octets table1.deref.val = MachoChainWhole.laid 1 1 starts [1,2,0,0] [0,95,97,0] := by rw [← was]; simp [alloc.vec.Vec.deref]
  obtain ⟨out,run'⟩ := replace_runs (table1 := table1.deref) (names := names2) (at_ := 64#usize) (symbols := 68#usize) (rows := rows2) (by simp [val2]) (by decide) (by decide)
    (by rw [length]; decide) (by omega) (by simp [names2])
  obtain ⟨m,made,is⟩ := MachoChainWhole.replace_imports (named := [⟨.library 0,"_b",0,false⟩]) was (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp [val2])
    (by rw [val2]; exact .cons ⟨⟨by decide,by decide,by decide⟩,[(4,2049)],by decide +kernel⟩ .nil) run'
  refine ⟨table1,out,run,run',?_⟩
  have pairs : MachoChainWhole.places rows2.val [⟨.library 0,"_b",0,false⟩] = [(4,⟨.library 0,"_b",0,false⟩)] := by rw [val2]; rfl
  rw [pairs] at made
  rw [is,val2,show MachoOctets.octets names2.val = [95,98,0] by simp only [names2,Slice.from_val]; rfl]
  exact reads (place := 4) made ⟨[95,98],by decide +kernel,spelled [0,95,97,0] [95,98,0] 4 rfl⟩
#print axioms patched
end MachoChainExample
