import MachoPageKept

/-! A segment of two pages, whose first page has two chains, for which the assumptions about page starts hold. -/
open Aeneas Aeneas.Std Result
open bald_macho_incr_chain_pages
open MachoPageChains
namespace ChainPagesExample

/-- Page 0 leads to words 2 and 3, which list the starts 16 and 4096. Page 1 has one chain, from 8 on. -/
def words : List Std.U8 := [2#u8,128#u8,8#u8,0#u8,16#u8,0#u8,0#u8,144#u8]
def bytes : Slice Std.U8 := .from words (by change 8 ≤ _; scalar_tac)
def segment : SegmentStarts where
  offset := 0#u64
  page_size := 16384#u64
  page_count := 2#usize
  starts := 0#usize
  arm64e := false
  «end» := 8#usize
  root := 0#usize
  shift := 14#u32

/-- **Both chains of the first page are found.** -/
theorem found : ∃ c xs, SegmentStarts.chains segment bytes 0#u64 = ok (.Ok c) ∧ steps.Yields c xs ∧ xs.map seen = [some 16,some 4096] := by
  obtain ⟨r,run,wrong,right⟩ := chains_exact segment bytes 0#u64 (by decide) (by decide) (by change 0 + 65536 ≤ _; scalar_tac)
  cases r with
  | Err e =>
    exact absurd (wrong.mp ⟨e,rfl⟩) (by decide +kernel)
  | Ok c =>
    obtain ⟨xs,gives,are⟩ := right c rfl
    exact ⟨c,xs,run,gives,are.trans (by decide +kernel)⟩

/-- The record of that segment: 22 bytes of fields, then the words. -/
def old : List Std.U8 := List.replicate 22 0#u8 ++ words
/-- The same with a third page. -/
def longer : List Std.U8 := (MachoPageRecord.wire 4 32 ++ (old.take 20).drop 4 ++ MachoPageRecord.wire 2 3 ++ [32771,8].flatMap (MachoPageRecord.wire 2) ++
  List.replicate 2 255#u8 ++ old.drop 26) ++ MachoPageRecord.pad 32

theorem grew : MachoPageGrow.Longer old 2 3 longer := by
  refine ⟨[32771,8],rfl,by decide,?_,by decide,rfl⟩
  intro i h
  match i, h with
  | 0, _ => decide
  | 1, _ => decide

/-- **The chains of the first page stay**, and the new page has none. -/
theorem kept : paged ([1#u8] ++ longer ++ []) 23 33 0 = [some 16,some 4096] ∧ paged ([1#u8] ++ longer ++ []) 23 33 2 = [] := by
  have pages := MachoPageKept.pages_kept (a := []) (b := [7#u8]) (a' := [1#u8]) (b' := []) (by decide) (by decide) grew
  exact ⟨(pages.1 0 (by decide) (by decide)).trans (by decide +kernel),pages.2 2 (by decide) (by decide)⟩

#print axioms found
#print axioms kept
end ChainPagesExample
