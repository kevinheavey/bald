import MachoSearchOrder

/-! The order of the search for `-lz -framework Cocoa` with the macOS 15 SDK, as far as it needs a few of the libraries. -/
open Aeneas Aeneas.Std Result bald_macho_dylib_plan
open MachoLink.Inputs (levels unseen sorts)
namespace MachoSearchExample
open MachoSearchOrder

/-- What Cocoa, AppKit and Foundation pass on. -/
def table : List (String × List String) :=
  [("Cocoa",["AppKit","CoreData","Foundation"]),("AppKit",["ApplicationServices","CoreData","Foundation","libobjc"]),("Foundation",["CoreFoundation","libobjc"])]

/-- How the stubs list them. AppKit names libobjc by an older name. -/
def listed : List (String × List String) :=
  [("Cocoa",["AppKit","CoreData","Foundation"]),("AppKit",["ApplicationServices","CoreData","Foundation","libobjc.old"]),("Foundation",["CoreFoundation","libobjc"])]

def names : List String := ["Cocoa","libz","AppKit","CoreData","Foundation","ApplicationServices","libobjc","CoreFoundation"]

theorem fits : ∀ s ∈ "libobjc.old" :: names, Fits s := by
  have small : ∀ s ∈ "libobjc.old" :: names, s.toByteArray.data.size ≤ 100 := by decide
  intro s h; have := small s h; unfold Fits; scalar_tac

def few (l : List String) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice String := Slice.from l h

def lists : std.collections.hash.map.HashMap Str (Slice String) :=
  ⟨[(str "Cocoa",few ["AppKit","CoreData","Foundation"]),(str "AppKit",few ["ApplicationServices","CoreData","Foundation","libobjc.old"]),(str "Foundation",few ["CoreFoundation","libobjc"])]⟩

def aliases : std.collections.hash.map.HashMap Str Str := ⟨[(str "libobjc.old",str "libobjc")]⟩

theorem get {V : Type} (m : std.collections.hash.map.HashMap Str V) (q : Str) : std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq m q =
    ok ((m.entries.find? fun e => decide (q = e.1)).map Prod.snd) :=
  std.collections.hash.map.HashMap.get.spec _ _ m q id (fun _ _ => rfl) (fun _ => rfl)

theorem apart {a b : String} (ha : a ∈ "libobjc.old" :: names) (hb : b ∈ "libobjc.old" :: names) (h : a ≠ b) : decide (str a = str b) = false := by
  simpa using (str_inj (fits a ha) (fits b hb)).not.mpr h

theorem alias_is {s : String} (h : s ∈ names) : ∃ a, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq aliases (str s) = ok a ∧ a.getD (str s) = str s := by
  refine ⟨_,get _ _,?_⟩
  simp only [aliases,List.find?,apart (List.mem_cons_of_mem _ h) List.mem_cons_self (fun e => by subst e; revert h; decide)]
  rfl

theorem knows : Knows lists aliases table (· ∈ names) where
  fits s h := fits s (List.mem_cons_of_mem _ h)
  lists l h := by
    have plain : ∀ s ∈ names, Fits s ∧ s ∈ names ∧ ∃ a, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq aliases (str s) = ok a ∧ a.getD (str s) = str s :=
      fun s h => ⟨fits s (List.mem_cons_of_mem _ h),h,alias_is h⟩
    have old : Fits "libobjc.old" ∧ "libobjc" ∈ names ∧ ∃ a, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq aliases (str "libobjc.old") = ok a ∧
        a.getD (str "libobjc.old") = str "libobjc" := ⟨fits _ (by decide),by decide,_,get _ _,by simp [aliases]⟩
    refine ⟨_,get _ _,?_⟩
    have at_ : ∀ k ∈ names, decide (str l = str k) = decide (l = k) := fun k hk => by
      by_cases e : l = k
      · subst e; simp
      · rw [apart (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ hk) e]; simp [e]
    simp only [lists,List.find?,at_ "Cocoa" (by decide),at_ "AppKit" (by decide),at_ "Foundation" (by decide)]
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [table,List.lookup,few,old,plain _ (show "AppKit" ∈ names by decide),plain _ (show "CoreData" ∈ names by decide),
      plain _ (show "Foundation" ∈ names by decide),plain _ (show "ApplicationServices" ∈ names by decide),plain _ (show "libobjc" ∈ names by decide),plain _ (show "CoreFoundation" ∈ names by decide)]

def start : List String := ["libz","Cocoa"]

/-- The names come level by level, and each once. -/
theorem searched : ∃ seen out, search.Search.order_loop0 lists aliases ⟨start.map str⟩ (alloc.vec.Vec.from (start.map str) (by simp [start]; scalar_tac)) (alloc.vec.Vec.new Str) = ok (seen,out) ∧
    out.val = ["AppKit","CoreData","Foundation","ApplicationServices","libobjc","CoreFoundation"].map str := by
  have inside : ∀ l ∈ start, l ∈ names := by decide
  obtain ⟨seen,out,run,are⟩ := order_is knows 10 ⟨start.map str⟩ (alloc.vec.Vec.from (start.map str) (by simp [start]; scalar_tac)) (alloc.vec.Vec.new Str) start [] start
    (fun s h => by
      simp only [List.mem_map,List.contains_iff_mem]
      constructor
      · rintro ⟨t,ht,e⟩; rwa [← (str_inj (fits t (List.mem_cons_of_mem _ (inside t ht))) (fits s (List.mem_cons_of_mem _ h))).mp e]
      · exact fun h => ⟨s,h,rfl⟩)
    (alloc.vec.Vec.from_val _ _) (by simp) inside (by decide) (by
      have : (left table start).length = 9 := by decide
      simp [this]; scalar_tac)
  refine ⟨seen,out,run,are.trans ?_⟩
  congr 1
  have order : ([("libz","Cocoa"),("AppKit","CoreData"),("AppKit","Foundation"),("CoreData","Foundation"),("ApplicationServices","libobjc"),
      ("ApplicationServices","CoreFoundation"),("libobjc","CoreFoundation")].map fun p => sorts p.1 p.2) = [false,true,true,true,true,true,false] := by decide
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at order
  simp [start,levels,unseen,table,List.lookup,List.mergeSort,List.MergeSort.Internal.splitInTwo,order]

def slice (l : List Std.Usize) (h : l.length ≤ Std.Usize.max := by scalar_tac) : Slice Std.Usize := Slice.from l h

/-- Five inputs are four libraries, since the last one is libz again. The search has Cocoa before libz, and nothing says when library 3 comes. -/
theorem turns : ∃ order, search.all 4#usize (slice [0#usize,1#usize,2#usize,3#usize,0#usize]) (slice [1#usize,4#usize,2#usize,0#usize]) = ok order ∧ order.val.map (·.val) = [1,0,2,3] := by
  obtain ⟨order,run,are⟩ := all_is 4#usize (slice [0#usize,1#usize,2#usize,3#usize,0#usize]) (slice [1#usize,4#usize,2#usize,0#usize]) (ls := [1#usize,0#usize,2#usize,0#usize])
    (by simp [slice]) (by simp) (by simp [slice]; scalar_tac)
  exact ⟨order,run,are.trans (by decide)⟩

#print axioms searched
#print axioms turns
end MachoSearchExample
