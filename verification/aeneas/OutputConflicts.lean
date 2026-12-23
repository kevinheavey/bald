import ArgsNative
import Straight

/-! LLD's report of conflicting output options: a line for each conflict in its order, and one notice in place of
those past the error limit. -/
open Aeneas Aeneas.Std Result bald_args_native bald_args_native.elf_output
namespace OutputConflicts
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def notice : String := "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"

/-- Lines without a line feed at the end. -/
def joined : List String → String
  | [] => ""
  | first :: rest => rest.foldl (fun text line => text ++ "\n" ++ line) first

/-- Every conflict of the request, in LLD's order. -/
def listed (r : Requests) : List String :=
  [(r.shared && r.pie,"-shared and -pie may not be used together"),
   (!r.shared && r.filter,"-F may not be used without -shared"),
   (!r.shared && r.auxiliary,"-f may not be used without -shared"),
   (r.partial && r.shared,"-r and -shared may not be used together"),
   (r.partial && r.gdb_index,"-r and --gdb-index may not be used together"),
   (r.partial && r.folding,"-r and --icf may not be used together"),
   (r.partial && r.pie,"-r and -pie may not be used together"),
   (r.partial && (r.shared || r.export_dynamic),"-r and --export-dynamic may not be used together")].filterMap
    fun (active,line) => if active then some line else none

/-- A limit of zero is none. -/
def capped (limit : Nat) (lines : List String) : List String :=
  if limit ≠ 0 ∧ limit < lines.length then lines.take limit ++ [notice] else lines

private theorem joined_snoc (lines : List String) (line : String) :
    joined (lines ++ [line]) = (if lines = [] then "" else joined lines ++ "\n") ++ line := by
  cases lines with
  | nil => simp [joined]
  | cons first rest => simp [joined,List.foldl_append]

private theorem owned (s : String) (h) : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s h) = ok s := by
  have view : (toStr s h).utf8 = s.toByteArray := by
    apply ByteArray.ext
    rw [Str.utf8,toStr,Slice.from_val,ByteArray.toList_eq_data,List.map_map]
    exact Array.toList_inj.mp (by
      rw [List.toList_toArray]
      refine (List.map_congr_left (fun b _ => ?_)).trans (List.map_id _)
      exact UInt8.toNat_inj.mp ((UInt8.toNat_ofNat').trans (Nat.mod_eq_of_lt b.toBitVec.isLt)))
  have valid : (toStr s h).utf8.IsValidUTF8 := view ▸ s.isValidUTF8
  obtain ⟨t,run,is⟩ := Straight.result (Str.Insts.AllocBorrowToOwnedString.to_owned.spec _ valid)
  rw [run,String.toByteArray_inj.mp (is.trans view)]

private theorem write (text s : String) (h) : alloc.string.String.push_str text (toStr s h) = ok (text ++ s) := by
  simp only [alloc.string.String.push_str,owned,bind_ok]

private theorem limit_line : LIMIT = toStr notice := by
  unfold LIMIT
  rw [toStrChunks_eq]
  rfl

private structure Held (limit : Std.Usize) (lines : List String) (r : Report) : Prop where
  limit_ : r.limit = limit
  count : r.count.val = (capped limit.val lines).length
  text : r.text = joined (capped limit.val lines)

private theorem added (limit : Std.Usize) (lines : List String) (k : Nat) (few : lines.length ≤ k) (small : k ≤ 8) (r : Report) (held : Held limit lines r) (active : Bool) (s : String) (h) :
    ∃ r', Report.add r active (toStr s h) = ok r' ∧ Held limit (lines ++ if active then [s] else []) r' ∧
      (lines ++ if active then [s] else []).length ≤ k + 1 := by
  suffices ∃ r', Report.add r active (toStr s h) = ok r' ∧ Held limit (lines ++ if active then [s] else []) r' from
    this.imp fun _ is => ⟨is.1,is.2,by cases active <;> simp <;> omega⟩
  obtain ⟨text,count,l⟩ := r
  obtain ⟨rfl,cv,tv⟩ := held
  simp only at cv tv
  cases active with
  | false =>
    refine ⟨⟨text,count,l⟩,by simp only [Report.add,Bool.false_eq_true,ite_false],?_⟩
    simp only [Bool.false_eq_true,ite_false,List.append_nil]
    exact ⟨rfl,cv,tv⟩
  | true =>
    simp only [ite_true]
    have cl : (capped l.val lines).length ≤ 9 := by
      unfold capped
      split
      · simp only [List.length_append,List.length_take,List.length_singleton]; omega
      · omega
    obtain ⟨next,add,addw,nv⟩ := Straight.plusSize count 1#usize (by
      have : 10 ≤ Std.Usize.max := by scalar_tac
      simpa using (by omega : count.val + 1 ≤ Std.Usize.max))
    have nv : next.val = count.val + 1 := by simpa using nv
    have zero : l = 0#usize ↔ l.val = 0 := ⟨fun h => by subst h; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have first : count = 0#usize ↔ count.val = 0 := ⟨fun h => by subst h; rfl,fun h => UScalar.eq_of_val_eq h⟩
    by_cases over : l.val ≠ 0 ∧ l.val < lines.length
    · have full : (capped l.val lines).length = l.val + 1 := by rw [capped,ite_eq_left over]; simp; omega
      refine ⟨⟨text,count,l⟩,?_,rfl,?_,?_⟩
      · have a : l ≠ 0#usize := fun h => over.1 (zero.mp h)
        have b : count > l := by change l.val < count.val; omega
        simp only [Report.add,ite_true,bne_iff_ne,ne_eq,a,not_false_eq_true,b]
      all_goals
        have same : capped l.val (lines ++ [s]) = capped l.val lines := by
          rw [capped,capped,ite_eq_left over,ite_eq_left ⟨over.1,by simp; omega⟩,List.take_append_of_le_length (by omega)]
        simp only [same,cv,tv]
    · have plain : capped l.val lines = lines := by rw [capped,ite_eq_right over]
      rw [plain] at cv tv
      have not_past : l.val = 0 ∨ ¬ l.val < count.val := by omega
      have break_ : (if count != 0#usize then alloc.string.String.push text '\n' else ok text) = ok (if lines = [] then "" else joined lines ++ "\n") := by
        have : count.val = 0 ↔ lines = [] := by rw [cv,List.length_eq_zero_iff]
        by_cases e : lines = []
        · have : count = 0#usize := first.mpr (this.mpr e)
          subst e
          simp [this,tv,joined]
        · have : count ≠ 0#usize := fun h => e (this.mp (first.mp h))
          simp only [bne_iff_ne,ne_eq,this,not_false_eq_true,ite_true,alloc.string.String.push,e,ite_false,tv]
          rfl
      by_cases last : l.val ≠ 0 ∧ l.val = lines.length
      · have a : l ≠ 0#usize := fun h => last.1 (zero.mp h)
        have b : ¬ count > l := by change ¬ l.val < count.val; omega
        have c : next > l := by change l.val < next.val; omega
        refine ⟨⟨(if lines = [] then "" else joined lines ++ "\n") ++ notice,next,l⟩,?_,rfl,?_,?_⟩
        · simp only [Report.add,ite_true,bne_iff_ne,ne_eq,a,not_false_eq_true,b,ite_false,break_,bind_ok,add,addw,lift,c,limit_line,write] at break_ ⊢
          simp only [break_,bind_ok]
        all_goals
          have now : capped l.val (lines ++ [s]) = lines ++ [notice] := by
            rw [capped,ite_eq_left ⟨last.1,by simp; omega⟩,List.take_append_of_le_length (by omega),last.2,List.take_length]
          simp only [now,joined_snoc,List.length_append,List.length_singleton,nv,cv]
      · have now : capped l.val (lines ++ [s]) = lines ++ [s] := by rw [capped,ite_eq_right (by simp; omega)]
        refine ⟨⟨(if lines = [] then "" else joined lines ++ "\n") ++ s,next,l⟩,?_,rfl,by simp only [now,List.length_append,List.length_singleton,nv,cv],
          by simp only [now,joined_snoc]⟩
        by_cases a : l = 0#usize
        · simp only [Report.add,ite_true,bne_iff_ne,ne_eq,a,not_true_eq_false,ite_false,bind_ok,add,addw,lift,write] at break_ ⊢
          simp only [break_,bind_ok]
        · have b : ¬ count > l := by change ¬ l.val < count.val; have := mt zero.mpr a; omega
          have c : ¬ next > l := by change ¬ l.val < next.val; have := mt zero.mpr a; omega
          simp only [Report.add,ite_true,bne_iff_ne,ne_eq,a,not_false_eq_true,b,ite_false,bind_ok,add,addw,lift,c,write] at break_ ⊢
          simp only [break_,bind_ok]

/-- The message for any combination of options and any limit. -/
theorem conflicts_exact (r : Requests) (limit : Std.Usize) : conflicts r limit = ok (joined (capped limit.val (listed r))) := by
  have start : Held limit [] ⟨"",0#usize,limit⟩ := ⟨rfl,by simp [capped],by simp [capped,joined]⟩
  have pick (a b c : Bool) : (if a then ok b else ok c) = ok (if a then b else c) := by cases a <;> rfl
  have fits {s : String} (h : s.toByteArray.size ≤ 4096) : s.toByteArray.size ≤ U32.max := h.trans (by rw [U32.max_eq]; decide)
  obtain ⟨r1,s1,h1,l1⟩ := added limit _ 0 (by simp) (by decide) _ start (if r.shared then r.pie else false) "-shared and -pie may not be used together" (fits (by decide +kernel))
  obtain ⟨r2,s2,h2,l2⟩ := added limit _ 1 l1 (by decide) _ h1 (if r.shared then false else r.filter) "-F may not be used without -shared" (fits (by decide +kernel))
  obtain ⟨r3,s3,h3,l3⟩ := added limit _ 2 l2 (by decide) _ h2 (if r.shared then false else r.auxiliary) "-f may not be used without -shared" (fits (by decide +kernel))
  obtain ⟨r4,s4,h4,l4⟩ := added limit _ 3 l3 (by decide) _ h3 (if r.partial then r.shared else false) "-r and -shared may not be used together" (fits (by decide +kernel))
  obtain ⟨r5,s5,h5,l5⟩ := added limit _ 4 l4 (by decide) _ h4 (if r.partial then r.gdb_index else false) "-r and --gdb-index may not be used together" (fits (by decide +kernel))
  obtain ⟨r6,s6,h6,l6⟩ := added limit _ 5 l5 (by decide) _ h5 (if r.partial then r.folding else false) "-r and --icf may not be used together" (fits (by decide +kernel))
  obtain ⟨r7,s7,h7,l7⟩ := added limit _ 6 l6 (by decide) _ h6 (if r.partial then r.pie else false) "-r and -pie may not be used together" (fits (by decide +kernel))
  obtain ⟨r8,s8,h8,-⟩ := added limit _ 7 l7 (by decide) _ h7 (if r.partial then (if r.shared then true else r.export_dynamic) else false)
    "-r and --export-dynamic may not be used together" (fits (by decide +kernel))
  have run : conflicts r limit = ok r8.text := by
    simp only [conflicts,alloc.string.String.new,bind_ok,pick,FILTER,AUXILIARY,s1,s2,s3,s4,s5,s6,s7,s8]
  rw [run,h8.text]
  have same (a b : Bool) : (if a then b else false) = (a && b) := by cases a <;> rfl
  have other (a b : Bool) : (if a then false else b) = (!a && b) := by cases a <;> rfl
  have either (a b : Bool) : (if a then true else b) = (a || b) := by cases a <;> rfl
  have one (a : Bool) (s : String) (rest : List (Bool × String)) :
      ((a,s) :: rest).filterMap (fun (active,line) => if active then some line else none) =
        (if a then [s] else []) ++ rest.filterMap (fun (active,line) => if active then some line else none) := by cases a <;> rfl
  simp only [listed,one,same,other,either,List.filterMap_nil,List.append_nil,List.nil_append,List.append_assoc]

/-- A link without any input reports only that. -/
theorem message_exact (missing : Bool) (r : Requests) (limit : Std.Usize) :
    message missing r limit = ok (if missing then "no input files" else joined (capped limit.val (listed r))) := by
  cases missing with
  | true =>
    simp only [message,ite_true]
    exact owned "no input files" _
  | false => simp only [message,Bool.false_eq_true,ite_false,conflicts_exact]

end OutputConflicts

open OutputConflicts
#print axioms conflicts_exact
#print axioms message_exact
