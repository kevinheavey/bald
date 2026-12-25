import LibraryReference
import LinkReferenceScriptSource

/-! Where Bald looks for a relative name in a library script: next to the script, then for the name as it is, then in
each directory of the search. The directory of the script is the reference's. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_selection IteratorStream
open LibrarySearch (first)
open LibraryReference (Bytes)
set_option linter.unusedSimpArgs false
open LinkReference.ScriptSource (besides)
namespace ScriptPlaces

/-! ## The order -/

variable {N H D T I J F : Type}

private theorem unroll (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (ScriptPlace N H D) (Option T)) (i : I) (f : F) :
    find_from_here_loop into lookup i f = (do
      let r ← find_from_here_loop.body into lookup i f
      match r with
      | cont x => find_from_here_loop into lookup x.1 x.2
      | done r => ok r) := by
  unfold find_from_here_loop
  rw [loop.eq_def]
  refine congrArg (find_from_here_loop.body into lookup i f >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- The name as it is, and then below each directory. This is all that an INCLUDE has. -/
theorem here_in_order (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (ScriptPlace N H D) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : Reads into.iteratorInst.next i ds) (here : H) (f : F) :
    find_from_here into lookup here dirs f = first lookup f (.Here here :: ds.map .Below) := by
  have rest (f : F) : find_from_here_loop into lookup i f = first lookup f (ds.map .Below) := by
    clear start
    induction reads generalizing f with
    | @nil i j stop =>
      rw [unroll]
      simp only [find_from_here_loop.body,stop,uncurry,bind_ok,bind_tc_ok,List.map_nil,first]
    | @cons i j d ds step rest ih =>
      rw [unroll]
      simp only [find_from_here_loop.body,step,uncurry,bind_ok,bind_tc_ok,List.map_cons,first,Std.bind_assoc] at ih ⊢
      refine congrArg (lookup.call_mut f (.Below d) >>= ·) (funext fun (o,g) => ?_)
      cases o with
      | none => simp only [uncurry,bind_ok,bind_tc_ok]; exact ih g
      | some t => simp only [uncurry,bind_ok,bind_tc_ok]
  unfold find_from_here
  simp only [first]
  refine congrArg (lookup.call_mut f (.Here here) >>= ·) (funext fun (o,h) => ?_)
  cases o with
  | some t => rfl
  | none => simp only [start,bind_ok,bind_tc_ok]; exact rest h

/-- The places, in order. -/
def places (near : N) (here : H) (ds : List D) : List (ScriptPlace N H D) := .Near near :: .Here here :: ds.map .Below

/-- The result is the first one of a place. The lookup may keep any state. -/
theorem places_in_order (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (ScriptPlace N H D) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : Reads into.iteratorInst.next i ds) (near : N) (here : H) (f : F) :
    find_script_input into lookup near here dirs f = first lookup f (places near here ds) := by
  unfold find_script_input
  rw [places,first]
  refine congrArg (lookup.call_mut f (.Near near) >>= ·) (funext fun (o,g) => ?_)
  cases o with
  | some t => rfl
  | none => exact here_in_order into lookup dirs i ds start reads here g

/-! ## The directory of a script -/

/-- The bytes before the last one that has not the property. -/
def cut (p : Std.U8 → Bool) (bs : List Std.U8) : List Std.U8 := (bs.reverse.dropWhile p).reverse

private theorem cut_le (p : Std.U8 → Bool) (bs : List Std.U8) : (cut p bs).length ≤ bs.length := by
  have := (List.dropWhile_sublist p (l := bs.reverse)).length_le
  simpa [cut] using this

private theorem cut_prefix (p : Std.U8 → Bool) (bs : List Std.U8) : cut p bs <+: bs := by
  have := List.dropWhile_suffix p (l := bs.reverse)
  simpa [cut] using List.reverse_prefix.mpr this

private theorem cut_last (p : Std.U8 → Bool) (bs : List Std.U8) (b : Std.U8) :
    cut p (bs ++ [b]) = if p b then cut p bs else bs ++ [b] := by
  unfold cut
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons]
  split <;> simp

/-- A loop that walks back while the byte before has the property. -/
private theorem walk (script : Slice Std.U8) (p : Std.U8 → Bool) (step : Std.Usize → Result (ControlFlow Std.Usize Std.Usize))
    (zero : ∀ e : Std.Usize, e.val = 0 → step e = ok (done e))
    (more : ∀ e : Std.Usize, ∀ (pos : 0 < e.val) (h : e.val ≤ script.val.length), ∃ i : Std.Usize, i.val = e.val - 1 ∧
      step e = if p (script.val[e.val-1]'(by omega)) then ok (cont i) else ok (done e))
    (e : Std.Usize) (h : e.val ≤ script.val.length) :
    ∃ n : Std.Usize, loop step e = ok n ∧ n.val ≤ e.val ∧ n.val = (cut p (script.val.take e.val)).length := by
  induction z : e.val generalizing e with
  | zero => exact ⟨e,by rw [loop.eq_def,zero e z]; simp only [Std.bind_ok],by omega,by simp [cut,z]⟩
  | succ k ih =>
    obtain ⟨i,iv,one⟩ := more e (by omega) h
    have last : script.val.take (k+1) = script.val.take k ++ [script.val[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have at_ : script.val[e.val-1]'(by omega) = script.val[k]'(by omega) := by congr 1; omega
    rw [last,cut_last,loop.eq_def,one,at_]
    split <;> simp only [Std.bind_ok]
    · obtain ⟨n,run,le,len⟩ := ih i (by omega) (by omega)
      exact ⟨n,run,by omega,len⟩
    · exact ⟨e,rfl,by omega,by simp; omega⟩

theorem directory_cut (script : Slice Std.U8) : ∃ n : Std.Usize, script_directory script = ok n ∧
    script.val.take n.val = cut (· = 47#u8) (cut (· ≠ 47#u8) script.val) := by
  have back (e : Std.Usize) (pos : 0 < e.val) (h : e.val ≤ script.val.length) :
      ∃ i : Std.Usize, i.val = e.val - 1 ∧ e - 1#usize = ok i ∧ e.wrapping_sub 1#usize = i ∧ Slice.index_usize script i = ok (script.val[e.val-1]'(by omega)) := by
    obtain ⟨i,run,iv⟩ := Straight.result (Usize.sub_spec (x := e) (y := 1#usize) (by scalar_tac))
    refine ⟨i,by scalar_tac,run,?_,?_⟩
    · -- Without overflow checks, the same number.
      have iv : i.val = e.val - 1 := by scalar_tac
      have same (one : Std.Usize) (o : one.val = 1) : (e.wrapping_sub one).val = i.val := by
        have small := e.hBounds
        have := UScalar.wrapping_sub_val_eq e one
        rw [o] at this
        refine this.trans ?_
        have big : UScalar.size .Usize = 2 ^ UScalarTy.Usize.numBits := UScalar.size_def _
        rw [show e.val + (UScalar.size .Usize - 1) = (e.val - 1) + UScalar.size .Usize by omega,Nat.add_mod_right,iv]
        exact Nat.mod_eq_of_lt (by omega)
      exact UScalar.eq_of_val_eq (same _ rfl)
    have iv : i.val = e.val - 1 := by scalar_tac
    obtain ⟨b,read,bv⟩ := Straight.result (Slice.index_usize_spec script i (by scalar_tac))
    rw [read,bv]
    simp [iv]
  obtain ⟨m,first_,le,len⟩ := walk script (· ≠ 47#u8) (script_directory_loop0.body script)
    (fun e z => by simp [script_directory_loop0.body,z])
    (fun e pos h => by
      obtain ⟨i,iv,run,wrap,read⟩ := back e pos h
      refine ⟨i,iv,?_⟩
      have : e > 0#usize := by scalar_tac
      simp only [script_directory_loop0.body,this,run,wrap,read,lift,bind_ok,bind_tc_ok,ite_true,decide_eq_true_eq,bne_iff_ne])
    script.len (by simp)
  obtain ⟨n,second_,le',len'⟩ := walk script (· = 47#u8) (script_directory_loop1.body script)
    (fun e z => by simp [script_directory_loop1.body,z])
    (fun e pos h => by
      obtain ⟨i,iv,run,wrap,read⟩ := back e pos h
      refine ⟨i,iv,?_⟩
      have : e > 0#usize := by scalar_tac
      simp only [script_directory_loop1.body,this,run,wrap,read,lift,bind_ok,bind_tc_ok,ite_true,decide_eq_true_eq,bne_iff_ne])
    m (by simp at le; omega)
  refine ⟨n,?_,?_⟩
  · unfold script_directory script_directory_loop0 script_directory_loop1
    simp only [first_,second_,bind_ok,bind_tc_ok]
  · have all : script.val.take script.len.val = script.val := by simp
    rw [all] at len
    have one : script.val.take m.val = cut (· ≠ 47#u8) script.val := by
      rw [len]; exact (List.prefix_iff_eq_take.mp (cut_prefix _ _)).symm
    rw [one] at len'
    rw [len',← List.prefix_iff_eq_take.mp ((cut_prefix _ _).trans (cut_prefix _ _))]

/-! ## The same text -/

def bytes (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

theorem bytes_text (cs : List Char) : (String.ofList cs).toByteArray.data.toList = bytes cs := by
  simp [String.toByteArray_ofList,List.utf8Encode,bytes]

/-- A slash is a byte of no other character. -/
theorem slash_byte {c : Char} (m : 47 ∈ String.utf8EncodeChar c) : c = '/' := by
  apply Char.toNat_inj.mp
  change c.toNat = 47
  by_cases small : c.toNat ≤ 127
  · have e : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
      have : c.val.toNat ≤ 127 := small
      simp only [String.utf8EncodeChar,this,ite_true]
      rfl
    rw [e,List.mem_singleton] at m
    have := congrArg UInt8.toNat m
    simp at this
    omega
  · exfalso
    have big : ¬ c.val.toNat ≤ 0x7f := small
    simp only [String.utf8EncodeChar,big,ite_false] at m
    have low : (47 : UInt8).toNat = 47 := rfl
    split at m
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m | m <;> · have := low.symm.trans (congrArg UInt8.toNat m); simp only [UInt8.toNat_ofNat'] at this; omega
    split at m <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    · rcases m with m | m | m <;> · have := low.symm.trans (congrArg UInt8.toNat m); simp only [UInt8.toNat_ofNat'] at this; omega
    · rcases m with m | m | m | m <;> · have := low.symm.trans (congrArg UInt8.toNat m); simp only [UInt8.toNat_ofNat'] at this; omega

private theorem drop_all {α : Type} {p : α → Bool} {xs : List α} (h : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.dropWhile_cons,h x (by simp),ite_eq_left rfl]; exact ih fun y m => h y (by simp [m])

private theorem drop_slash (cs : List Char) (q : UInt8 → Bool) (r : Char → Bool)
    (yes : ∀ c, r c = true → ∀ b ∈ String.utf8EncodeChar c, q b = true)
    (no : ∀ c, r c = false → ∃ bs b, String.utf8EncodeChar c = bs ++ [b] ∧ q b = false) :
    (bytes cs).reverse.dropWhile q = (bytes (cs.reverse.dropWhile r).reverse).reverse := by
  induction k : cs.length generalizing cs with
  | zero => rw [List.length_eq_zero_iff.mp k]; rfl
  | succ k ih =>
    obtain ⟨ds,c,rfl⟩ : ∃ ds c, cs = ds ++ [c] := by
      have : cs ≠ [] := by rintro rfl; simp at k
      exact ⟨cs.dropLast,cs.getLast this,(List.dropLast_append_getLast this).symm⟩
    have split_ : bytes (ds ++ [c]) = bytes ds ++ String.utf8EncodeChar c := by simp [bytes]
    rw [split_,List.reverse_append,List.reverse_append,List.reverse_singleton,List.singleton_append,List.dropWhile_cons]
    cases e : r c with
    | true =>
      rw [List.dropWhile_append,drop_all (fun b m => yes c e b (List.mem_reverse.mp m))]
      simpa using ih ds (by simpa using k)
    | false =>
      obtain ⟨bs,b,shape,out⟩ := no c e
      have : bytes ds ++ (bs ++ [b]) = bytes (ds ++ [c]) := by rw [split_,shape]
      simp [shape,out,← this]

/-- **The directory next to a script.** Bald finds the directory that the reference names. -/
theorem directory_exact {script : Slice Std.U8} {p : String} (text : Bytes script p) : ∃ n : Std.Usize,
    script_directory script = ok n ∧
      if script.val.take n.val = [] then besides p = "." else
        (script.val.take n.val).map (·.val.toUInt8) = (besides p).toByteArray.data.toList := by
  obtain ⟨n,run,taken⟩ := directory_cut script
  refine ⟨n,run,?_⟩
  obtain ⟨cs,rfl⟩ : ∃ cs, p = String.ofList cs := ⟨p.toList,by simp⟩
  unfold Bytes at text
  rw [bytes_text] at text
  have single : String.utf8EncodeChar '/' = [47] := by decide +kernel
  have byte (b : Std.U8) : (b.val.toUInt8 = 47) ↔ b = 47#u8 := by
    constructor
    · intro h
      have := congrArg UInt8.toNat h
      have : b.val = 47 := by simp at this; scalar_tac
      scalar_tac
    · rintro rfl; rfl
  have last (c : Char) (h : c ≠ '/') : ∃ bs b, String.utf8EncodeChar c = bs ++ [b] ∧ decide (b = 47) = false := by
    have some_ : String.utf8EncodeChar c ≠ [] := by
      have pos := Char.utf8Size_pos c
      have := String.length_utf8EncodeChar c
      intro e
      rw [e,List.length_nil] at this
      omega
    refine ⟨_,_,(List.dropLast_append_getLast some_).symm,?_⟩
    rw [decide_eq_false_iff_not]
    exact fun e => h (slash_byte (e ▸ List.getLast_mem some_))
  have map_cut (q : UInt8 → Bool) (r : Std.U8 → Bool) (same : ∀ b, r b = q b.val.toUInt8) (bs : List Std.U8) :
      (cut r bs).map (·.val.toUInt8) = ((bs.map (·.val.toUInt8)).reverse.dropWhile q).reverse := by
    have : r = q ∘ fun b => b.val.toUInt8 := funext same
    subst this
    rw [cut,List.map_reverse,← List.dropWhile_map,List.map_reverse]
  have dir : (script.val.take n.val).map (·.val.toUInt8) =
      bytes ((cs.reverse.dropWhile (· != '/')).dropWhile (· == '/')).reverse := by
    rw [taken,map_cut (fun b => decide (b = 47)) _ (fun b => by simp [byte]),
      map_cut (fun b => decide (b ≠ 47)) _ (fun b => by simp [byte]),text,
      drop_slash cs _ (· != '/')
        (fun c h b m => by
          simp only [bne_iff_ne] at h
          simp only [ne_eq,decide_not,Bool.not_eq_true',decide_eq_false_iff_not]
          rintro rfl; exact h (slash_byte m))
        (fun c h => by
          have : c = '/' := by simpa using h
          subst this; exact ⟨[],47,single,by simp⟩),
      List.reverse_reverse,
      drop_slash _ _ (· == '/')
        (fun c h b m => by
          have : c = '/' := by simpa using h
          subst this; rw [single] at m; simpa using m)
        (fun c h => last c (by simpa using h)),
      List.reverse_reverse,List.reverse_reverse]
  have shape : besides (String.ofList cs) = match (cs.reverse.dropWhile (· != '/')).dropWhile (· == '/') with
      | [] => "." | ds => String.ofList ds.reverse := by
    unfold besides
    rw [String.toList_ofList]
    generalize (cs.reverse.dropWhile (· != '/')).dropWhile (· == '/') = x
    cases x <;> rfl
  rw [shape]
  cases e : (cs.reverse.dropWhile (· != '/')).dropWhile (· == '/') with
  | nil =>
    rw [e] at dir
    have : script.val.take n.val = [] := by simpa [bytes] using dir
    rw [ite_eq_left this]
  | cons d ds =>
    rw [e] at dir
    have : script.val.take n.val ≠ [] := by
      intro z
      rw [z] at dir
      have := congrArg List.length dir
      have pos := Char.utf8Size_pos d
      simp [bytes,String.length_utf8EncodeChar] at this
      omega
    rw [ite_eq_right this,dir,bytes_text]

#print axioms here_in_order
#print axioms places_in_order
#print axioms directory_exact
end ScriptPlaces
