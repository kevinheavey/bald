import LibrarySearch
import LinkReferenceSearch

/-! The library that Bald finds is the one that the reference finds. -/
open Aeneas Aeneas.Std Result
open LinkReference.ScriptSource CoreLink LibrarySearch
namespace LibraryReference

variable {m : Type → Type} [Disk m] [LawfulMonad m]

/-- Where a library can lie, in the order of the reference. -/
def candidates (dirs files : List String) : List String :=
  dirs.flatMap fun d => files.map fun f => (System.FilePath.mk d / System.FilePath.mk f).toString

/-- The first of them that exists. -/
def firstOf (yes : String → Bool) (paths : List String) (reason : String) : m String :=
  match paths.find? yes with
  | some p => pure p
  | none => Disk.fail reason

omit [LawfulMonad m] in
private theorem loop [LawfulMonad m] {yes : String → Bool} (files : List String) (dirs : List String)
    (step : String → m (ForInStep (Option String × Unit)))
    (one : ∀ d, step d = match (candidates [d] files).find? yes with
      | some p => pure (.done (some p,()))
      | none => pure (.yield (none,()))) :
    (forIn dirs (none,()) fun d _ => step d : m (Option String × Unit)) =
      pure ((candidates dirs files).find? yes,()) := by
  induction dirs with
  | nil => rfl
  | cons d dirs ih =>
    have split : candidates (d::dirs) files = candidates [d] files ++ candidates dirs files := by simp [candidates]
    rw [List.forIn_cons,one,split,List.find?_append]
    cases (candidates [d] files).find? yes <;> simp [ih]

/-- What the reference does for a name without a colon. -/
theorem library_eq (yes : String → Bool) {suits : String → m Bool} (h : ∀ p, usable suits p = pure (yes p)) (dirs : List String)
    (n : String) (plain : n.dropPrefix? ":" = none) (static : Bool) :
    library (m := m) suits dirs n static = firstOf yes
      (candidates dirs (if static then [s!"lib{n}.a"] else [s!"lib{n}.so",s!"lib{n}.a"])) s!"cannot find -l{n}" := by
  have archives := loop (m := m) (yes := yes) [s!"lib{n}.a"] dirs (fun d =>
    if yes (System.FilePath.mk d / s!"lib{n}.a").toString then
      pure (.done (some (System.FilePath.mk d / s!"lib{n}.a").toString,())) else pure (.yield (none,()))) (by
        intro d
        simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
          List.find?_cons,List.find?_nil]
        split <;> simp_all)
  cases static
  · simp only [library,plain,h]
    simp only [ToString.toString,Bool.false_eq_true,↓reduceIte,pure_bind,List.forIn_cons,List.forIn_nil] at archives ⊢
    rw [loop (yes := yes) ["lib" ++ n ++ ".so","lib" ++ n ++ ".a"] dirs _ (fun d => ?_)]
    · simp only [pure_bind,firstOf]
      cases found : (candidates dirs ["lib" ++ n ++ ".so","lib" ++ n ++ ".a"]).find? yes with
      | some p => rfl
      | none =>
        have none_ : (candidates dirs ["lib" ++ n ++ ".a"]).find? yes = none := by
          simp only [List.find?_eq_none,candidates,List.mem_flatMap,List.mem_map] at found ⊢
          rintro x ⟨d,md,f,mf,rfl⟩
          exact found _ ⟨d,md,f,by simp at mf; simp [mf],rfl⟩
        simp only [archives,pure_bind,none_]
    · simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
        List.find?_cons,List.find?_nil]
      cases yes (System.FilePath.mk d / System.FilePath.mk ("lib" ++ n ++ ".so")).toString <;>
        cases yes (System.FilePath.mk d / System.FilePath.mk ("lib" ++ n ++ ".a")).toString <;> simp
  · simp only [library,plain,h]
    simp only [ToString.toString,↓reduceIte,pure_bind] at archives ⊢
    simp only [archives,pure_bind,firstOf]
    cases (candidates dirs _).find? yes <;> rfl

/-- If that is not a shared library, then a search for archives alone finds the same file. -/
theorem archive_first {yes : String → Bool} {so a p : String} {dirs : List String}
    (h : (candidates dirs [so,a]).find? yes = some p) (archive : p ∉ candidates dirs [so]) :
    (candidates dirs [a]).find? yes = some p := by
  induction dirs with
  | nil => cases h
  | cons d dirs ih =>
    have split (files) : candidates (d::dirs) files = candidates [d] files ++ candidates dirs files := by
      simp [candidates]
    rw [split] at h archive ⊢
    simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
      List.cons_append,List.nil_append,List.find?_cons,List.mem_cons,not_or] at h ih archive ⊢
    cases e : yes (System.FilePath.mk d / System.FilePath.mk so).toString <;> simp only [e] at h
    · cases f : yes (System.FilePath.mk d / System.FilePath.mk a).toString <;> simp only [f] at h ⊢
      · exact ih h archive.2
      · exact h
    · cases h; exact (archive.1 rfl).elim

/-- What it does for `-l:FILE`. -/
theorem locate_eq (yes : String → Bool) {suits : String → m Bool} (h : ∀ p, usable suits p = pure (yes p)) (dirs : List String)
    (file : String) (some_ : file.isEmpty = false) (nul : file.contains '\x00' = false)
    (relative : (System.FilePath.mk file).isAbsolute = false) :
    locate (m := m) suits dirs file true = firstOf yes (candidates dirs [file]) s!"missing linker input {file}" := by
  simp only [locate,some_,nul,relative,h]
  simp only [ToString.toString,Bool.or_false,Bool.false_eq_true,↓reduceIte,pure_bind]
  rw [loop (yes := yes) [file] dirs _ (fun d => ?_)]
  · simp only [pure_bind,firstOf]
    cases (candidates dirs _).find? yes <;> rfl
  · simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
      List.find?_cons,List.find?_nil]
    cases yes (System.FilePath.mk d / System.FilePath.mk file).toString <;> simp

/-- The bytes of a text. -/
def Bytes (x : Std.Str) (w : String) : Prop := x.val.map (·.val.toUInt8) = w.toByteArray.data.toList

/-- A colon is the first byte only of a text that starts with one. -/
theorem colon {x : Std.Str} {n : String} (t : Bytes x n) {rest} (e : x.val = 58#u8 :: rest) :
    n.toList.head? = some ':' := by
  unfold Bytes at t
  rw [e] at t
  obtain ⟨cs,rfl⟩ : ∃ cs, n = String.ofList cs := ⟨n.toList,by simp⟩
  cases cs with
  | nil => simp at t
  | cons c cs =>
    simp [String.toByteArray_ofList,List.utf8Encode,String.utf8EncodeChar] at t ⊢
    have lead (a b : Nat) (big : 128 ≤ b) (small : a + b < 256) : (58 : UInt8) ≠ UInt8.ofNat a + UInt8.ofNat b := by
      intro same
      have := congrArg UInt8.toNat same
      simp [UInt8.toNat_add] at this
      omega
    apply Char.toNat_inj.mp
    split at t
    · have same := congrArg UInt8.toNat (List.cons.inj t).1
      simp at same
      change c.toNat = 58
      omega
    · split at t
      · exact absurd (List.cons.inj t).1 (lead _ 192 (by omega) (by omega))
      · split at t
        · exact absurd (List.cons.inj t).1 (lead _ 224 (by omega) (by omega))
        · exact absurd (List.cons.inj t).1 (lead _ 240 (by omega) (by omega))

/-- The caller's lookup reports a file exactly if it is there. It may keep any state. -/
def Honest {D T F : Type} (lookup : core.ops.function.FnMut F (D × Std.Str) (Option T)) (dir : D → String)
    (yes : String → Bool) (found : String → T) : Prop :=
  ∀ f d file w, Bytes file w → ∃ g, lookup.call_mut f (d,file) =
    ok (let p := (System.FilePath.mk (dir d) / System.FilePath.mk w).toString
      if yes p then some (found p) else none,g)

private theorem first_eq {D T F : Type} {lookup : core.ops.function.FnMut F (D × Std.Str) (Option T)} {dir : D → String}
    {yes : String → Bool} {found : String → T} (honest : Honest lookup dir yes found) {names : List Std.Str}
    {files : List String} (same : List.Forall₂ Bytes names files) (ds : List D) (f : F) :
    first lookup f (places ds names) = ok (((candidates (ds.map dir) files).find? yes).map found) := by
  have one (d : D) (rest : List (D × Std.Str)) (more : List String)
      (tail : ∀ f, first lookup f rest = ok ((more.find? yes).map found)) (f : F) :
      first lookup f (names.map (d,·) ++ rest) = ok (((candidates [dir d] files ++ more).find? yes).map found) := by
    induction same generalizing f with
    | nil => simpa [candidates] using tail f
    | @cons a w names files h _ ih =>
      obtain ⟨g,e⟩ := honest f d a w h
      simp only [List.map_cons,List.cons_append,first,e,Std.bind_ok]
      simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.cons_append,
        List.find?_cons] at ih ⊢
      cases yes (System.FilePath.mk (dir d) / System.FilePath.mk w).toString
      · simpa using ih g
      · simp
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    have := one d (places ds names) (candidates (ds.map dir) files) ih f
    simpa [places,candidates] using this

private theorem library_bytes {suffix lib file : Std.Str} {s n : String} (h : Library suffix lib file) (a : Bytes suffix s)
    (b : Bytes lib n) : Bytes file ("lib" ++ n ++ s) := by
  unfold Library at h
  unfold Bytes at *
  have c : (toStr "lib").val.map (·.val.toUInt8) = "lib".toByteArray.data.toList := by decide +kernel
  simp [h,a,b,c]

/-- **Bald and the reference take the first file of the same list**, whatever is on disk. Both lookups accept the
same files. A name with a colon gives the whole name of a file in one of the
directories. The reference refuses an empty one, and Bald looks for the directory. -/
theorem same_library {D T F I J : Type} (copy : core.marker.Copy D)
    (into : core.iter.traits.collect.IntoIterator J D I)
    (lookup : core.ops.function.FnMut F (D × Std.Str) (Option T)) (dirs : J) (i : I) (ds : List D)
    (start : into.into_iter dirs = ok i) (reads : IteratorStream.Reads into.iteratorInst.next i ds)
    (lib : Std.Str) (n : String) (text : Bytes lib n) (static : Bool) (f : F)
    (valid : lib.utf8.IsValidUTF8) (room : 6 + lib.val.length ≤ Usize.max)
    (dir : D → String) (yes : String → Bool) (found : String → T) (honest : Honest lookup dir yes found)
    {suits : String → m Bool} (present : ∀ p, usable suits p = pure (yes p))
    (named : ∀ r, n.dropPrefix? ":" = some r → r.copy.isEmpty = false ∧ r.copy.contains '\x00' = false ∧
      (System.FilePath.mk r.copy).isAbsolute = false) :
    ∃ paths reason, bald_input_selection.find copy into lookup dirs lib static f = ok ((paths.find? yes).map found) ∧
      library (m := m) suits (ds.map dir) n static = firstOf yes paths reason := by
  obtain ⟨names,shape,run⟩ := find_in_order copy into lookup dirs i ds start reads lib static f valid room
  cases cut : n.dropPrefix? ":" with
  | none =>
    have plain : Names.Plain lib static names := by
      unfold Names at shape
      split at shape
      · rename_i b rest e
        split at shape
        · rename_i c
          subst c
          have head := colon text e
          have no := String.startsWith_string_eq_false_iff.mp (by rw [← String.startsWith_toSlice,← String.Slice.dropPrefix?_eq_none_iff,String.dropPrefix?_toSlice]; exact cut)
          refine absurd ?_ no
          cases h : n.toList with
          | nil => simp [h] at head
          | cons c cs =>
            simp only [h,List.head?_cons,Option.some.injEq] at head
            exact ⟨cs,by simp [head]⟩
        · exact shape
      · exact shape
    obtain ⟨archive,shared,a,s,rfl⟩ := plain
    have a := library_bytes a (s := ".a") (by unfold Bytes; decide +kernel) text
    have s := library_bytes s (s := ".so") (by unfold Bytes; decide +kernel) text
    refine ⟨_,_,run.trans (first_eq honest (files := if static then [s!"lib{n}.a"] else [s!"lib{n}.so",s!"lib{n}.a"]) ?_ ds f),
      library_eq yes present _ n cut static⟩
    cases static
    · exact .cons s (.cons a .nil)
    · exact .cons a .nil
  | some r =>
    have whole := String.eq_append_of_dropPrefix?_string_eq_some cut
    have bytes := text
    unfold Bytes at bytes
    rw [whole] at bytes
    have e : ∃ rest, lib.val = 58#u8 :: rest ∧ rest.map (·.val.toUInt8) = r.copy.toByteArray.data.toList := by
      have c : ":".toByteArray.data.toList = [58] := by decide +kernel
      simp only [String.toByteArray_append,ByteArray.data_append,Array.toList_append,c] at bytes
      cases h : lib.val with
      | nil => simp [h] at bytes
      | cons b rest =>
        simp only [h,List.map_cons,List.cons_append,List.nil_append,List.cons.injEq] at bytes
        refine ⟨rest,?_,bytes.2⟩
        have same := congrArg UInt8.toNat bytes.1
        have : b.val = 58 := by simp at same; scalar_tac
        have : b = 58#u8 := by scalar_tac
        rw [this]
    obtain ⟨rest,e,tail⟩ := e
    unfold Names at shape
    simp only [e,↓reduceIte] at shape
    obtain ⟨file,same,rfl⟩ := shape
    obtain ⟨some_,nul,relative⟩ := named r cut
    have b : Bytes file r.copy := by
      unfold Bytes
      rw [same,tail]
    refine ⟨_,_,run.trans (first_eq honest (.cons b .nil) ds f),
      Eq.trans ?_ (locate_eq yes present _ r.copy some_ nul relative)⟩
    simp only [library,cut]
    rfl

#print axioms library_eq
#print axioms locate_eq
#print axioms same_library
#print axioms archive_first
end LibraryReference
