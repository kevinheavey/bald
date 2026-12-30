import MachoWordsRead
import RustLines
import SliceScan

/-! The folder of an SDK: which roots count, and the version in the name. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_macho_words
open RustText SliceScan bald_args_macho
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

theorem enc_inj {a b : List Char} (h : enc a = enc b) : a = b := by
  have := congrArg String.toList (bytes_inj h)
  simpa using this

/-- The parts of a path. -/
theorem split_enc : ∀ cs : List Char, (enc cs).splitOn 47#u8 = (cs.splitOn '/').map enc
  | [] => by rw [enc_nil]; simp [List.splitOn,enc_nil]
  | c::cs => by
    have step := split_enc cs
    simp only [List.splitOn] at step ⊢
    rw [enc_cons,List.splitOnP_cons_eq_ite_modifyHead]
    have over : ∀ (bs xs : List Std.U8), (∀ b ∈ bs, b ≠ 47#u8) → List.splitOnP (· == 47#u8) (bs ++ xs) = List.modifyHead (bs ++ ·) (List.splitOnP (· == 47#u8) xs) := by
      intro bs xs
      induction bs with
      | nil =>
        intro _
        rw [List.nil_append]
        generalize List.splitOnP (· == 47#u8) xs = z
        cases z <;> simp
      | cons b bs go =>
        intro h
        rw [List.cons_append,List.splitOnP_cons_eq_ite_modifyHead,ite_eq_right (by simpa using h b (by simp)),go fun x m => h x (List.mem_cons_of_mem _ m)]
        cases List.splitOnP (· == 47#u8) xs <;> simp
    have move : List.modifyHead (enc [c] ++ ·) ((List.splitOnP (· == '/') cs).map enc) = (List.modifyHead (List.cons c) (List.splitOnP (· == '/') cs)).map enc := by
      cases List.splitOnP (· == '/') cs with
      | nil => rfl
      | cons x xs => simp only [List.map_cons,List.modifyHead_cons]; rw [enc_cons c x]
    by_cases s : c = '/'
    · subst s
      rw [show enc ['/'] = [47#u8] by decide +kernel,List.singleton_append,List.splitOnP_cons_eq_ite_modifyHead,step]
      simp [enc_nil]
    · rw [ite_eq_right (by simpa using s),over _ _ ?_,step,move]
      rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,_,all⟩
      · rw [e]; intro x m
        rw [List.mem_singleton] at m; subst m
        rintro rfl
        exact s (Char.ext (UInt32.toNat_inj.mp v.symm))
      · intro x m; rintro rfl
        have := all _ m; revert this; decide

theorem file_ok (w : String) : std.path.Path.file_name (bytes w) = ok ((MachoLink.Options.lastPart w).map enc) := by
  have dot : enc ['.'] = [46#u8] := by decide +kernel
  have dots : enc ['.','.'] = [46#u8,46#u8] := by decide +kernel
  have empty (x : List Char) : (enc x).isEmpty = x.isEmpty := by rw [Bool.eq_iff_iff,List.isEmpty_iff,List.isEmpty_iff,enc_empty]
  have one (x : List Char) : (enc x == [46#u8]) = (x == ['.']) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← dot]; exact ⟨enc_inj,fun e => by rw [e]⟩
  have two (x : List Char) : (enc x != [46#u8,46#u8]) = (x != ['.','.']) := by
    rw [bne,bne]; congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← dots]; exact ⟨enc_inj,fun e => by rw [e]⟩
  have skip : ∀ xs : List (List Char), (xs.map enc).dropWhile (fun x => x.isEmpty || x == [46#u8]) = (xs.dropWhile fun p => p.isEmpty || p == ['.']).map enc := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs step =>
      rw [List.map_cons,List.dropWhile_cons,List.dropWhile_cons,empty,one]
      split
      · exact step
      · rfl
  simp only [std.path.Path.file_name,MachoLink.Options.lastPart]
  rw [← enc_toList,split_enc,← List.map_reverse,skip,List.head?_map]
  congr 1
  cases (List.dropWhile (fun p => p.isEmpty || p == ['.']) (w.toList.splitOn '/').reverse).head? with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.filter,two]
    split <;> rfl

theorem valid_ok (cs : List Char) (h : (enc cs).length ≤ Std.Usize.max) : std.ffi.os_str.OsStr.to_str (enc cs) = ok (some (.from (enc cs) h)) := by
  have t : Text (.from (enc cs) h) (String.ofList cs) := text_iff.mpr (Slice.from_val _ _)
  unfold std.ffi.os_str.OsStr.to_str
  rw [dite_eq_left h]
  have valid : (Str.utf8 (.from (enc cs) h)).validateUTF8 = true := by
    unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from at t
    split at t
    · rename_i x e
      simp only [String.fromUTF8?] at e
      split at e
      · rename_i v; exact ByteArray.validateUTF8_eq_true_iff.mpr v
      · cases e
    · simp at t
  rw [valid]; rfl

/-- A name without its ending. -/
theorem strip_ok {a : Str} {w q : String} (t : a.val = bytes w) (small_ : ∀ c ∈ q.toList, c.toNat < 128) (h) :
    ∃ r, core.str.Str.strip_suffix core.str.pattern.PatternStr a (toStr q h) = ok r ∧ r.map (·.val) = (MachoLink.Options.before q w).map bytes := by
  refine ⟨_,rfl,?_⟩
  have lit : Slice.val (toStr q h) = enc q.toList := (toStr_bytes _ _).trans (enc_toList q).symm
  have t : a.val = enc w.toList := t.trans (enc_toList w).symm
  have one : (enc q.toList).isSuffixOf (enc w.toList) = q.toList.isSuffixOf w.toList := by
    rw [Bool.eq_iff_iff,List.isSuffixOf_iff_suffix,List.isSuffixOf_iff_suffix]; exact suffix_enc small_
  have found : (core.str.pattern.PatternStr.literals (toStr q h)).find? (fun x => x.isSuffixOf a.val) = if q.toList.isSuffixOf w.toList then some (enc q.toList) else none := by
    show ([Slice.val (toStr q h)] : List (List Std.U8)).find? _ = _
    rw [List.find?_cons,List.find?_nil,lit,t,one]
    split <;> simp_all
  rw [found,MachoLink.Options.before]
  split
  · rename_i s
    obtain ⟨pre,s⟩ := List.isSuffixOf_iff_suffix.mp s
    simp only [Option.map_some,Option.some.injEq]
    rw [Str.takeBytes,Slice.from_val,t,← s,enc_append,List.length_append,List.length_append,Nat.add_sub_cancel,Nat.add_sub_cancel,List.take_left,List.take_left]
    rfl
  · rfl

theorem alpha : Tests Char.isAlpha (fun b => (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)) false where
  low c b l v := by
    have v : b.val = c.val.toNat := v
    simp only [Char.isAlpha,Char.isUpper,Char.isLower,ge_iff_le,UInt32.le_iff_toNat_le,v]
    rfl
  char c h := by
    have h : 128 ≤ c.val.toNat := h
    simp only [Char.isAlpha,Char.isUpper,Char.isLower,ge_iff_le,UInt32.le_iff_toNat_le]
    rw [Bool.eq_false_iff]
    intro k
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at k
    have a : ('Z'.val.toNat = 90) := by decide
    have b : ('z'.val.toNat = 122) := by decide
    omega
  byte b h := by simp; omega

theorem sdk_small : ∀ c ∈ ".sdk".toList, c.toNat < 128 := by
  rw [show ".sdk" = String.ofList ['.','s','d','k'] by decide +kernel,String.toList_ofList]
  intro c m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> decide

theorem internal_small : ∀ c ∈ ".Internal".toList, c.toNat < 128 := by
  rw [show ".Internal" = String.ofList ['.','I','n','t','e','r','n','a','l'] by decide +kernel,String.toList_ofList]
  intro c m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem nothing_ok {s : Slice Std.U8} (h : s.val = []) {r} (run : bald_args_macho_numbers.parse_deployment_version s = ok r) : ∃ e, r = .Err e := by
  have first : bald_args_macho_numbers.packed s false = ok (.Err .Empty) := by
    unfold bald_args_macho_numbers.packed bald_args_macho_numbers.packed_loop
    refine LoopRounds.last ?_
    have : (0#usize : Std.Usize) = Slice.len s := UScalar.eq_of_val_eq (by simp [Slice.len,h])
    simp only [bald_args_macho_numbers.packed_loop.body,← this,↓reduceIte,Bool.false_eq_true]
  obtain ⟨b,b1,b2⟩ := asBytes s
  have : b = s := Slice.ext _ _ b2
  subst this
  simp only [bald_args_macho_numbers.parse_deployment_version,b1,first,core.result.Result.map_err,bind_ok,bind_tc_ok] at run
  peel run with e _h
  exact ⟨e,(given run).symm⟩

theorem drop_ (text : Slice Std.U8) (m : Std.Usize) : (Slice.drop text m).val = text.val.drop m.val := by simp [Slice.drop]

theorem letter_at (text : Slice Std.U8) (i : Std.Usize) (h : i < Slice.len text) {j : Std.Usize} (_j1 : i + 1#usize = ok j) (_j2 : Std.Usize.wrapping_add i 1#usize = j) :
    sdk_from_root_loop.body text i = if (65 ≤ (text.val[i.val]'(by simpa [Slice.len] using h)).val && (text.val[i.val]'(by simpa [Slice.len] using h)).val ≤ 90) ||
      (97 ≤ (text.val[i.val]'(by simpa [Slice.len] using h)).val && (text.val[i.val]'(by simpa [Slice.len] using h)).val ≤ 122) then
      ok (ControlFlow.cont j) else ok (ControlFlow.done i) := by
  have k : i.val < text.val.length := by simpa [Slice.len] using h
  have at_ : Slice.index_usize text i = ok text.val[i.val] := by simp [Slice.index_usize,k]
  have b : core.str.Str.as_bytes text = ok text := rfl
  have l : core.str.Str.len text = ok (Slice.len text) := rfl
  unfold sdk_from_root_loop.body
  rw [l]
  simp only [bind_ok,bind_tc_ok,h,↓reduceIte]
  rw [b]
  simp only [bind_ok,bind_tc_ok]
  rw [at_]
  simp only [bind_ok,bind_tc_ok,core.num.U8.is_ascii_alphabetic,_j1,_j2,lift]

theorem sdk_ok {root : List Std.U8} {w : String} (e : root = bytes w) {n : Option Nat} (h : MachoLink.Options.sdkVersion w = .ok n) {r}
    (run : sdk_from_root root = ok r) : r.map (·.val) = n := by
  subst e
  unfold sdk_from_root at run
  simp only [file_ok,bind_ok,bind_tc_ok] at run
  unfold MachoLink.Options.sdkVersion at h
  cases l : MachoLink.Options.lastPart w with
  | none =>
    simp only [l,Option.map_none,Option.bind_none] at run h
    simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
    cases h; rw [← run]; rfl
  | some cs =>
    simp only [l,Option.map_some,Option.bind_some,core.option.Try.branch,bind_ok,bind_tc_ok] at run h
    by_cases room : (enc cs).length ≤ Std.Usize.max
    swap
    · exfalso
      simp [std.ffi.os_str.OsStr.to_str,room] at run
    simp only [valid_ok cs room,bind_ok,bind_tc_ok] at run
    obtain ⟨o,o1,o2⟩ := strip_ok (a := .from (enc cs) room) (w := String.ofList cs) (q := ".sdk") (Slice.from_val _ _) sdk_small (small (by decide +kernel))
    simp only [o1,bind_ok,bind_tc_ok] at run
    cases b : MachoLink.Options.before ".sdk" (String.ofList cs) with
    | none =>
      rw [b] at h o2
      cases o with
      | some => cases o2
      | none =>
        simp [core.option.FromResidual.from_residual] at run
        cases h; rw [← run]; rfl
    | some nm =>
      rw [b] at h o2
      cases o with
      | none => cases o2
      | some a =>
      have a1 : a.val = bytes nm := by simpa using o2
      obtain ⟨o',o3,o4⟩ := strip_ok (a := a) (w := nm) (q := ".Internal") a1 internal_small (small (by decide +kernel))
      simp only [o3,lift,bind_ok,bind_tc_ok] at run h
      have c1 : (core.option.Option.unwrap_or o' a).val = enc ((MachoLink.Options.before ".Internal" nm).getD nm).toList := by
        rw [enc_toList]
        cases b' : MachoLink.Options.before ".Internal" nm with
        | none => rw [b'] at o4; cases o' with | none => exact a1 | some => cases o4
        | some x => rw [b'] at o4; cases o' with | none => cases o4 | some y => simpa using o4
      generalize core.option.Option.unwrap_or o' a = text at run c1
      generalize ((MachoLink.Options.before ".Internal" nm).getD nm).toList = ks at h c1
      have len : (Slice.len text).val = text.val.length := by simp [Slice.len]
      have room := text.property
      obtain ⟨m,m1,_,m3,m4,m5⟩ := ahead (q := fun b => (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)) text.val (Slice.len text) (by omega) (body := sdk_from_root_loop.body text)
        (fun i h t => by
          obtain ⟨j,j1,j2,j3⟩ := adds i 1#usize (by scalar_tac)
          have j2 : Std.Usize.wrapping_add i 1#usize = j := j2
          exact ⟨j,(letter_at text i h j1 j2).trans (ite_eq_left t),j3⟩)
        (fun i h t => by
          obtain ⟨j,j1,j2,_⟩ := adds i 1#usize (by scalar_tac)
          exact (letter_at text i h j1 j2).trans (ite_eq_right (Bool.eq_false_iff.mp t)))
        (fun i h => by
          have h' : ¬ i < Slice.len text := h
          simp only [sdk_from_root_loop.body,core.str.Str.len,h',↓reduceIte,bind_ok,bind_tc_ok]) 0#usize (Nat.zero_le _)
      rw [len] at m4 m5
      have whole : part text.val (0#usize : Std.Usize).val text.val.length = enc ks := (part_full _ _).trans c1
      rw [whole,while_enc_low alpha] at m4
      rw [whole,skip_enc alpha,part_full] at m5
      have m4 : text.val.take m.val = enc (ks.takeWhile Char.isAlpha) := by rw [← m4]; simp [part]
      have loop_ : sdk_from_root_loop text 0#usize = ok m := m1
      simp only [loop_,bind_ok,bind_tc_ok] at run
      peel run with parts split_
      unfold core.str.Str.split_at at split_
      split at split_
      swap
      · simp at split_
      rw [← given split_] at run
      have p1 : Text (.from (text.val.take m.val) (by rw [List.length_take]; omega)) (String.ofList (ks.takeWhile Char.isAlpha)) := text_iff.mpr ((Slice.from_val _ _).trans m4)
      have v1 : Text (Slice.drop text m) (String.ofList (ks.dropWhile Char.isAlpha)) := text_iff.mpr (.trans (drop_ text m) m5)
      generalize (Slice.from (text.val.take m.val) _ : Slice Std.U8) = name_ at run p1
      generalize Slice.drop text m = rest_ at run v1
      peel run with mac ye
      peel run with yes yy
      have yes_ : yes = MachoLink.Options.sdkNames.contains (String.ofList (ks.takeWhile Char.isAlpha)) := by
        by_cases k : String.ofList (ks.takeWhile Char.isAlpha) ∈ MachoLink.Options.sdkNames
        · rw [List.contains_iff_mem.mpr k]
          simp only [MachoLink.Options.sdkNames,List.mem_cons,List.not_mem_nil,or_false] at k
          rcases k with k|k|k|k|k|k|k|k|k|k|k|k <;>
            (rw [k] at p1; have is := p1.lit (small (by decide +kernel)); subst is
             simp [LiteralText.toStr_inj,core.str.traits.PartialEqStr.eq] at ye yy; subst mac; simpa using yy.symm)
        · have no := p1.not k
          simp only [MachoLink.Options.sdkNames,Not,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at no
          simp [core.str.traits.PartialEqStr.eq,no] at ye yy
          subst mac
          simp at yy
          rw [yy]; symm
          rw [← Bool.not_eq_true,List.contains_iff_mem]; exact k
      rw [← yes_] at h
      cases yes with
      | false =>
        simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at h run
        cases h; rw [← given run]; rfl
      | true =>
        simp only [↓reduceIte,Bool.true_and] at h run
        peel run with p pe
        cases e : ks.dropWhile Char.isAlpha with
        | nil =>
          rw [e] at h v1
          obtain ⟨z,rfl⟩ := nothing_ok ((text_iff.mp v1).trans (by decide +kernel)) pe
          simp [core.result.Result.ok] at run
          cases h; rw [← run]; rfl
        | cons x xs =>
          rw [e] at h v1
          simp only [List.isEmpty_cons,Bool.not_false,↓reduceIte] at h
          obtain ⟨n',h1,h2⟩ := (by
            cases q : MachoLink.Read.readVersion (String.ofList (x::xs)) with
            | error => rw [q] at h; cases h
            | ok n' => rw [q] at h; cases h; exact ⟨n',rfl,rfl⟩ : ∃ n', MachoLink.Read.readVersion (String.ofList (x::xs)) = .ok n' ∧ some n' = n)
          obtain ⟨u,u1,u2⟩ := deployment v1 h1
          rw [u1] at pe
          cases given pe
          simp [core.result.Result.ok] at run
          rw [← run,← h2,← u2]; rfl
#print axioms sdk_ok

/-- Without the final slashes of a root, which make no difference to the files in it. -/
def shorter (root : String) : String := (root.dropEndWhile '/').toString

/-- Whether the last path is `/`. -/
def b_ (roots : List std.path.PathBuf) : Bool := match roots.getLast? with | none => false | some r => decide (r = (toStr "/").val)

theorem root_last (roots : List String) : b_ (roots.map bytes) = (roots.getLast? == some "/") := by
  unfold b_
  rw [List.getLast?_map]
  cases roots.getLast? with
  | none => rfl
  | some r =>
    simp only [Option.map_some]
    rw [toStr_bytes]
    by_cases e : r = "/"
    · subst e; simp
    · have : ¬ bytes r = bytes "/" := fun h => e (bytes_inj h)
      simp [e,this]

/-- What Bald does after the last word: the roots that count and the version of the SDK. Nothing else changes. -/
theorem roots_ok {macho : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (given_ : macho.syslibroot.val = o.roots.map bytes) (aimed : Aimed macho.platform o) (h : o.settle = .ok o') {m : MachoArgs (σ := σ)}
    (run : MachoArgs.finish_syslibroots macho = ok m) :
    ∃ (roots : List String) (p : MachoLink.Platform), m.syslibroot.val = roots.map bytes ∧ (m.platform.version.1.val,m.platform.version.2.1.val,m.platform.version.2.2.val) = (p.id,p.minimum,p.sdk) ∧
      o' = { o with platform := some p, roots := roots.map shorter } ∧
      m = { macho with syslibroot := m.syslibroot, platform := { macho.platform with version := m.platform.version } } := by
  unfold MachoLink.Options.settle at h
  cases a : o.arch with
  | none => rw [a] at h; cases h
  | some arch =>
  cases q : o.platform with
  | none => rw [a,q] at h; cases h
  | some p =>
  simp only [a,q] at h
  generalize r0 : (if (o.roots.getLast? == some "/") = true then [] else o.roots) = roots at h
  obtain ⟨sdk,s1,rfl⟩ : ∃ sdk, (match o.exact,roots with | false,root::_ => MachoLink.Options.sdkVersion root | _,_ => .ok none) = .ok sdk ∧
      o' = { o with platform := some { p with sdk := sdk.getD p.sdk }, roots := roots.map shorter } := by
    cases x : o.exact with
    | true =>
      simp only [x] at h
      obtain ⟨sdk,s1,h⟩ := reads h
      cases s1
      iterate 7 obtain ⟨_,h⟩ := needed h
      cases h
      exact ⟨none,rfl,by rw [← a,← x]; rfl⟩
    | false =>
      cases roots with
      | nil =>
        simp only [x] at h
        obtain ⟨sdk,s1,h⟩ := reads h
        cases s1
        iterate 7 obtain ⟨_,h⟩ := needed h
        cases h
        exact ⟨none,rfl,by rw [← a,← x]; rfl⟩
      | cons root more =>
        simp only [x] at h
        obtain ⟨sdk,s1,h⟩ := reads h
        iterate 7 obtain ⟨_,h⟩ := needed h
        cases h
        exact ⟨sdk,s1,by rw [← a,← x]; rfl⟩
  clear h
  obtain ⟨_,none_,aim⟩ := aimed
  rw [q] at aim
  obtain ⟨src,ver,mac⟩ := aim
  have last_ : b_ macho.syslibroot.val = (o.roots.getLast? == some "/") := by rw [given_]; exact root_last o.roots
  unfold MachoArgs.finish_syslibroots at run
  simp only [core.slice.Slice.last,bind_ok,bind_tc_ok] at run
  peel run with b be
  have b1 : b = b_ macho.syslibroot.val := by
    unfold b_
    simp only [alloc.vec.Vec.deref] at be
    cases g : macho.syslibroot.val.getLast? with
    | none => simp [g,core.option.Option.is_some_and] at be; simp [be]
    | some r =>
      simp [g,core.option.Option.is_some_and,MachoArgs.finish_syslibroots.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PathBufBool,
        MachoArgs.finish_syslibroots.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PathBufBool.call_once,std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref,
        std.path.Path.as_os_str,std.ffi.os_str.OsStr.Insts.CoreCmpPartialEqStr.eq] at be
      simp [be]
  subst b1
  rw [last_] at run
  peel run with v ve
  have v1 : v.val = roots.map bytes := by
    rw [← r0]
    split at ve
    · rename_i k; rw [ite_eq_left k]; simp [alloc.vec.Vec.clear] at ve; rw [← ve]; rfl
    · rename_i k; rw [ite_eq_right k,← given ve]; exact given_
  peel run with old olde
  have old1 : old = !o.exact := by
    rw [src] at olde
    cases x : o.exact <;> simp [x,PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,Discriminant.read_discriminant,PlatformSource.read_discriminant] at olde <;> simp [olde]
  subst old1
  simp only [none_,core.option.Option.is_none] at run
  simp only [Option.isNone_none,↓reduceIte] at run
  rcases ev : macho.platform.version with ⟨i,i1,i2⟩
  rw [ev] at ver
  cases x : o.exact with
  | true =>
    simp only [x,Bool.not_true,Bool.false_eq_true,↓reduceIte] at run s1
    cases s1
    rw [← given run]
    refine ⟨roots,p,v1,by rw [← ver]; simp only [ev],?_,?_⟩
    · rw [← a]; rfl
    · rfl
  | false =>
    rw [x] at mac
    have one := mac rfl
    have six : (i != 6#u32) = true := by
      have := congrArg Prod.fst ver
      simp only at this
      rw [bne_iff_ne]
      rintro e
      rw [e,one] at this
      cases this
    simp only [x,ev,Bool.not_false,↓reduceIte,six,core.slice.Slice.first,alloc.vec.Vec.deref,bind_ok,bind_tc_ok] at run
    change (if (i != 6#u32) = true then _ else _) = _ at run
    rw [ite_eq_left six] at run
    cases roots with
    | nil =>
      simp only [x] at s1
      cases s1
      have e : (Slice.from v.val v.property).val.head? = none := by rw [Slice.from_val,v1]; rfl
      rw [e] at run
      simp only [core.option.Option.and_then,bind_ok,bind_tc_ok] at run
      rw [← given run]
      refine ⟨[],p,v1,by rw [← ver]; simp only [ev],?_,?_⟩
      · rw [← a]; rfl
      · rfl
    | cons root more =>
      simp only [x] at s1
      have e : (Slice.from v.val v.property).val.head? = some (bytes root) := by rw [Slice.from_val,v1]; rfl
      rw [e] at run
      peel run with found fe
      have f1 := sdk_ok rfl s1 (r := found) (by
        simpa [core.option.Option.and_then,MachoArgs.finish_syslibroots.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1PathBufOptionU32,
          MachoArgs.finish_syslibroots.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1PathBufOptionU32.call_once,std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref] using fe)
      simp only [Prod.mk.injEq] at ver
      cases found with
      | none =>
        cases f1
        rw [← given run]
        refine ⟨root::more,p,v1,by simp only [ev,ver],?_,?_⟩
        · rw [← a]; rfl
        · rfl
      | some z =>
        cases f1
        rw [← given run]
        refine ⟨root::more,{ p with sdk := z.val },v1,by simp only [ver],?_,?_⟩
        · rw [← a]; rfl
        · rw [← none_]
#print axioms roots_ok
end bald_args_macho_words
