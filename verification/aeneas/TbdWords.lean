import TbdLists
import MachoLinkReadTbd

/-! What the words of a text stub mean: targets, platforms and the names of the Objective-C runtime. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml
open bald_macho_tbd_syntax.schema (SymbolKey)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

/-- A text of Bald as a name of the Lean linker. -/
def S (s : Str) : String := spelled (raw s.val)

theorem codes_inj {a b : Bytes} (h : spelled a = spelled b) : a = b := by
  have := congrArg CoreLink.plain h
  rw [spelled,spelled,CoreLink.plain_spell,CoreLink.plain_spell] at this
  simpa using this

theorem S_inj {a b : Str} (h : S a = S b) : a = b :=
  Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ => toU_inj) (codes_inj h))

theorem S_lit {w : String} (h) (ascii : spelled (raw (bytes w)) = w) : S (toStr w h) = w := by
  unfold S; rw [toStr_bytes]; exact ascii

/-- Comparing with a word of ASCII. -/
theorem is_lit (s : Str) (w : String) (h) (ascii : spelled (raw (bytes w)) = w) : core.str.traits.PartialEqStr.eq s (toStr w h) = ok (S s == w) := by
  unfold core.str.traits.PartialEqStr.eq
  congr 1
  by_cases e : s = toStr w h
  · rw [decide_eq_true e,e,S_lit h ascii]; simp
  · rw [decide_eq_false e]
    symm; rw [beq_eq_false_iff_ne]
    exact fun k => e (S_inj (k.trans (S_lit h ascii).symm))

theorem is_same (a b : Str) : core.str.traits.PartialEqStr.eq a b = ok (S a == S b) := by
  unfold core.str.traits.PartialEqStr.eq
  congr 1
  by_cases e : a = b
  · subst e; simp
  · rw [decide_eq_false e]
    symm; rw [beq_eq_false_iff_ne]
    exact fun k => e (S_inj k)

theorem S_toList (s : Str) : (S s).toList = s.val.map fun b => Char.ofNat b.val := by
  simp only [S,spelled,CoreLink.spell,CoreLink.ofLetters,String.toList_ofList,raw,List.map_map]
  rfl

/-- What an architecture's names can stand in for. -/
def familyOf (cpu : String) : String := if cpu == "arm64e" || cpu == "arm64e.x1" then "arm64" else if cpu == "x86_64h" then "x86_64" else cpu

theorem family_ok (s : Str) : ∃ r, targets.family s = ok r ∧ S r = familyOf (S s) := by
  unfold targets.family familyOf
  rw [is_lit _ _ _ (by decide +kernel)]
  simp only [bind_ok,bind_tc_ok]
  cases S s == "arm64e" with
  | true => exact ⟨_,rfl,S_lit _ (by decide +kernel)⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,Bool.false_or]
    rw [is_lit _ _ _ (by decide +kernel)]
    simp only [bind_ok,bind_tc_ok]
    cases S s == "arm64e.x1" with
    | true => exact ⟨_,rfl,S_lit _ (by decide +kernel)⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [is_lit _ _ _ (by decide +kernel)]
      simp only [bind_ok,bind_tc_ok]
      cases S s == "x86_64h" with
      | true => exact ⟨_,rfl,S_lit _ (by decide +kernel)⟩
      | false => exact ⟨_,rfl,rfl⟩

def exemptName (s : String) : Bool := MachoLink.Read.anyPlatform.contains s

theorem exempt_ok (s : Str) : targets.exempt s = ok (exemptName (S s)) := by
  unfold targets.exempt exemptName MachoLink.Read.anyPlatform
  rw [is_lit _ _ _ (by decide +kernel),is_lit _ _ _ (by decide +kernel),is_lit _ _ _ (by decide +kernel)]
  simp only [bind_ok,bind_tc_ok,List.contains_cons,List.contains_nil,Bool.or_false]
  cases S s == "/usr/lib/system/libsystem_kernel.dylib" <;> cases S s == "/usr/lib/system/libsystem_platform.dylib" <;>
    cases S s == "/usr/lib/system/libsystem_pthread.dylib" <;> rfl

/-! Targets such as `arm64-macos` -/

def archOf (w : String) : String := String.ofList (w.toList.takeWhile (· != '-'))
def platformOf (w : String) : String := String.ofList (w.toList.drop ((w.toList.takeWhile (· != '-')).length+1))
def hasCpu (cpu w : String) : Bool := familyOf (archOf w) == familyOf cpu
def isExact (cpu platform : String) (implicit : Bool) (w : String) : Bool :=
  hasCpu cpu w && (platform == "" || !w.toList.contains '-' || platformOf w == platform || implicit && platformOf w == "macos" && platform == "maccatalyst")

theorem dash_char (b : Std.U8) : (Char.ofNat b.val != '-') = !decide (b = 45#u8) := by
  have all : ∀ n : Fin 256, (Char.ofNat n.val != '-') = !decide (n.val = 45) := by decide +kernel
  have : decide (b = 45#u8) = decide (b.val = 45) := by
    by_cases h : b = 45#u8
    · subst h; rfl
    · rw [decide_eq_false h,decide_eq_false (show ¬ b.val = 45 from fun k => h (UScalar.eq_of_val_eq k))]
  rw [this]; exact all b.bv.toFin

theorem dash_ok {t : Slice Std.U8} {a e : Std.Usize} (le : a.val ≤ e.val) (fits : e.val ≤ t.val.length) :
    ∃ c, targets.dash t a e = ok c ∧ a.val ≤ c.val ∧ c.val ≤ e.val ∧ part t.val a.val c.val = (part t.val a.val e.val).takeWhile (fun b => !decide (b = 45#u8)) ∧
      part t.val c.val e.val = (part t.val a.val e.val).dropWhile (fun b => !decide (b = 45#u8)) := by
  have room := t.property
  exact ahead (q := fun b => !decide (b = 45#u8)) t.val e fits (body := targets.dash_loop.body t e)
    (fun i h k => by
      obtain ⟨j,j1,j2,j3⟩ := adds i 1#usize (by scalar_tac)
      have j2 : Std.Usize.wrapping_add i 1#usize = j := j2
      have h' : i < e := h
      refine ⟨j,?_,j3⟩
      simp only [targets.dash_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok,j1,j2,lift]
      exact ite_eq_left (bne_iff_ne.mpr (by simpa using k)))
    (fun i h k => by
      have h' : i < e := h
      simp only [targets.dash_loop.body,h',↓reduceIte,at_byte t i (by omega),bind_ok,bind_tc_ok]
      exact ite_eq_right (fun n => bne_iff_ne.mp n (by simpa using k)))
    (fun i h => by
      have h' : ¬ i < e := h
      simp only [targets.dash_loop.body,h',↓reduceIte]) a le

theorem S_ofList {s : Str} {l : List Std.U8} (h : s.val = l) : S s = String.ofList (l.map fun b => Char.ofNat b.val) := by
  apply String.toList_inj.mp
  rw [S_toList,h,String.toList_ofList]

theorem word_toList (t : Slice Std.U8) (p : scan.Piece) : (word t p).toList = (part t.val p.start.val p.end.val).map fun b => Char.ofNat b.val := by
  have := S_toList (Slice.from (part t.val p.start.val p.end.val) (by have := t.property; simp [part]; omega))
  unfold S at this
  rw [Slice.from_val] at this
  exact this

theorem chars_while (l : List Std.U8) : (l.map fun b => Char.ofNat b.val).takeWhile (· != '-') = (l.takeWhile fun b => !decide (b = 45#u8)).map fun b => Char.ofNat b.val := by
  rw [List.takeWhile_map]
  congr 2
  funext b; exact dash_char b

/-- Cutting a target at its first dash. -/
theorem cut_dash {t : Slice Std.U8} {p : scan.Piece} (le : p.start.val < p.end.val) (fits : p.end.val ≤ t.val.length) {c : Std.Usize} (h : targets.dash t p.start p.end = ok c) :
    p.start.val ≤ c.val ∧ c.val ≤ p.end.val ∧ (∀ s : Str, s.val = part t.val p.start.val c.val → S s = archOf (word t p)) ∧
      ((c = p.end) ↔ (word t p).toList.contains '-' = false) ∧
      ∀ (i : Std.Usize) (s : Str), i.val = c.val+1 → s.val = part t.val i.val p.end.val → c ≠ p.end → S s = platformOf (word t p) := by
  obtain ⟨c',run,c1,c2,c3,c4⟩ := dash_ok (t := t) (Nat.le_of_lt le) fits
  obtain rfl : c' = c := ParseRun.same (run.symm.trans h)
  have w := word_toList t p
  have before_ : (word t p).toList.takeWhile (· != '-') = (part t.val p.start.val c'.val).map fun b => Char.ofNat b.val := by rw [w,chars_while,c3]
  have size : ((word t p).toList.takeWhile (· != '-')).length = c'.val-p.start.val := by rw [before_]; simp [part]; omega
  have split_ : part t.val p.start.val p.end.val = part t.val p.start.val c'.val ++ part t.val c'.val p.end.val := by rw [c3,c4,List.takeWhile_append_dropWhile]
  have none_ : (∀ b ∈ part t.val p.start.val c'.val, b ≠ 45#u8) := by
    rw [c3]; intro b m; simpa using List.mem_takeWhile_imp m
  refine ⟨c1,c2,fun s hs => ?_,?_,fun i s hi hs ne => ?_⟩
  · rw [S_ofList hs,archOf,before_]
  · have has_ (b : Std.U8) : Char.ofNat b.val = '-' ↔ b = 45#u8 := by
      have := dash_char b
      by_cases e : b = 45#u8
      · rw [decide_eq_true e] at this
        exact ⟨fun _ => e,fun _ => bne_eq_false_iff_eq.mp this⟩
      · rw [decide_eq_false e] at this
        exact ⟨fun k => by rw [k] at this; simp at this,fun k => absurd k e⟩
    constructor
    · rintro rfl
      rw [List.contains_eq_mem,decide_eq_false_iff_not,w,List.mem_map]
      rintro ⟨b,m,e⟩
      exact none_ b m ((has_ b).mp e)
    · intro no
      by_contra ne
      have lt : c'.val < p.end.val := by
        rcases Nat.lt_or_eq_of_le c2 with h | h
        · exact h
        · exact absurd (UScalar.eq_of_val_eq h) ne
      have first := List.head?_dropWhile_not (fun b => !decide (b = 45#u8)) (part t.val p.start.val p.end.val)
      rw [← c4,part_cons lt fits] at first
      simp only [List.head?_cons] at first
      have dash_ : t.val[c'.val] = 45#u8 := by simpa using first
      have : '-' ∈ (word t p).toList := by
        rw [w,split_,part_cons lt fits]
        simp only [List.map_append,List.mem_append,List.map_cons,List.mem_cons]
        exact .inr (.inl ((has_ _).mpr dash_).symm)
      rw [List.contains_eq_mem] at no
      exact absurd this (by simpa using no)
  · have lt : c'.val < p.end.val := by
      rcases Nat.lt_or_eq_of_le c2 with h | h
      · exact h
      · exact absurd (UScalar.eq_of_val_eq h) ne
    rw [S_ofList hs,platformOf,size,w,split_,part_cons lt fits,← hi]
    congr 1
    rw [← List.map_drop]
    congr 1
    have : (part t.val p.start.val c'.val).length = c'.val-p.start.val := by simp [part]; omega
    have e (a b : List Std.U8) (x) : a ++ x::b = (a ++ [x]) ++ b := by simp
    rw [e,show c'.val-p.start.val+1 = (part t.val p.start.val c'.val ++ [t.val[c'.val]]).length by simp [this],List.drop_left]

theorem empty_ok {s : Str} {b} (h : core.str.Str.is_empty s = ok b) : b = (S s == "") := by
  have e : S s = "" ↔ s.val = [] := by
    constructor
    · intro h
      have := congrArg String.toList h
      rw [S_toList] at this
      simpa using this
    · intro h; unfold S; rw [h]; rfl
  simp only [core.str.Str.is_empty,ok.injEq] at h
  rw [← h]
  cases k : s.val with
  | nil => rw [e.mpr k]; simp [k]
  | cons c cs =>
    have : S s ≠ "" := fun h => by rw [e.mp h] at k; cases k
    rw [beq_eq_false_iff_ne.mpr this]; simp [k]

/-- What the rounds of `matches` add up to. -/
theorem found_all {hasC isE : String → Bool} : ∀ {ws : List String} {s s' : Std.Usize × Bool × Bool × Bool},
    Steps (fun s w s' => (s.2.2.2 = true → s.2.2.1 = true) → (s'.2.2.2 = true → s'.2.2.1 = true) ∧ s'.2.1 = true ∧ s'.2.2.1 = (s.2.2.1 || hasC w) ∧ s'.2.2.2 = (s.2.2.2 || isE w)) s ws s' →
    (s.2.2.2 = true → s.2.2.1 = true) → s'.2.1 = (s.2.1 || !ws.isEmpty) ∧ s'.2.2.1 = (s.2.2.1 || ws.any hasC) ∧ s'.2.2.2 = (s.2.2.2 || ws.any isE)
  | [], s, s', h, _ => by cases h; simp
  | w::ws, s, s', ⟨m,h,t⟩, k => by
    obtain ⟨k',a,b,c⟩ := h k
    obtain ⟨a',b',c'⟩ := found_all t k'
    exact ⟨by rw [a',a]; simp,by rw [b',b]; simp [Bool.or_assoc],by rw [c',c]; simp [Bool.or_assoc]⟩

seal S familyOf archOf platformOf word in
set_option maxHeartbeats 1000000 in
/-- Whether a list of targets has one for the link. -/
theorem matches_ok {t : Str} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length) {want : targets.Want} {implicit : Bool} {m : targets.Match} {n : Std.Usize}
    (h : targets.matches t i want implicit = ok (some (m,n))) :
    ∃ ws : List String, Whole t i (.list (ws.map .text)) n ∧ m.any = !ws.isEmpty ∧ m.cpu = ws.any (hasCpu (S want.cpu)) ∧ m.exact = ws.any (isExact (S want.cpu) (S want.platform) implicit) := by
  unfold targets.matches at h
  peel h with b eb
  obtain rfl : t = b := ParseRun.same eb
  peel h with o got
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨j,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  simp only at h
  unfold targets.matches_loop at h
  obtain ⟨ws,s',m',st,w,f2⟩ := list_walk clean (S := Std.Usize × Bool × Bool × Bool) (·.1) (fun r => r.isSome = true)
    (fun s w s' => (s.2.2.2 = true → s.2.2.1 = true) → (s'.2.2.2 = true → s'.2.2.1 = true) ∧ s'.2.1 = true ∧ s'.2.2.1 = (s.2.2.1 || hasCpu (S want.cpu) w) ∧
      s'.2.2.2 = (s.2.2.2 || isExact (S want.cpu) (S want.platform) implicit w)) (fun s n r => r = some (⟨s.2.1,s.2.2.1,s.2.2.2⟩,n)) (fun s x fit hx => by
      obtain ⟨i,any_,cpu_,exact_⟩ := s
      dsimp only at hx
      unfold targets.matches_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        peel hx with cf cfe
        rcases ParseRun.tried.mp cfe with ⟨e,rfl,rfl⟩ | ⟨_,rfl⟩
        swap
        · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
        exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · refine .inr ⟨p,got,.inr ⟨ne,?_⟩⟩
        obtain ⟨lt,fits⟩ : p.start.val < p.end.val ∧ p.end.val ≤ t.val.length := by
          rcases item_ok clean fit got with ⟨e,_⟩ | ⟨lt,fits,_⟩
          · exact absurd e ne
          · exact ⟨lt,fits⟩
        peel hx with c hc
        obtain ⟨c1,c2,c3,c4,c5⟩ := cut_dash lt fits hc
        cases exact_ with
        | true =>
          simp only [ite_true] at hx
          exact ⟨_,(ParseRun.same hx).symm,rfl,fun imp => ⟨imp,rfl,by simp [show cpu_ = true from imp rfl],by simp⟩⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at hx
          peel hx with s1 h1
          have a1 := c3 s1 (cut_ok h1).2
          obtain ⟨f1,g1,g2⟩ := family_ok s1
          obtain ⟨f2,g3,g4⟩ := family_ok want.cpu
          simp only [g1,g3,bind_ok,bind_tc_ok,is_same,g2,g4,a1] at hx
          have same_cpu : (familyOf (archOf (word t p)) == familyOf (S want.cpu)) = hasCpu (S want.cpu) (word t p) := by unfold hasCpu; rfl
          rw [same_cpu] at hx
          cases k : hasCpu (S want.cpu) (word t p) with
          | false =>
            rw [k] at hx
            exact ⟨_,(ParseRun.same hx).symm,rfl,fun _ => ⟨by simp,rfl,by simp [k],by simp [isExact,k]⟩⟩
          | true =>
          rw [k] at hx
          simp only [ite_true] at hx
          -- What the rest of a round finds out.
          have done_ (v : Bool) (hv : v = isExact (S want.cpu) (S want.platform) implicit (word t p)) (e : x = .cont (p.next,true,true,v)) :
              ∃ s', x = .cont s' ∧ s'.1 = p.next ∧ (((false = true → cpu_ = true) → (s'.2.2.2 = true → s'.2.2.1 = true) ∧ s'.2.1 = true ∧ s'.2.2.1 = (cpu_ || true) ∧
                s'.2.2.2 = (false || isExact (S want.cpu) (S want.platform) implicit (word t p)))) :=
            ⟨_,e,rfl,fun _ => ⟨fun _ => rfl,rfl,by simp,by simp [hv]⟩⟩
          peel hx with em hem
          have hem : em = (S want.platform == "") := empty_ok hem
          cases e1 : (S want.platform == "") with
          | true =>
            rw [hem,e1] at hx
            exact done_ true (by simp [isExact,k,e1]) (ParseRun.same hx).symm
          | false =>
          rw [hem,e1] at hx
          simp only [Bool.false_eq_true,ite_false] at hx
          rcases ParseRun.tested hx with ⟨ce,hx⟩ | ⟨ce,hx⟩
          · exact done_ true (by simp only [isExact,k,c4.mp ce]; simp) (ParseRun.same hx).symm
          peel hx with j hj
          peel hx with s2 h2
          have a2 := c5 j s2 (one (t := t) hj (by have := Nat.lt_of_le_of_ne c2 (fun e => ce (UScalar.eq_of_val_eq e)); omega)) (cut_ok h2).2 ce
          have dashed : (word t p).toList.contains '-' = true := by
            cases d : (word t p).toList.contains '-' with
            | true => rfl
            | false => exact absurd (c4.mpr d) ce
          simp only [is_same,bind_ok,bind_tc_ok,a2] at hx
          cases e2 : (platformOf (word t p) == S want.platform) with
          | true =>
            rw [e2] at hx
            exact done_ true (by simp [isExact,k,e2]) (ParseRun.same hx).symm
          | false =>
          rw [e2] at hx
          simp only [Bool.false_eq_true,ite_false] at hx
          cases implicit with
          | false => exact done_ false (by simp only [isExact,k,e1,e2,dashed]; rfl) (ParseRun.same hx).symm
          | true =>
          simp only [ite_true] at hx
          rw [S_lit _ (by decide +kernel),S_lit _ (by decide +kernel)] at hx
          cases e3 : (platformOf (word t p) == "macos") with
          | false =>
            rw [e3] at hx
            exact done_ false (by simp only [isExact,k,e1,e2,e3,dashed]; rfl) (ParseRun.same hx).symm
          | true =>
            rw [e3] at hx
            exact done_ _ (by simp only [isExact,k,e1,e2,e3,dashed]; simp) (ParseRun.same hx).symm) le got h rfl
  simp only [Option.some.injEq,Prod.mk.injEq] at f2
  obtain ⟨rfl,rfl⟩ := f2
  obtain ⟨a,b,c⟩ := found_all st (by simp)
  exact ⟨ws,w,by simpa using a,by simpa using b,by simpa using c⟩

/-! The platform of an older stub -/

/-- Whether a stub for the platform `v` serves a link for `platform`. -/
def isPlatform (cpu platform : String) (implicit : Bool) (v : String) : Bool :=
  let intel := ["i386","x86_64","x86_64h"].contains cpu
  let mac := ["macos","macosx","zippered"].contains v
  if platform == "" then true
  else if platform == "macos" then mac
  else if platform == "maccatalyst" then ["maccatalyst","iosmac","zippered"].contains v || implicit && mac
  else if platform == "ios-simulator" && intel then ["ios","ios-simulator"].contains v
  else if platform == "tvos-simulator" && intel then ["tvos","tvos-simulator"].contains v
  else if platform == "watchos-simulator" && intel then ["watchos","watchos-simulator"].contains v
  else if ["ios","tvos","watchos"].contains platform && intel then false
  else v == platform

seal S in
set_option maxHeartbeats 1000000 in
theorem platform_ok (v : Str) (want : targets.Want) (implicit : Bool) : targets.platform v want implicit = ok (isPlatform (S want.cpu) (S want.platform) implicit (S v)) := by
  unfold targets.platform isPlatform
  repeat rw [is_lit _ _ _ (by decide +kernel)]
  have pick_or (a b : Bool) : (if a = true then ok true else ok b : Result Bool) = ok (a || b) := by cases a <;> rfl
  have pick_and (a b : Bool) : (if a = true then ok b else ok false : Result Bool) = ok (a && b) := by cases a <;> rfl
  simp only [is_same,bind_ok,bind_tc_ok,pick_or,pick_and,Bool.or_false,List.contains_cons,List.contains_nil]
  generalize (S want.cpu == "i386" || (S want.cpu == "x86_64" || S want.cpu == "x86_64h")) = intel
  generalize (S v == "macos" || (S v == "macosx" || S v == "zippered")) = mac
  cases S want.platform == "" with
  | true => rfl
  | false =>
  cases S want.platform == "macos" with
  | true => rfl
  | false =>
  cases S want.platform == "maccatalyst" with
  | true => rfl
  | false =>
  cases S want.platform == "ios-simulator" with
  | true => cases intel <;> simp
  | false =>
  cases S want.platform == "tvos-simulator" with
  | true => cases intel <;> simp
  | false =>
  cases S want.platform == "watchos-simulator" with
  | true => cases intel <;> simp
  | false =>
  cases S want.platform == "ios" <;> cases S want.platform == "tvos" <;> cases S want.platform == "watchos" <;> cases intel <;> simp

/-! Names of the Objective-C runtime -/

/-- What the runtime calls something of the source. -/
def runtimeNames (kind : SymbolKey) (version : Nat) (w : String) : List String :=
  match kind with
  | .Classes => ["_OBJC_CLASS_$_"++MachoLink.Read.bare version w,"_OBJC_METACLASS_$_"++MachoLink.Read.bare version w]
  | .Eh => ["_OBJC_EHTYPE_$_"++MachoLink.Read.bare version w]
  | _ => ["_OBJC_IVAR_$_"++MachoLink.Read.bare version w]

theorem spelled_append (a b : Bytes) : spelled (a++b) = spelled a ++ spelled b := by
  apply String.toList_inj.mp
  simp [spelled,CoreLink.spell,CoreLink.ofLetters]

theorem runtime_name_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {pre nm : Slice Std.U8} {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    (h : names.runtime_name keeper pre nm keep a = ok b) : names_ b = names_ a ++ [spelled (raw pre.val) ++ spelled (raw nm.val)].filter asked := by
  unfold names.runtime_name at h
  peel h with i hi
  peel h with w1 h1
  peel h with w2 h2
  have v : w2.val = pre.val ++ nm.val := by
    rw [extended h2,extended h1]; simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]
  peel h with k hk
  rw [asks.one] at hk
  have hk := (ParseRun.same hk).symm
  have whole : spelled (raw (alloc.vec.Vec.deref w2).val) = spelled (raw pre.val) ++ spelled (raw nm.val) := by
    rw [← spelled_append,← raw_append,← v]; simp [alloc.vec.Vec.deref]
  rw [whole] at hk
  cases e : asked (spelled (raw pre.val) ++ spelled (raw nm.val)) with
  | false => rw [hk,e] at h; cases ParseRun.same h; simp [e]
  | true =>
    rw [hk,e] at h
    simp only [ite_true] at h
    rw [names_push h,sp_,v,raw_append,spelled_append]
    simp [e]

/-- An older name without the underscore of C names. -/
theorem bare_ok {t : Slice Std.U8} {p : scan.Piece} (lt : p.start.val < p.end.val) (fits : p.end.val ≤ t.val.length) {version : Std.U32} {a : Std.Usize} {s : Slice Std.U8}
    (first : t.val[p.start.val] = 95#u8 ∧ version.val ≤ 2 ∧ a.val = p.start.val+1 ∨ ¬ (t.val[p.start.val] = 95#u8 ∧ version.val ≤ 2) ∧ a = p.start) (h : s.val = part t.val a.val p.end.val) :
    spelled (raw s.val) = MachoLink.Read.bare version.val (word t p) := by
  have w := word_toList t p
  rw [part_cons lt fits,List.map_cons] at w
  have us : Char.ofNat (t.val[p.start.val]).val = '_' ↔ t.val[p.start.val] = 95#u8 := by
    have all : ∀ n : Fin 256, Char.ofNat n.val = '_' ↔ n.val = 95 := by decide +kernel
    exact (all (t.val[p.start.val]).bv.toFin).trans ⟨fun e => UScalar.eq_of_val_eq e,fun e => by rw [e]; rfl⟩
  unfold MachoLink.Read.bare
  rw [w]
  rcases first with ⟨e1,e2,e3⟩ | ⟨no,rfl⟩
  · rw [us.mpr e1]
    simp only [e2,ite_true]
    rw [h,e3]
    apply String.toList_inj.mp
    simp only [spelled,CoreLink.spell,CoreLink.ofLetters,String.toList_ofList,raw,List.map_map]
    rfl
  · have same : spelled (raw s.val) = word t p := by rw [h]; rfl
    split
    · rename_i cs e
      injection e with e _
      have := us.mp e
      rw [ite_eq_right fun v => no ⟨this,v⟩,same]
    · exact same

theorem runtime_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) {t : Slice Std.U8} (clean : Clean t.val) {i : Std.Usize} (le : i.val ≤ t.val.length)
    {wanted : Bool} {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {kind : SymbolKey} {version : Std.U32} {n : Std.Usize}
    (h : names.runtime_names keeper t i wanted keep a kind version = ok (some n,b)) :
    ∃ ws : List String, Whole t i (.list (ws.map .text)) n ∧ names_ b = names_ a ++ if wanted && rt then (ws.flatMap (runtimeNames kind version.val)).filter asked else [] := by
  unfold names.runtime_names at h
  peel h with o got
  peel h with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨j,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at h
  simp only at h
  peel h with w1 hw
  have hw : w1 = (wanted && rt) := by
    cases wanted with
    | false => exact (ParseRun.same hw).symm
    | true => simp only [ite_true] at hw; rw [asks.runtime] at hw; exact (ParseRun.same hw).symm
  unfold names.runtime_names_loop at h
  obtain ⟨ws,s',m',st,w,f2⟩ := list_walk clean (S := alloc.vec.Vec (alloc.vec.Vec Std.U8) × SymbolKey × Std.Usize) (·.2.2) (fun r => r.1.isSome = true)
    (fun s w s' => s'.2.1 = s.2.1 ∧ names_ s'.1 = names_ s.1 ++ if w1 then (runtimeNames s.2.1 version.val w).filter asked else []) (fun s n r => r = (some n,s.1)) (fun s x fit hx => by
      obtain ⟨l,kind,i⟩ := s
      dsimp only at hx
      unfold names.runtime_names_loop.body at hx
      peel hx with o got
      peel hx with cf cfe
      rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
      swap
      · exact .inl ⟨_,by simpa [core.option.FromResidual.from_residual] using hx.symm,by simp⟩
      rcases ParseRun.tested hx with ⟨same_,hx⟩ | ⟨ne,hx⟩
      · peel hx with e l
        cases e with
        | none => exact .inl ⟨_,(ParseRun.same hx).symm,by simp⟩
        | some e => exact .inr ⟨p,got,.inl ⟨same_,_,(ParseRun.same hx).symm,e,l,rfl⟩⟩
      · refine .inr ⟨p,got,.inr ⟨ne,?_⟩⟩
        obtain ⟨lt,fits⟩ : p.start.val < p.end.val ∧ p.end.val ≤ t.val.length := by
          rcases item_ok clean fit got with ⟨e,_⟩ | ⟨lt,fits,_⟩
          · exact absurd e ne
          · exact ⟨lt,fits⟩
        cases w1 with
        | false => exact ⟨_,(ParseRun.same hx).symm,rfl,rfl,by simp⟩
        | true =>
          simp only [ite_true] at hx
          peel hx with a ha
          peel hx with s1 h1
          have cut_ : spelled (raw s1.val) = MachoLink.Read.bare version.val (word t p) := by
            refine bare_ok (a := a) lt fits ?_ (range_ok h1).2.2
            rcases ParseRun.tested ha with ⟨old,ha⟩ | ⟨new,ha⟩
            · peel ha with c hc
              rw [at_byte t p.start (by omega)] at hc
              obtain rfl := (ParseRun.same hc)
              rcases ParseRun.tested ha with ⟨us,ha⟩ | ⟨us,ha⟩
              · exact .inl ⟨us,old,one (t := t) ha (by omega)⟩
              · exact .inr ⟨fun k => us k.1,(ParseRun.same ha).symm⟩
            · exact .inr ⟨fun k => new k.2,(ParseRun.same ha).symm⟩
          have ivar (s2 : Slice Std.U8) (h2 : lift (Array.to_slice (Array.make 13#usize [95#u8,79#u8,66#u8,74#u8,67#u8,95#u8,73#u8,86#u8,65#u8,82#u8,95#u8,36#u8,95#u8])) = ok s2) :
              spelled (raw s2.val) = "_OBJC_IVAR_$_" := by rw [← ParseRun.same h2]; decide +kernel
          cases kind with
          | Classes =>
            simp only at hx
            peel hx with s2 h2
            peel hx with e1 h3
            peel hx with s3 h4
            peel hx with e2 h5
            refine ⟨_,(ParseRun.same hx).symm,rfl,rfl,?_⟩
            have l1 : spelled (raw s2.val) = "_OBJC_CLASS_$_" := by rw [← ParseRun.same h2]; decide +kernel
            have l2 : spelled (raw s3.val) = "_OBJC_METACLASS_$_" := by rw [← ParseRun.same h4]; decide +kernel
            simp only [ite_true]
            rw [runtime_name_ok asks h5,runtime_name_ok asks h3,l1,l2,cut_,List.append_assoc,← List.filter_append]
            rfl
          | Eh =>
            simp only at hx
            peel hx with s2 h2
            peel hx with e1 h3
            refine ⟨_,(ParseRun.same hx).symm,rfl,rfl,?_⟩
            have l1 : spelled (raw s2.val) = "_OBJC_EHTYPE_$_" := by rw [← ParseRun.same h2]; decide +kernel
            simp only [ite_true]
            rw [runtime_name_ok asks h3,l1,cut_]
            rfl
          | _ =>
            simp only at hx
            peel hx with s2 h2
            peel hx with e1 h3
            refine ⟨_,(ParseRun.same hx).symm,rfl,rfl,?_⟩
            simp only [ite_true]
            rw [runtime_name_ok asks h3,ivar s2 h2,cut_]
            rfl) le got h rfl
  simp only [Prod.mk.injEq,Option.some.injEq] at f2
  obtain ⟨rfl,rfl⟩ := f2
  refine ⟨ws,w,?_⟩
  have all : ∀ {ws : List String} {s s' : alloc.vec.Vec (alloc.vec.Vec Std.U8) × SymbolKey × Std.Usize},
      Steps (fun s w s' => s'.2.1 = s.2.1 ∧ names_ s'.1 = names_ s.1 ++ if w1 then (runtimeNames s.2.1 version.val w).filter asked else []) s ws s' →
      names_ s'.1 = names_ s.1 ++ if w1 then (ws.flatMap (runtimeNames s.2.1 version.val)).filter asked else [] := by
    intro ws
    induction ws with
    | nil => intro s s' h; cases h; simp
    | cons w ws ih =>
      rintro s s' ⟨m,⟨h1,h2⟩,t⟩
      rw [ih t,h1,h2]
      cases w1 <;> simp
  rw [all st,hw]

end bald_macho_tbd_lines
