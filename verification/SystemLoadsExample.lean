import SystemLoads

/-! `ld c.o lib.a libd.so --as-needed libe.so libs.so`, where `c.o` calls `f`, and `lib.a` has `g.o` in front of `f.o`, which calls `g` and `h`. The archive is searched twice: the first pass takes `f.o`, and the second
`g.o`. Its last member is never needed. `libd.so` has `h`, and so has `libe.so`, which the link does without. `libs.so` has `s`, which `g.o` calls. All that `Request.loads` assumes holds for this link. -/
namespace SystemLoads
open SystemLink
open LinkResolve (Links)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- An object with a section of code, which defines and refers to these names. -/
def text (path : String) (defs refs : List String) : ObjectFile :=
  ⟨path,.x86,0,#[⟨0,"",0,0,1,0,0,0,.empty,#[]⟩,⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩],
    (⟨"",0,0,0,.undefined,0,0,0⟩ :: (defs.map (⟨·,1,2,0,.inside 1,0,0,0⟩) ++ refs.map (⟨·,1,0,0,.undefined,0,0,0⟩))).toArray,[],[],0,[],false,.empty,#[],false⟩
def c : ObjectFile := text "c.o" ["_start"] ["f"]
def g : ObjectFile := text "lib.a(g.o)" ["g"] ["s"]
def f : ObjectFile := text "lib.a(f.o)" ["f"] ["g","h"]
def u : ObjectFile := text "lib.a(u.o)" ["u"] ["v"]
def library (name defined : String) : SharedFile := ⟨name,.x86,name,[],#[⟨defined,none,false,1,2,0,true,false,0,1,false,1,false⟩],[],[],none,0,false,[]⟩
def d : SharedFile := library "libd.so" "h"
def e : SharedFile := library "libe.so" "h"
def s : SharedFile := library "libs.so" "s"
def q : Request := {roots := ["_start"]}
def inputs : List Input := [.object c,.archive #[g,f,u] false,.shared d false,.shared e true,.shared s true]

attribute [local cbv_eval] Std.HashSet.contains_ofList Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashSet.contains_emptyWithCapacity Std.HashMap.getElem?_emptyWithCapacity
theorem chosen : (match q.choose inputs with | .ok _ => true | .error _ => false) = true := by decide_cbv

/-- A number for each name. -/
def number (s : String) : Nat := go s.toList
where go : List Char → Nat
  | [] => 0
  | c::cs => go cs * 0x110000 + c.toNat + 1

theorem number_one : ∀ a b, number a = number b → a = b := by
  have small (c : Char) : c.toNat < 0x110000 := by have := c.valid; simp only [UInt32.isValidChar,Nat.isValidChar] at this; show c.val.toNat < _; omega
  have each : ∀ a b, number.go a = number.go b → a = b := by
    intro a
    induction a with
    | nil => intro b h; cases b with | nil => rfl | cons c cs => simp [number.go] at h
    | cons c cs ih =>
      intro b h
      cases b with
      | nil => simp [number.go] at h
      | cons d ds =>
        have := small c; have := small d
        simp only [number.go] at h
        have same : c.toNat = d.toNat := by omega
        rw [ih ds (by omega),Char.toNat_inj.mp same]
  exact fun a b h => String.toList_inj.mp (each _ _ h)

def start : List LinkResolve.Object := [spoken number none q.base.offers.toList q.needs]
def obj (m : Candidate) : LinkResolve.Object := spoken number (some 0) m.summary.offers.toList m.summary.demands.toList
def files : List Candidate := [.object c true (c.summary {}),.object g false (g.summary {}),.object f false (f.summary {}),.object u false (u.summary {}),.shared d true (d.summary q.supplied),
  .shared s false (s.summary q.supplied)]

/-- What the search chooses. -/
theorem libraries : ∀ x, q.choose inputs = .ok x → x.libraries.toList.map (·.soname) = ["libd.so","libs.so"] := by
  intro x ok
  have all : (match q.choose inputs with | .ok x => x.libraries.toList.map (·.soname) == ["libd.so","libs.so"] | .error _ => true) = true := by decide_cbv
  rw [ok] at all
  exact beq_iff_eq.mp all

theorem keeps_iff {x : Choosing} (ok : q.choose inputs = .ok x) (n : String) : x.libraries.any (·.soname == n) = true ↔ n = "libd.so" ∨ n = "libs.so" := by
  have := libraries x ok
  rw [← Array.any_toList]
  have : (x.libraries.toList.map (·.soname)).any (· == n) = true ↔ n = "libd.so" ∨ n = "libs.so" := by
    rw [this]; simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq]; exact or_congr eq_comm eq_comm
  rwa [List.any_map] at this

theorem mem_kept {x : Choosing} (ok : q.choose inputs = .ok x) {m : Candidate} (own : Kept q inputs x m) : m ∈ files := by
  obtain ⟨⟨i,hi,has⟩,kept⟩ := own
  have all : m ∈ files ++ [.shared e false (e.summary q.supplied)] := by
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> cases has <;> simp_all [files] <;> grind
  rcases List.mem_append.mp all with yes | no
  · exact yes
  · rw [List.mem_singleton.mp no] at kept
    have := (keeps_iff ok _).mp kept
    simp [e,library] at this

theorem no_storage : (q.base.offers.all (!·.claim.tentative) && files.all fun m => m.summary.offers.all (!·.claim.tentative)) = true := by decide_cbv
theorem no_groups : ([c,g,f,u].all fun x => match Tidy.run x with | .ok t => t.comdats.isEmpty && t.symbols.all fun s => !(s.location == .undefined) || s.visibility == 0 | .error _ => true) = true := by decide_cbv
theorem one_file {k : ObjectFile} {a : Bool} {t : CoreLink.Summary Claim} (h : Candidate.object k a t ∈ files) : k ∈ [c,g,f,u] := by
  simp only [files,List.mem_cons,Candidate.object.injEq,reduceCtorEq,List.not_mem_nil,or_false] at h ⊢; grind

theorem firm {x : Choosing} (ok : q.choose inputs = .ok x) : Firm number q.base q.needs start obj (Kept q inputs x) q.supplied where
  one := number_one
  honest m := fun ⟨⟨_,_,h⟩,_⟩ => h.honest
  says _ _ := spoken_says ..
  starts := spoken_starts ..
  firm := by
    have h := no_storage
    simp only [Bool.and_eq_true,Array.all_eq_true',List.all_eq_true,Bool.not_eq_true'] at h
    exact ⟨h.1,fun m hm => h.2 m (mem_kept ok hm)⟩
  strict := by decide_cbv
  spare l t mine_ y _ := by
    refine ⟨fun k a t tidy own ran z hz undefined visibility => ?_,fun ks owns named => ?_⟩
    · have := List.all_eq_true.mp no_groups k (one_file (mem_kept ok own))
      rw [ran] at this
      simp only [Bool.and_eq_true,Array.all_eq_true',Bool.or_eq_true] at this
      have := this.2 z hz
      simp_all
    · have is := mem_kept ok mine_
      simp only [files,List.mem_cons,Candidate.shared.injEq,reduceCtorEq,List.not_mem_nil,or_false,false_or,false_and,and_false,true_and,Bool.false_eq_true] at is
      obtain ⟨rfl,_⟩ := is
      simp only [SharedFile.named,show SystemLoads.s.before = [] from rfl,List.foldl_nil,List.contains_nil,Bool.or_false,List.any_eq_true] at named
      obtain ⟨k,hk,named⟩ := named
      obtain ⟨a,t,own⟩ := owns k hk
      have := mem_kept ok own
      simp only [files,List.mem_cons,Candidate.shared.injEq,reduceCtorEq,List.not_mem_nil,or_false,false_or] at this
      rcases this with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [d,SystemLoads.s,library] at named
  sonames l a t l' a' t' one two same := by
    have one := mem_kept ok one
    have two := mem_kept ok two
    simp only [files,List.mem_cons,Candidate.shared.injEq,reduceCtorEq,List.not_mem_nil,or_false,false_or] at one two
    rcases one with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rcases two with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> first | rfl | simp [d,SystemLoads.s,library] at same
  twins c' ms es f' tidy lost h pairs own x hx := by
    refine ⟨_,by simp,x,h.whole (fun t ran => ?_) x hx,rfl⟩
    obtain ⟨m,hm,enters⟩ := Choosing.Pairs.mem_right pairs (show Entered.object f' tidy lost ∈ _ by simp)
    cases m with
    | shared => cases enters
    | object k _ _ =>
      cases enters
      have := List.all_eq_true.mp no_groups f' (one_file (mem_kept ok (own _ hm)))
      rw [ran] at this
      simp only [Bool.and_eq_true,List.isEmpty_iff] at this
      exact this.1

/-- `Links` loads the files in the order of the Lean linker, and `libe.so` is not one of its inputs. -/
theorem loads : ∃ x es ms, q.choose inputs = .ok x ∧ x.History q.base q.needs es ∧ Choosing.Pairs Choosing.Enters ms es ∧
    Links start (q.shelves inputs x obj) (start ++ ms.map obj) := by
  have done := chosen
  split at done
  · rename_i x ok
    obtain ⟨es,ms,h,pairs,links⟩ := Request.loads ok (firm ok) (by simp [inputs,Input.names]) (by
        have eq : (inputs.map fun i => (i.pools q.supplied).map (·.filter x.keeps)).flatten.flatten = files := by
          have d_ : x.libraries.any (·.soname == "libd.so") = true := (keeps_iff ok _).mpr (.inl rfl)
          have s_ : x.libraries.any (·.soname == "libs.so") = true := (keeps_iff ok _).mpr (.inr rfl)
          have e_ : x.libraries.any (·.soname == "libe.so") = false := Bool.eq_false_iff.mpr fun h => by have := (keeps_iff ok _).mp h; simp at this
          simp [inputs,Input.pools,files,List.filter,Choosing.keeps,s_,e_,SystemLoads.s,e,library]
        rw [eq]
        decide_cbv)
      (fun m own yes => by
        simp only [start,List.mem_singleton] at yes
        have := congrArg LinkResolve.Object.fileSlot yes
        cases this)
    exact ⟨x,es,ms,ok,h,pairs,links⟩
  · cases done

#print axioms loads
end SystemLoads
