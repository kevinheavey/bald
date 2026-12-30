import MachoLinkPointed

/-! When a table of initializers runs what the inputs ask for (`Starting`), in terms of Bald's records. See clanker-docs/macho-link-claim.md.

Bald either keeps the pointers of `__mod_init_func`, which `MachoLinkBaldStage` is about, or writes the offset of each function into `__init_offsets`. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

theorem along_iff {α β : Type} {r : α → β → Prop} : ∀ {as : List α} {bs : List β}, Link.Along r as bs ↔
    as.length = bs.length ∧ ∀ (n : Nat) (a : α) (b : β), as[n]? = some a → bs[n]? = some b → r a b
  | [], [] => by simp [Link.Along]
  | [], _ :: _ => by simp [Link.Along]
  | _ :: _, [] => by simp [Link.Along]
  | a :: as, b :: bs => by
    simp only [Link.Along,along_iff (as := as),List.length_cons,Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h,len,each⟩
      refine ⟨len,fun n x y hx hy => ?_⟩
      cases n with
      | zero => cases hx; cases hy; exact h
      | succ n => exact each n x y hx hy
    · rintro ⟨len,each⟩
      exact ⟨each 0 a b rfl rfl,len,fun n => each (n+1)⟩

/-- Where the image has pointers to functions of a type. -/
def slots (x : Seen) (type : Nat) : List Nat :=
  (x.view.sections.toList.filter (·.type == type)).flatMap fun s => (List.range (s.size/8)).map (s.address+8*·)

/-- **Tables that stay as they are.** The layout puts them one after the other, with nothing in between, and dyld fills in what each entry asks for. -/
theorem kept_right {l : Link} {x : Seen} {im : Image} {type : Nat} (old : type = 9 → x.view.initializers = #[]) (size : (l.runs type).length = (slots x type).length)
    (each : ∀ (n : Nat) f z, (l.runs type)[n]? = some f → (slots x type)[n]? = some z → x.words z ∈ l.starts x im f) :
    Link.Along (fun f ws => ws ∈ l.starts x im f) (l.runs type) (Link.called x type) := by
  have called : Link.called x type = (slots x type).map x.words := by
    unfold Link.called
    have : (if (type == 9) = true then x.view.initializers.toList.map fun a => [(0,Word.here a 0)] else []) = ([] : List Words) := by
      split
      · rename_i h; rw [old (by simpa using h)]; rfl
      · rfl
    rw [this]
    simp [slots,List.map_flatMap,Function.comp_def]
  rw [called]
  refine along_iff.mpr ⟨by simpa using size,fun n f ws at_ there => ?_⟩
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans there)
  exact each n f z at_ hz
#print axioms kept_right

/-- An entry of a table that became offsets: a pointer to a symbol, without an addend. -/
structure Bare (l : Link) (f : Piece × Nat × Fixup) (r : Referent) : Prop where
  symbol : ∃ k, f.2.2.target = .symbol k ∧ r = l.job.resolved.referent f.2.1 k
  alone : f.2.2.kind.minus = none
  addend : f.2.2.addend = 0
  stored : field f.1.data f.2.2.offset 8 = .ok 0

/-- **Tables of offsets.** Each leads to its function, directly or through a stub. -/
theorem offsets_right {l : Link} {x : Seen} {im : Image} (none_ : slots x 9 = [])
    {fs : List (Referent × Nat)} (size : (l.runs 9).length = fs.length) (is : x.view.initializers.toList = fs.map (·.2))
    (each : ∀ (n : Nat) f r, (l.runs 9)[n]? = some f → fs[n]? = some r → Bare l f r.1 ∧ l.Leads x im r.1 3 r.2) :
    Link.Along (fun f ws => ws ∈ l.starts x im f ∨ l.Through x im f ws) (l.runs 9) (Link.called x 9) := by
  have called : Link.called x 9 = fs.map fun r => [(0,Word.here r.2 0)] := by
    have : ((x.view.sections.toList.filter (·.type == 9)).flatMap fun s => (List.range (s.size/8)).map fun k => x.words (s.address+8*k)) =
        (slots x 9).map x.words := by simp [slots,List.map_flatMap,Function.comp_def]
    simp only [Link.called,this,none_,is]
    simp [Function.comp_def]
  rw [called]
  refine along_iff.mpr ⟨by simpa using size,fun n f ws at_ there => .inr ?_⟩
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans there)
  obtain ⟨⟨⟨k,target,ref⟩,alone,addend,stored⟩,leads⟩ := each n f r at_ hr
  refine ⟨addend,by rw [stored]; rfl,k,by simp [Link.symbolOf,target,alone],ref ▸ leads⟩
#print axioms offsets_right

/-- **What a reader finds in `__init_offsets`**, if it holds how far each address of `fs` is from the header. -/
theorem offsets_read {b : ByteArray} {v : View} {s : MachoLink.OutputSection} {fs : List Nat} (one : v.sections.toList.filter (·.type == 0x16) = [s])
    (size : s.size = 4*fs.length) (fits : s.offset+s.size ≤ b.size)
    (holds : ∀ (n a : Nat), fs[n]? = some a → v.base ≤ a ∧ field b (s.offset+4*n) 4 = .ok (a-v.base)) : Image.offsets b v = .ok fs := by
  have each : (List.range fs.length).mapM (fun i => do return v.base+(← field b (s.offset+4*i) 4)) = (.ok fs : Result (List Nat)) := by
    have go : ∀ (l : List Nat) (n : Nat), (∀ (k a : Nat), l[k]? = some a → fs[n+k]? = some a) →
        (List.range' n l.length).mapM (fun i => do return v.base+(← field b (s.offset+4*i) 4)) = (.ok l : Result (List Nat)) := by
      intro l
      induction l with
      | nil => intro n _; rfl
      | cons a l ih =>
        intro n at_
        obtain ⟨le,stored⟩ := holds n a (at_ 0 a rfl)
        rw [List.length_cons,List.range'_succ,List.mapM_cons,stored,ih (n+1) fun k a' h => by
          have := at_ (k+1) a' h
          rwa [show n+(k+1) = n+1+k by omega] at this]
        show (.ok ((v.base+(a-v.base)) :: l) : Result (List Nat)) = _
        rw [Nat.add_sub_cancel' le]
    rw [List.range_eq_range']
    exact go fs 0 fun k a h => by rwa [Nat.zero_add]
  have fine : (s.size%4 = 0 && s.offset+s.size ≤ b.size) = true := by simp [size]; omega
  unfold Image.offsets
  rw [one]
  simp only [List.mapM_cons,List.mapM_nil,fine,show s.size/4 = fs.length by omega]
  erw [each]
  simp [require,bind,Except.bind,pure,Except.pure]
#print axioms offsets_read

end MachoLink.Bald
