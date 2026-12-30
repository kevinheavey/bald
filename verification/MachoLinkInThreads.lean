import MachoLinkInPiece

/-! Thread-local descriptors. A linker can fill in their third word like any pointer, and then turn the address into an offset in the initial data. The claim asks for
the offset at once. -/
namespace MachoLink.InPlace
open CoreLink MachoLink.Reloc MachoLink.Meaning

/-- A patch has the byte at `j`. -/
def Patch.On (p : Reloc.Patch) (j : Nat) : Prop := p.offset ≤ j ∧ j < p.offset+p.width

instance (p : Reloc.Patch) (j : Nat) : Decidable (Patch.On p j) := inferInstanceAs (Decidable (_ ∧ _))

private abbrev puts (ps : List Reloc.Patch) (d : ByteArray) : Result ByteArray := ps.foldlM (fun b p => CoreLink.Patch.put b p.offset (le p.width p.value)) d

private theorem put_at {b c x : ByteArray} {p : Nat} (ok : CoreLink.Patch.put b p x = .ok c) (j : Nat) :
    c.data[j]? = if p ≤ j ∧ j < p+x.size then x.data[j-p]? else b.data[j]? := by
  obtain ⟨size,room,here,out⟩ := CoreLink.Patch.put_exact ok
  split
  · rename_i h
    have get := congrArg (fun d : ByteArray => d.data[j-p]?) here
    simp only [ByteArray.data_extract,Array.getElem?_extract] at get
    have sc : c.data.size = b.size := size
    rw [ite_eq_left (by omega),show p+(j-p) = j by omega] at get
    exact get
  · exact out j (by omega)

/-- **Patches that share no byte**, one after the other. -/
theorem puts_bytes : ∀ {ps : List Reloc.Patch} {data : ByteArray}, (∀ p ∈ ps, p.offset+p.width ≤ data.size) → ps.Pairwise (fun p q => ∀ j, ¬(Patch.On p j ∧ Patch.On q j)) →
    ∃ d, puts ps data = .ok d ∧ d.size = data.size ∧ (∀ p ∈ ps, ∀ j, Patch.On p j → d.data[j]? = (le p.width p.value).data[j-p.offset]?) ∧
      ∀ j, (∀ p ∈ ps, ¬Patch.On p j) → d.data[j]? = data.data[j]?
  | [], data, _, _ => ⟨data,rfl,rfl,by simp,fun _ _ => rfl⟩
  | p :: ps, data, fits, apart => by
    rw [List.pairwise_cons] at apart
    have made : ∃ m, CoreLink.Patch.put data p.offset (le p.width p.value) = .ok m := by
      unfold CoreLink.Patch.put
      rw [ite_eq_left (by rw [le_size]; exact fits p (.head _))]
      exact ⟨_,rfl⟩
    obtain ⟨m,made⟩ := made
    have size := (CoreLink.Patch.put_exact made).1
    have get (j : Nat) : m.data[j]? = if Patch.On p j then (le p.width p.value).data[j-p.offset]? else data.data[j]? := by
      have := put_at made j
      rw [le_size] at this; exact this
    obtain ⟨d,run,dsize,on,off⟩ := puts_bytes (ps := ps) (data := m) (fun q mem => size ▸ fits q (.tail _ mem)) apart.2
    refine ⟨d,?_,dsize.trans size,fun q mem j h => ?_,fun j h => ?_⟩
    · rw [puts,List.foldlM_cons,made]; exact run
    · cases mem with
      | head =>
        rw [off j fun q mem at_ => apart.1 q mem j ⟨h,at_⟩,get,ite_eq_left h]
      | tail _ mem => exact on q mem j h
    · rw [off j fun q mem => h q (.tail _ mem),get,ite_eq_right (h p (.head _))]

/-- What an output has the byte at `j` for. -/
def Covers (o : Reloc.Output) (j : Nat) : Prop := match o with
  | .store ps => ∃ p ∈ ps, Patch.On p j
  | .pointer p => p.offset ≤ j ∧ j < p.offset+8

/-- The offset that the claim wants in a descriptor, in place of a pointer into the template from `first` to `last`. -/
def lowered (first last : Int) : Reloc.Output → Reloc.Output
  | .pointer ⟨at_,.here a,auth⟩ => if first ≤ a ∧ a ≤ last then .store [⟨at_,8,((a-first)%2^64).toNat⟩] else .pointer ⟨at_,.here a,auth⟩
  | o => o

variable {first last : Int}

theorem lowered_covers (o : Reloc.Output) (j : Nat) : Covers (lowered first last o) j ↔ Covers o j := by
  unfold lowered
  split
  · split
    · simp [Covers,Patch.On]
    · rfl
  · rfl

private theorem puts_fits : ∀ {ps : List Reloc.Patch} {data d : ByteArray}, puts ps data = .ok d → ∀ p ∈ ps, p.offset+p.width ≤ data.size
  | p :: ps, data, d, ok, q, mem => by
    rw [puts,List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    obtain ⟨size,room,_⟩ := CoreLink.Patch.put_exact one
    cases mem with
    | head => rw [le_size] at room; exact room
    | tail _ mem => exact size ▸ puts_fits more q mem

private theorem patches_apart : ∀ {outs : List Reloc.Output}, outs.Pairwise (fun o o' => ∀ j, ¬(Covers o j ∧ Covers o' j)) →
    (∀ ps, .store ps ∈ outs → ps.Pairwise fun p q => ∀ j, ¬(Patch.On p j ∧ Patch.On q j)) → (patches outs).Pairwise fun p q => ∀ j, ¬(Patch.On p j ∧ Patch.On q j)
  | [], _, _ => .nil
  | o :: outs, apart, own => by
    rw [List.pairwise_cons] at apart
    have more := patches_apart apart.2 fun ps mem => own ps (.tail _ mem)
    cases o with
    | pointer _ => exact more
    | store ps =>
      change (ps++patches outs).Pairwise _
      refine List.pairwise_append.mpr ⟨own ps (.head _),more,fun p mem q mem' j h => ?_⟩
      obtain ⟨o',mo,on⟩ := List.mem_flatMap.mp mem'
      cases o' with
      | pointer _ => simp at on
      | store qs => exact apart.1 _ mo j ⟨⟨p,mem,h.1⟩,q,on,h.2⟩

private theorem mem_patches {outs : List Reloc.Output} {p : Reloc.Patch} : p ∈ patches outs ↔ ∃ ps, .store ps ∈ outs ∧ p ∈ ps := by
  constructor
  · intro mem
    obtain ⟨o,mo,on⟩ := List.mem_flatMap.mp mem
    cases o with
    | pointer _ => simp at on
    | store ps => exact ⟨ps,mo,on⟩
  · rintro ⟨ps,mo,on⟩; exact List.mem_flatMap.mpr ⟨_,mo,on⟩

private theorem one_covers : ∀ {outs : List Reloc.Output}, outs.Pairwise (fun o o' => ∀ j, ¬(Covers o j ∧ Covers o' j)) → ∀ {o o' : Reloc.Output}, o ∈ outs → o' ∈ outs →
    ∀ {j : Nat}, Covers o j → Covers o' j → o = o'
  | x :: outs, apart, o, o', mo, mo', j, c, c' => by
    rw [List.pairwise_cons] at apart
    cases mo with
    | head =>
      cases mo' with
      | head => rfl
      | tail _ mo' => exact absurd ⟨c,c'⟩ (apart.1 _ mo' j)
    | tail _ mo =>
      cases mo' with
      | head => exact absurd ⟨c',c⟩ (apart.1 _ mo j)
      | tail _ mo' => exact one_covers apart.2 mo mo' c c'

/-- An address in the template that a field got. -/
def Inner (first last : Int) (outs : List Reloc.Output) (at_ : Nat) (a : Int) : Prop := ∃ auth, .pointer ⟨at_,.here a,auth⟩ ∈ outs ∧ first ≤ a ∧ a ≤ last

private theorem mem_lowered {outs : List Reloc.Output} {o : Reloc.Output} : o ∈ outs.map (lowered first last) ↔
    (o ∈ outs ∧ ∀ at_ a auth, o = .pointer ⟨at_,.here a,auth⟩ → ¬(first ≤ a ∧ a ≤ last)) ∨ ∃ at_ a, Inner first last outs at_ a ∧ o = .store [⟨at_,8,((a-first)%2^64).toNat⟩] := by
  constructor
  · intro mem
    obtain ⟨o',from_,rfl⟩ := List.mem_map.mp mem
    unfold lowered
    split
    · split
      · rename_i h; exact .inr ⟨_,_,⟨_,from_,h⟩,rfl⟩
      · rename_i h; exact .inl ⟨from_,fun _ _ _ e => by cases e; exact h⟩
    · rename_i no; exact .inl ⟨from_,fun _ _ _ e => (no _ _ _ e).elim⟩
  · rintro (⟨mem,no⟩ | ⟨at_,a,⟨auth,mem,h⟩,rfl⟩)
    · refine List.mem_map.mpr ⟨o,mem,?_⟩
      unfold lowered
      split
      · rename_i at_ a auth; rw [ite_eq_right (no _ _ _ rfl)]
      · rfl
    · exact List.mem_map.mpr ⟨_,mem,by simp only [lowered,h,and_self,ite_true]⟩

/-- **The third word of each descriptor**, once a linker has made offsets of the addresses. -/
theorem After.lowered {data now next : ByteArray} {outs : List Reloc.Output} (h : After data outs now)
    (apart : outs.Pairwise fun o o' => ∀ j, ¬(Covers o j ∧ Covers o' j)) (own : ∀ ps, .store ps ∈ outs → ps.Pairwise fun p q => ∀ j, ¬(Patch.On p j ∧ Patch.On q j))
    (size : next.size = now.size) (offsets : ∀ at_ a, Inner first last outs at_ a → ∀ j, at_ ≤ j → j < at_+8 → next.data[j]? = (le 8 ((a-first)%2^64).toNat).data[j-at_]?)
    (rest : ∀ j, (∀ at_ a, Inner first last outs at_ a → ¬(at_ ≤ j ∧ j < at_+8)) → next.data[j]? = now.data[j]?) : After data (outs.map (InPlace.lowered first last)) next := by
  obtain ⟨⟨d,made,dsize,same⟩,pointers⟩ := h
  have fits := puts_fits made
  obtain ⟨d0,made0,size0,on0,off0⟩ := puts_bytes fits (patches_apart apart own)
  cases Except.ok.inj (made0.symm.trans made)
  have nsize : now.size = data.size := dsize.trans size0
  have apart' : (outs.map (InPlace.lowered first last)).Pairwise fun o o' => ∀ j, ¬(Covers o j ∧ Covers o' j) :=
    List.pairwise_map.mpr (apart.imp fun h j c => h j ⟨(lowered_covers _ j).mp c.1,(lowered_covers _ j).mp c.2⟩)
  have own' : ∀ ps, .store ps ∈ outs.map (InPlace.lowered first last) → ps.Pairwise fun p q => ∀ j, ¬(Patch.On p j ∧ Patch.On q j) := by
    intro ps mem
    rcases mem_lowered.mp mem with ⟨mem,_⟩ | ⟨_,_,_,e⟩
    · exact own ps mem
    · cases e; exact List.pairwise_singleton _ _
  have fits' : ∀ p ∈ patches (outs.map (InPlace.lowered first last)), p.offset+p.width ≤ data.size := by
    intro p mem
    obtain ⟨ps,listed,on⟩ := mem_patches.mp mem
    rcases mem_lowered.mp listed with ⟨old,_⟩ | ⟨at_,a,⟨auth,old,_⟩,e⟩
    · exact fits p (mem_patches.mpr ⟨ps,old,on⟩)
    · cases e; cases List.mem_singleton.mp on; exact nsize ▸ (pointers _ old).1
  obtain ⟨d',made',size',on',off'⟩ := puts_bytes fits' (patches_apart apart' own')
  -- Two outputs that have a byte are one.
  have sole {o o' : Reloc.Output} (mo : o ∈ outs) (mo' : o' ∈ outs) {j : Nat} (c : Covers o j) (c' : Covers o' j) : o = o' := by
    exact one_covers apart mo mo' c c'
  refine ⟨⟨d',made',by omega,fun j free => ?_⟩,fun p mem => ?_⟩
  · by_cases inner : ∃ at_ a, Inner first last outs at_ a ∧ at_ ≤ j ∧ j < at_+8
    · obtain ⟨at_,a,i,lo,hi⟩ := inner
      rw [offsets at_ a i j lo hi]
      exact (on' ⟨at_,8,((a-first)%2^64).toNat⟩ (mem_patches.mpr ⟨_,mem_lowered.mpr (.inr ⟨at_,a,i,rfl⟩),.head _⟩) j ⟨lo,hi⟩).symm
    · have none_ : ∀ at_ a, Inner first last outs at_ a → ¬(at_ ≤ j ∧ j < at_+8) := fun at_ a i h => inner ⟨at_,a,i,h⟩
      have free_ : ∀ o ∈ filled outs, j < o ∨ o+8 ≤ j := by
        intro o mem
        obtain ⟨y,my,e⟩ := List.mem_filterMap.mp mem
        cases y with
        | store _ => cases e
        | pointer p =>
          cases e
          by_cases low : ∃ a, p.to = .here a ∧ first ≤ a ∧ a ≤ last
          · obtain ⟨a,to,h⟩ := low
            have := none_ p.offset a ⟨p.auth,by rw [← to]; exact my,h⟩
            omega
          · refine free p.offset (List.mem_filterMap.mpr ⟨.pointer p,mem_lowered.mpr (.inl ⟨my,fun _ a _ e h => ?_⟩),rfl⟩)
            cases e; exact low ⟨a,rfl,h⟩
      rw [rest j none_,same j free_]
      by_cases on : ∃ p ∈ patches outs, Patch.On p j
      · obtain ⟨p,mem,at_⟩ := on
        obtain ⟨ps,mps,mp⟩ := mem_patches.mp mem
        rw [on0 p mem j at_,on' p (mem_patches.mpr ⟨ps,mem_lowered.mpr (.inl ⟨mps,nofun⟩),mp⟩) j at_]
      · rw [off0 j fun p mem at_ => on ⟨p,mem,at_⟩,off' j fun p mem at_ => ?_]
        obtain ⟨ps,mps,mp⟩ := mem_patches.mp mem
        rcases mem_lowered.mp mps with ⟨mps,_⟩ | ⟨at_',a,i,e⟩
        · exact on ⟨p,mem_patches.mpr ⟨ps,mps,mp⟩,at_⟩
        · cases e; cases List.mem_singleton.mp mp; exact none_ _ _ i at_
  · rcases mem_lowered.mp mem with ⟨mem,no⟩ | ⟨_,_,_,e⟩
    · obtain ⟨room,holds⟩ := pointers p mem
      refine ⟨size ▸ room,fun a to => ?_⟩
      rw [← holds a to]
      refine field_same size fun j lo hi => rest j fun at_ a' i h => ?_
      obtain ⟨auth,mem',inner⟩ := i
      cases sole mem mem' (j := j) ⟨lo,hi⟩ h
      exact no _ _ _ rfl inner
    · cases e

/-! ## What the claim wants of a descriptor -/

variable {c : Context} {s : Site} {f : Fixup}

/-- The aim doesn't depend on where the initial data is. -/
theorem aim_template (t : Option (Int × Int)) (stored : Nat) : aim c { s with template := t } f stored = aim c s f stored := rfl

/-- **The claim's output for a field of a descriptor** is what it would be elsewhere, but for an address in the initial data. -/
theorem apply_lowered (slides : c.slides = true) (none_ : s.template = none) (plain : f.kind.code ≠ 11) {data : ByteArray} {o : Reloc.Output} (ok : apply c s f data = .ok o) :
    apply c { s with template := some (first,last) } f data = .ok (lowered first last o) := by
  obtain ⟨_,legal_,ok⟩ := bind_ok.mp ok
  obtain ⟨stored,held,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨r,a⟩,aims,ok⟩ := bind_ok.mp ok
  obtain ⟨_,width,ok⟩ := bind_ok.mp ok
  refine bind_ok.mpr ⟨_,legal_,bind_ok.mpr ⟨stored,held,bind_ok.mpr ⟨(r,a),aims,bind_ok.mpr ⟨_,width,?_⟩⟩⟩⟩
  have unsigned : (c.arch == .arm64e && f.kind.code == 11) = false := by simp [plain]
  have stores {form : Form} {v : Int} {direct : Bool} {o : Reloc.Output} (ok : store c s f data form stored v direct = .ok o) :
      store c { s with template := some (first,last) } f data form stored v direct = .ok (lowered first last o) := by
    have same : lowered first last o = o := by
      unfold store at ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      split at ok
      · obtain ⟨_,_,ok⟩ := bind_ok.mp ok; cases ok; rfl
      · cases ok; rfl
    rw [same]; exact ok
  unfold emit at ok ⊢
  dsimp only at ok ⊢
  rw [unsigned] at ok ⊢
  cases a with
  | bound i addend =>
    obtain ⟨_,eight,ok⟩ := bind_ok.mp ok
    cases ok
    exact bind_ok.mpr ⟨_,eight,rfl⟩
  | constant v =>
    obtain ⟨_,p,ok⟩ := bind_ok.mp ok
    obtain ⟨_,q,ok⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨_,p,bind_ok.mpr ⟨_,q,stores ok⟩⟩
  | address v direct =>
    cases form : r.form with
    | number w =>
      rw [form] at ok
      have outside : s.within v = none := by unfold Site.within; rw [none_]; rfl
      simp only [outside,slides,Bool.true_or,ite_true] at ok ⊢
      obtain ⟨_,eight,ok⟩ := bind_ok.mp ok
      cases ok
      have w8 : w = 8 := by simpa using require_ok.mp eight
      subst w8
      by_cases h : first ≤ v ∧ v ≤ last
      · have inner : Site.within { s with template := some (first,last) } v = some (v-first) := by simp [Site.within,h]
        rw [inner]
        dsimp only
        have : lowered first last (.pointer ⟨f.offset,.here v,none⟩) = .store [⟨f.offset,8,((v-first)%2^64).toNat⟩] := by simp only [lowered,h,and_self,ite_true]
        simp only [Bool.false_eq_true,ite_false]
        rw [this]
        rfl
      · have inner : Site.within { s with template := some (first,last) } v = none := by simp only [Site.within,Option.bind_some,h,ite_false]
        rw [inner]
        dsimp only
        have : lowered first last (.pointer ⟨f.offset,.here v,none⟩) = .pointer ⟨f.offset,.here v,none⟩ := by simp only [lowered,h,ite_false]
        simp only [Bool.false_eq_true,ite_false]
        rw [this]
        rfl
    | _ => rw [form] at ok; exact stores ok

#print axioms After.lowered
#print axioms apply_lowered

end MachoLink.InPlace
