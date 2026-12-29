import LoopRounds
import MachoHintGroups
import MachoLinkHintBytes

/-! `bald_macho_loh` carries out the optimization hints of an object as the claim about whole links allows (`Loosened`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_loh MachoHintGroups
open MachoLink.Meaning
namespace MachoHints
-- Some rewrites below are used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Hint := bald_macho_read.hints.MachoLoh

/-- What `carry_out` needs of the image. `words` are the instructions of an object by their addresses in it, and `At` says which
instruction a place is. `cell` knows the cells of the image that hold an address of the image. `Fine` holds from the start and stays so. -/
structure Lawful {C : Type} (code : Code C) (Fine : C → Prop) (words : C → Nat → Nat) (areas : Area → Prop) (cell : Nat → Option Int)
    (At : Place → Area → Nat → Prop) : Prop where
  at_ : ∀ {p q a}, At p q a → areas q ∧ q.Has a ∧ p.pc.val = q.address a ∧ p.pc.val < 2^62
  /-- The places of a hint are in one piece, and finding them changes nothing. -/
  locate : ∀ x (args : Std.Array Std.U64 3#usize) three, Fine x → ∃ o x', code.locate x args three = ok (o,x') ∧ Fine x' ∧ words x' = words x ∧
    ∀ ps, o = some ps → ∃ q, At ps.first q args.val[0]!.val ∧ At ps.second q args.val[1]!.val ∧ ps.third.isSome = three ∧
      ∀ p, ps.third = some p → At p q args.val[2]!.val
  word : ∀ x {p q a}, Fine x → At p q a → ∃ w, code.word x p = ok w ∧ w.val = words x a
  put : ∀ x {p q a} w, Fine x → At p q a → ∃ x', code.put x p w = ok x' ∧ Fine x' ∧ words x' = fun b => if b = a then w.val else words x b
  pointer : ∀ x slot, Fine x → ∃ o, code.pointer x slot = ok o ∧ ∀ t, o = some t → slot.val < 2^62 ∧ cell slot.val = some (t.val : Int)

/-- Whether a kind of hint is about three instructions. -/
def three (kind : Nat) : Bool := 3 ≤ kind && kind ≤ 6

/-- A hint as the claim has it. -/
def told (kind : Std.U8) (args : Std.Array Std.U64 3#usize) : Nat × List Nat :=
  (kind.val,if three kind.val then [args.val[0]!.val,args.val[1]!.val,args.val[2]!.val] else [args.val[0]!.val,args.val[1]!.val])

private theorem further {q : Area} {a b : Nat} (ha : q.Has a) (hb : q.Has b) (h : q.address a < q.address b) : a < b := by
  have := ha.1; have := hb.1
  unfold Area.address at h; omega

section
variable {C : Type} {code : Code C} {Fine : C → Prop} {words : C → Nat → Nat} {areas : Area → Prop} {cell : Nat → Option Int} {At : Place → Area → Nat → Prop}

/-- The address that `adrp` and `add`, or `adrp` and a load from the GOT, give. -/
theorem got_target_is (law : Lawful code Fine words areas cell At) (x : C) (fine : Fine x) (v w : Std.U32) (pc : Std.U64) (low : pc.val < 2^62) :
    ∃ o, got_target code x v pc w = ok o ∧ ∀ r t, o = some (r,t) → r.val < 32 ∧ ∃ a : Int, Is t a ∧ ∀ b, Makes cell pc.val b v.val w.val r.val a := by
  obtain ⟨o,run,o_is⟩ := adrp_add v w pc low
  unfold got_target
  rw [run]
  cases o with
  | some p =>
    refine ⟨some p,by simp only [bind_ok],fun r t h => ?_⟩
    obtain ⟨a,is,_,_,small,_,_,old⟩ := o_is r t h
    exact ⟨by omega,a,is,old cell⟩
  | none =>
  obtain ⟨o,run,o_is⟩ := MachoHintWords.got_slot_is v w pc
  simp only [bind_ok,run]
  cases o with
  | none => exact ⟨none,by simp only [bind_ok,MachoHintWords.branch_none,MachoHintWords.leave_none],by simp⟩
  | some p =>
  obtain ⟨r,slot⟩ := p
  obtain ⟨page,not_,reg,load,base,dest,k,sum⟩ := o_is r slot rfl
  obtain ⟨o,run,o_is⟩ := law.pointer x slot fine
  simp only [bind_ok,MachoHintWords.branch_some]
  change ∃ o, Std.bind (code.pointer x slot) _ = ok o ∧ _
  rw [run]
  cases o with
  | none => exact ⟨none,by simp only [bind_ok,MachoHintWords.branch_none,MachoHintWords.leave_none],by simp⟩
  | some t =>
  refine ⟨_,by simp only [bind_ok,MachoHintWords.branch_some]; rfl,?_⟩
  rintro _ _ ⟨⟩
  obtain ⟨small,holds⟩ := o_is t rfl
  refine ⟨by omega,t.val,fun _ => rfl,fun b => ?_⟩
  have far_lt : -2^20 ≤ far v.val ∧ far v.val < 2^20 := ⟨BitVec.le_toInt _,BitVec.toInt_lt⟩
  have : MachoLink.Image.bits w.val 10 12 < 4096 := Nat.mod_lt _ (by decide)
  rw [reg]
  refine makes_load page load not_ base dest (slot := slot.val) ?_ holds
  rw [MachoLink.Reloc.pageOf] at *; omega

/-- Two or three words that are put in place of others with the same effect. -/
private theorem two (law : Lawful code Fine words areas cell At) (x : C) (fine : Fine x) {p p' : Place} {q a b} (h : At p q a) (h' : At p' q b) (lt : p.pc.val < p'.pc.val)
    {kind : Nat} (group : kind ≠ 1) {v w v' w' : Std.U32} (is : v.val = words x a) (is' : w.val = words x b)
    (same : Same cell [(p.pc.val,v'.val),(p'.pc.val,w'.val)] [(p.pc.val,v.val),(p'.pc.val,w.val)]) :
    ∃ x', (do let x ← code.put x p v'; let x ← code.put x p' w'; ok (true,x)) = ok (true,x') ∧ Fine x' ∧ Act cell areas (kind,[a,b]) (words x) (words x') := by
  obtain ⟨y,run,fine,y_is⟩ := law.put x v' fine h
  obtain ⟨z,run',fine,z_is⟩ := law.put y w' fine h'
  obtain ⟨piece,has,pc,_⟩ := law.at_ h
  obtain ⟨_,has',pc',_⟩ := law.at_ h'
  have ab := further has has' (by rw [← pc,← pc']; exact lt)
  refine ⟨z,by simp only [run,bind_ok,run'],fine,.group piece (by simp [has,has']) (by simpa [isPages] using group) (fun c hc => ?_) ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hc
    rw [z_is,y_is]; simp [hc]
  · simp only [List.map_cons,List.map_nil,z_is,y_is,ite_true,show a ≠ b by omega,ite_false,← pc,← pc',← is,← is']
    exact same

private theorem three_ (law : Lawful code Fine words areas cell At) (x : C) (fine : Fine x) {p p' p'' : Place} {q a b c} (h : At p q a) (h' : At p' q b) (h'' : At p'' q c)
    (lt : p.pc.val < p'.pc.val) (lt' : p'.pc.val < p''.pc.val) {kind : Nat} (group : kind ≠ 1) {u v w u' v' w' : Std.U32}
    (is : u.val = words x a) (is' : v.val = words x b) (is'' : w.val = words x c)
    (same : Same cell [(p.pc.val,u'.val),(p'.pc.val,v'.val),(p''.pc.val,w'.val)] [(p.pc.val,u.val),(p'.pc.val,v.val),(p''.pc.val,w.val)]) :
    ∃ x', (do let x ← code.put x p u'; let x ← code.put x p' v'; let x ← code.put x p'' w'; ok (true,x)) = ok (true,x') ∧ Fine x' ∧
      Act cell areas (kind,[a,b,c]) (words x) (words x') := by
  obtain ⟨y,run,fine,y_is⟩ := law.put x u' fine h
  obtain ⟨z,run',fine,z_is⟩ := law.put y v' fine h'
  obtain ⟨t,run'',fine,t_is⟩ := law.put z w' fine h''
  obtain ⟨piece,has,pc,_⟩ := law.at_ h
  obtain ⟨_,has',pc',_⟩ := law.at_ h'
  obtain ⟨_,has'',pc'',_⟩ := law.at_ h''
  have ab := further has has' (by rw [← pc,← pc']; exact lt)
  have bc := further has' has'' (by rw [← pc',← pc'']; exact lt')
  refine ⟨t,by simp only [run,bind_ok,run',run''],fine,.group piece (by simp [has,has',has'']) (by simpa [isPages] using group) (fun d hd => ?_) ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hd
    rw [t_is,z_is,y_is]; simp [hd]
  · simp only [List.map_cons,List.map_nil,t_is,z_is,y_is,ite_true,show a ≠ b by omega,show a ≠ c by omega,show b ≠ c by omega,ite_false,
      ← pc,← pc',← pc'',← is,← is',← is'']
    exact same

private theorem kinds : bald_macho_types.LOH_ARM64_ADRP_ADRP = 1#u8 ∧ bald_macho_types.LOH_ARM64_ADRP_LDR = 2#u8 ∧
    bald_macho_types.LOH_ARM64_ADRP_ADD_LDR = 3#u8 ∧ bald_macho_types.LOH_ARM64_ADRP_LDR_GOT_LDR = 4#u8 ∧
    bald_macho_types.LOH_ARM64_ADRP_ADD_STR = 5#u8 ∧ bald_macho_types.LOH_ARM64_ADRP_LDR_GOT_STR = 6#u8 ∧
    bald_macho_types.LOH_ARM64_ADRP_ADD = 7#u8 ∧ bald_macho_types.LOH_ARM64_ADRP_LDR_GOT = 8#u8 := by
  simp only [global_simps,and_self]

theorem has_three_is (kind : Std.U8) : has_three kind = ok (three kind.val) := by
  obtain ⟨_,_,k3,k4,k5,k6,_,_⟩ := kinds
  have is : ∀ n : Std.U8, kind = n ↔ kind.val = n.val := fun n => ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
  simp only [has_three,needs_load,k3,k4,k5,k6,is]
  change (do let b ← (if kind.val = 3 then ok true else ok (decide (kind.val = 4)) : Result Bool); if b = true then ok true else
    if kind.val = 5 then ok true else ok (decide (kind.val = 6))) = _
  generalize kind.val = n
  by_cases h : n < 7
  · interval_cases n <;> simp [three]
  · simp [three,show n ≠ 3 by omega,show n ≠ 4 by omega,show n ≠ 5 by omega,show n ≠ 6 by omega]; omega

/-- What a hint does to an object: its other instructions stay, and those that it names do the same as before. -/
private def Good (Fine : C → Prop) (words : C → Nat → Nat) (areas : Area → Prop) (cell : Nat → Option Int) (x : C) (h : Nat × List Nat)
    (r : Result (Bool × C)) : Prop := ∃ b y, r = ok (b,y) ∧ Fine y ∧ Act cell areas h (words x) (words y)

private theorem stay {x y : C} {h : Nat × List Nat} (same : Fine y ∧ words y = words x) : Good Fine words areas cell x h (ok (false,y)) :=
  ⟨false,y,rfl,same.1,same.2 ▸ .keep⟩

private def putTwo (code : Code C) (y : C) (p p' : Place) (o : Option (Std.U32 × Std.U32)) : Result (Bool × C) :=
  match o with
  | none => ok (false,y)
  | some p1 => let (new_first,new_second) := p1; do
    let y2 ← code.put y p new_first
    let y3 ← code.put y2 p' new_second
    ok (true,y3)

private theorem end_two (law : Lawful code Fine words areas cell At) {x y : C} (same : Fine y ∧ words y = words x) {p p' : Place} {q a b} (h : At p q a)
    (h' : At p' q b) (lt : p.pc.val < p'.pc.val) {kind : Nat} (group : kind ≠ 1) {v w : Std.U32} (is : v.val = words y a) (is' : w.val = words y b)
    {o : Option (Std.U32 × Std.U32)} (good : ∀ v' w', o = some (v',w') →
      Same cell [(p.pc.val,v'.val),(p'.pc.val,w'.val)] [(p.pc.val,v.val),(p'.pc.val,w.val)]) :
    Good Fine words areas cell x (kind,[a,b]) (putTwo code y p p' o) := by
  cases o with
  | none => exact stay same
  | some r =>
    obtain ⟨v',w'⟩ := r
    obtain ⟨z,run,fine,act⟩ := two law y same.1 h h' lt group is is' (good v' w' rfl)
    exact ⟨true,z,run,fine,same.2 ▸ act⟩

private def putThree (code : Code C) (y : C) (p p' p'' : Place) (o : Option (Std.U32 × Std.U32 × Std.U32)) : Result (Bool × C) :=
  match o with
  | none => ok (false,y)
  | some t => let (new_first,new_second,new_third) := t; do
    let y2 ← code.put y p new_first
    let y3 ← code.put y2 p' new_second
    let y4 ← code.put y3 p'' new_third
    ok (true,y4)

private theorem end_three (law : Lawful code Fine words areas cell At) {x y : C} (same : Fine y ∧ words y = words x) {p p' p'' : Place} {q a b c}
    (h : At p q a) (h' : At p' q b) (h'' : At p'' q c) (lt : p.pc.val < p'.pc.val) (lt' : p'.pc.val < p''.pc.val) {kind : Nat} (group : kind ≠ 1)
    {u v w : Std.U32} (is : u.val = words y a) (is' : v.val = words y b) (is'' : w.val = words y c)
    {o : Option (Std.U32 × Std.U32 × Std.U32)} (good : ∀ u' v' w', o = some (u',v',w') →
      Same cell [(p.pc.val,u'.val),(p'.pc.val,v'.val),(p''.pc.val,w'.val)] [(p.pc.val,u.val),(p'.pc.val,v.val),(p''.pc.val,w.val)]) :
    Good Fine words areas cell x (kind,[a,b,c]) (putThree code y p p' p'' o) := by
  cases o with
  | none => exact stay same
  | some r =>
    obtain ⟨u',v',w'⟩ := r
    obtain ⟨z,run,fine,act⟩ := three_ law y same.1 h h' h'' lt lt' group is is' is'' (good u' v' w' rfl)
    exact ⟨true,z,run,fine,same.2 ▸ act⟩

/-- One hint. -/
theorem carry_out_is (law : Lawful code Fine words areas cell At) (x : C) (fine : Fine x) (kind : Std.U8)
    (args : Std.Array Std.U64 3#usize) : ∃ b y, carry_out code x kind args = ok (b,y) ∧ Fine y ∧ Act cell areas (told kind args) (words x) (words y) := by
  change Good Fine words areas cell x (told kind args) (carry_out code x kind args)
  obtain ⟨k1,k2,k3,_,k5,_,k7,k8⟩ := kinds
  obtain ⟨o,y,run,fine,same,o_is⟩ := law.locate x args (three kind.val) fine
  have same := And.intro fine same
  unfold carry_out
  simp only [has_three_is,bind_ok,run,k1,k2,k3,k5,k7,k8]
  cases o with
  | none => exact stay same
  | some p =>
  obtain ⟨q,first,second,some_,third⟩ := o_is p rfl
  change Good Fine words areas cell x _ (if p.second.pc ≤ p.first.pc then _ else _)
  by_cases lt : p.second.pc ≤ p.first.pc
  · simp only [lt,ite_true]; exact stay same
  simp only [lt,ite_false]
  have lt : p.first.pc.val < p.second.pc.val := Nat.lt_of_not_le lt
  obtain ⟨_,has,pc,low⟩ := law.at_ first
  obtain ⟨piece,has',pc',low'⟩ := law.at_ second
  obtain ⟨v,read,v_is⟩ := law.word y fine first
  obtain ⟨w,read',w_is⟩ := law.word y fine second
  simp only [read,read',bind_ok]
  by_cases one : kind = 1#u8
  · obtain ⟨b,twice,b_is⟩ := MachoHintWords.same_page_is v w p.first.pc p.second.pc ⟨low,low'⟩
    simp only [one,ite_true,twice,bind_ok]
    cases b with
    | false => simp only [Bool.false_eq_true,ite_false]; exact stay same
    | true =>
      obtain ⟨page,page',reg,aim⟩ := b_is rfl
      obtain ⟨z,put,fine,z_is⟩ := law.put y NOP fine second
      refine ⟨true,z,by simp only [ite_true,put,bind_ok],fine,?_⟩
      rw [← same.2]
      refine .page piece has has' rfl rfl (further has has' (by rw [← pc,← pc']; exact lt)) (v_is ▸ page) (w_is ▸ page') (v_is ▸ w_is ▸ reg) ?_ ?_ ?_
      · rw [← v_is,← w_is,← pc,← pc']; exact congrArg some aim
      · rw [z_is]; simp only [ite_true]; unfold NOP; rfl
      · intro c hc; exact (congrFun z_is c).trans (ite_eq_right hc)
  have one' : kind.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq e)
  simp only [one,ite_false]
  cases e : p.third with
  | none =>
    have : three kind.val = false := by rw [← some_,e]; rfl
    simp only [told,this,Bool.false_eq_true,ite_false]
    obtain ⟨o,add,add_is⟩ := short_adrp_add_same v w p.first.pc low
    obtain ⟨o2,ldr,ldr_is⟩ := short_adrp_ldr_same v w p.first.pc p.second.pc low low'
    obtain ⟨o3,got,got_is⟩ := got_target_is law y fine v w p.first.pc low
    by_cases seven : kind = 7#u8
    · simp only [seven,ite_true,add,bind_ok]
      exact end_two law same first second lt (kind := (7#u8 : Std.U8).val) (by decide) v_is w_is fun a b h => add_is a b h cell _
    simp only [seven,ite_false]
    by_cases deux : kind = 2#u8
    · simp only [deux,ite_true,ldr,bind_ok]
      exact end_two law same first second lt (kind := (2#u8 : Std.U8).val) (by decide) v_is w_is fun a b h => ldr_is a b h cell
    simp only [deux,ite_false]
    by_cases eight : kind = 8#u8
    · simp only [eight,ite_true,got,bind_ok]
      cases o3 with
      | none => exact stay same
      | some r =>
      obtain ⟨r,t⟩ := r
      obtain ⟨small,a,is,old⟩ := got_is r t rfl
      obtain ⟨o4,short,short_is⟩ := short_got_same r p.first.pc t low small is
      change Good Fine words areas cell x _ (do let new ← short_got p.first.pc r t; _)
      rw [short,bind_ok]
      refine end_two law same first second lt (kind := (8#u8 : Std.U8).val) (by decide) v_is w_is fun a b h => ?_
      have new := (short_is a b h cell p.second.pc.val).run
      exact ⟨by rw [new]; rfl,by rw [new,(old _).run]⟩
    · simp only [eight,ite_false]; exact stay same
  | some p'' =>
    have is_three : three kind.val = true := by rw [← some_,e]; rfl
    have third := third p'' e
    simp only [told,is_three,ite_true]
    by_cases lt' : p''.pc ≤ p.second.pc
    · simp only [lt',ite_true]; exact stay same
    simp only [lt',ite_false]
    have lt' : p.second.pc.val < p''.pc.val := Nat.lt_of_not_le lt'
    obtain ⟨_,_,_,low''⟩ := law.at_ third
    obtain ⟨m,read'',m_is⟩ := law.word y fine third
    obtain ⟨load,needs⟩ : ∃ b, needs_load kind = ok b := by
      unfold needs_load; split_ifs <;> exact ⟨_,rfl⟩
    simp only [read'',needs,bind_ok]
    obtain ⟨o,add,add_is⟩ := short_adrp_add_memory_same v w m p.first.pc p''.pc load low low''
    simp only [add,bind_ok]
    have added := end_three law same first second third lt lt' one' v_is w_is m_is fun a b c h => add_is a b c h cell p.second.pc.val
    by_cases trois : kind = 3#u8
    · simp only [trois,ite_true] at added ⊢; exact added
    simp only [trois,ite_false]
    by_cases cinq : kind = 5#u8
    · simp only [cinq,ite_true] at added ⊢; exact added
    simp only [cinq,ite_false]
    obtain ⟨o3,got,got_is⟩ := got_target_is law y fine v w p.first.pc low
    simp only [got,bind_ok]
    cases o3 with
    | none => exact stay same
    | some r =>
    obtain ⟨r,t⟩ := r
    obtain ⟨small,a,is,old⟩ := got_is r t rfl
    obtain ⟨o4,short,short_is⟩ := short_got_memory_same r v w m p.first.pc t p''.pc load low low'' small is
    change Good Fine words areas cell x _ (do let new ← short_got_memory p.first.pc r t m p''.pc load; _)
    rw [short,bind_ok]
    exact end_three law same first second third lt lt' one' v_is w_is m_is fun a b c h => short_is a b c h cell p.second.pc.val (old _)

private theorem isPages_told (kind : Std.U8) (args) : isPages (told kind args) = decide (kind = 1#u8) := by
  have : kind = 1#u8 ↔ kind.val = 1 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  rw [isPages,told]; simp only [this]; rfl

/-- One pass over the hints: those about pages, or the others. -/
theorem pass (law : Lawful code Fine words areas cell At) (hints : Slice Hint) (pages : Bool) : ∀ (n i : Nat), hints.val.length-i = n → ∀ (x : C) (k : Std.Usize),
    Fine x → k.val+n ≤ Std.Usize.max → ∃ r y, carry_out_some_loop code ⟨hints,i⟩ x pages k = ok (r,y) ∧ r.val ≤ k.val+n ∧ Fine y ∧
      Acts cell areas (((hints.val.drop i).map fun h => told h.kind h.args).filter fun h => isPages h == pages) (words x) (words y)
  | 0, i, len, x, k, fine, _ => by
    have none_ : hints.val.drop i = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨k,x,LoopRounds.last ?_,by omega,fine,by rw [none_]; exact .none⟩
    simp only [carry_out_some_loop.body,LoopRounds.noItem hints i none_,bind_ok]; rfl
  | n+1, i, len, x, k, fine, room => by
    have inside : i < hints.val.length := by omega
    have cut : hints.val.drop i = hints.val[i] :: hints.val.drop (i+1) := List.drop_eq_getElem_cons inside
    obtain ⟨next,_,_⟩ := LoopRounds.item hints i _ _ cut
    rw [cut]
    generalize hints.val[i] = h at next
    have is := isPages_told h.kind h.args
    have body : ∃ y k', carry_out_some_loop.body code pages ⟨hints,i⟩ x k = ok (cont (⟨hints,i+1⟩,y,k')) ∧ k'.val ≤ k.val+1 ∧ Fine y ∧
        (if isPages (told h.kind h.args) == pages then Act cell areas (told h.kind h.args) (words x) (words y) else y = x) := by
      obtain ⟨k',sum,sum',k_is⟩ := Straight.plusSize k 1#usize (by change k.val+1 ≤ _; omega)
      have is_round : carry_out_some_loop.body code pages ⟨hints,i⟩ x k = if (h.kind = 1#u8) = (pages = true) then
          Std.bind (carry_out code x h.kind h.args) fun r => if r.1 = true then ok (cont (⟨hints,i+1⟩,r.2,k'))
            else ok (cont (⟨hints,i+1⟩,r.2,k)) else ok (cont (⟨hints,i+1⟩,x,k)) := by
        unfold carry_out_some_loop.body
        rw [next,kinds.1]; simp only [lift,sum,sum',bind_ok]; rfl
      rw [is_round]
      by_cases e : (h.kind = 1#u8) = (pages = true)
      · have e' : (isPages (told h.kind h.args) == pages) = true := by rw [is]; simp [e]
        obtain ⟨b,y,run,fine,act⟩ := carry_out_is law x fine h.kind h.args
        rw [ite_eq_left e,run,bind_ok,e']
        cases b with
        | false => exact ⟨y,k,rfl,by omega,fine,act⟩
        | true => exact ⟨y,k',rfl,by rw [k_is]; rfl,fine,act⟩
      · have e' : (isPages (told h.kind h.args) == pages) = false := by
          rw [is]; cases pages <;> by_cases k : h.kind = 1#u8 <;> simp_all
        rw [ite_eq_right e,e']
        exact ⟨x,k,rfl,by omega,fine,rfl⟩
    obtain ⟨y,k',round,le,fine,act⟩ := body
    obtain ⟨r,z,rest,le',fine,acts⟩ := pass law hints pages n (i+1) (by omega) y k' fine (by omega)
    refine ⟨r,z,(LoopRounds.more round).trans rest,by omega,fine,?_⟩
    rw [List.map_cons,List.filter_cons]
    split_ifs at act ⊢ with e
    · exact .more act acts
    · rw [act] at acts; exact acts

/-- **Bald carries out the hints of an object as the claim allows.** For each piece `q` of the object, the words after it are the words
before, but for groups with the same effect and repeated `adrp` (`Loosened`). `every` are the hints that the claim knows of the piece.
Those that Bald leaves out, since it doesn't know their kind, may not be about instructions of the others. -/
theorem hints_loosened (law : Lawful code Fine words areas cell At) (apart : ∀ p q, areas p → areas q → p = q ∨ ∀ a, p.Has a → ¬ q.Has a)
    (x : C) (fine : Fine x) (hints : Slice Hint) (few : 2*hints.val.length ≤ Std.Usize.max) : ∃ n y, carry_out_all code x hints = ok (n,y) ∧ Fine y ∧
      (∀ a, (∀ h ∈ hints.val, a ∉ (told h.kind h.args).2) → words y a = words x a) ∧ ∀ q, areas q → let mine := q.mine (hints.val.map fun h => told h.kind h.args)
        Separate (mine.filter fun h => !isPages h) → ∀ every, (∀ h ∈ mine, h ∈ every) →
        (∀ h ∈ every, isPages h = false → h ∈ mine ∨ ∀ g ∈ mine, isPages g = false → ∀ o ∈ h.2, o ∉ g.2) →
          ∃ skipped, Loosened cell every q.place (q.view (words x)) (q.view (words y)) skipped := by
  obtain ⟨r,y,run,le,fine,acts⟩ := pass law hints false hints.val.length 0 (by omega) x 0#usize fine (by change 0+_ ≤ _; omega)
  obtain ⟨r',z,run',le',fine,acts'⟩ := pass law hints true hints.val.length 0 (by omega) y 0#usize fine (by change 0+_ ≤ _; omega)
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  obtain ⟨n,sum,sum',_⟩ := Straight.plusSize r r' (by omega)
  refine ⟨n,z,?_,fine,fun a out => ?_,fun q mem alone every has rest => ?_⟩
  · have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter hints = ok ⟨hints,0⟩ := rfl
    unfold carry_out_all carry_out_some
    simp only [start,bind_ok,run]
    change Std.bind (carry_out_some_loop code ⟨hints,0⟩ y true 0#usize) _ = _
    rw [run',bind_ok]
    change Std.bind _ _ = _
    simp only [lift,sum,sum',bind_ok]
  · have clear : ∀ pages, ∀ h ∈ (((hints.val.drop 0).map fun h => told h.kind h.args).filter fun h => isPages h == pages), a ∉ h.2 := fun pages h hh => by
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hh).1
      exact out g hg
    exact (acts'.others a (clear true)).trans (acts.others a (clear false))
  · simp only [List.drop_zero,beq_false,beq_true] at acts acts'
    exact acts_loosened apart mem acts acts' alone has rest

end

/-- A megabyte of code at address 0, one word for each address. -/
def plain : Code (Nat → Std.U32) where
  locate x args three :=
    let place (k : Nat) : Place := ⟨0#usize,args.val[k]!⟩
    ok (if args.val[0]!.val < 2^20 ∧ args.val[1]!.val < 2^20 ∧ args.val[2]!.val < 2^20 then
      some ⟨place 0,place 1,if three then some (place 2) else none⟩ else none,x)
  word x p := ok (x p.pc.val)
  put x p w := ok fun b => if b = p.pc.val then w else x b
  pointer _ _ := ok none

/-- All that `Lawful` asks can hold at once. -/
theorem plain_lawful : Lawful plain (fun _ => True) (fun x a => (x a).val) (· = ⟨0,2^20,0⟩) (fun _ => none)
    fun p q a => q = ⟨0,2^20,0⟩ ∧ a < 2^20 ∧ p.pc.val = a where
  at_ := by
    rintro p q a ⟨rfl,small,is⟩
    exact ⟨rfl,⟨Nat.zero_le _,by simpa using small⟩,by simp [Area.address,is],by omega⟩
  locate x args three _ := by
    refine ⟨_,x,rfl,trivial,rfl,fun ps h => ?_⟩
    split_ifs at h with small
    all_goals cases h
    all_goals refine ⟨_,⟨rfl,small.1,rfl⟩,⟨rfl,small.2.1,rfl⟩,?_,fun p e => ?_⟩
    all_goals cases three <;> simp_all
    subst e; rfl
  word x p q a _ h := ⟨_,rfl,by rw [h.2.2]⟩
  put x p q a w _ h := ⟨_,rfl,trivial,by funext b; rw [h.2.2]; split_ifs <;> rfl⟩
  pointer x slot _ := ⟨none,rfl,by simp⟩

#print axioms plain_lawful
#print axioms carry_out_is
#print axioms pass
#print axioms hints_loosened
end MachoHints
