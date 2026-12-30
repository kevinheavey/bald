import MachoTableReads

/-! Small tables of rebases and bindings, for which the assumptions of `MachoTableReads` hold. The translated encoders run on them to the end, and dyld finds each row. -/
open Aeneas Aeneas.Std Result bald_macho_dyld LinkBytes
open CoreLink (At)
open SharedTypes.bald_macho_opcodes (Rebase Bind WeakBind)
open MachoLink (View)
open MachoOpcodeReads (Fits address)
open MachoOpcodeBindReads (Sound Weak wanted shared spell)
namespace MachoTableExample
set_option linter.unusedSimpArgs false

/-- An image with 32 bytes of data, and the table behind them. -/
def segment : MachoLink.Segment := ⟨⟨"__DATA",0x100004000,0x4000,0,32,true,true,false⟩,3,0⟩
def view : View := { (default : View) with segments := #[segment,segment] }
def image (table : alloc.vec.Vec Std.U8) : ByteArray := MachoOpcodeRebase.zeros 32 ++ bytes table.val
def place (table : alloc.vec.Vec Std.U8) : MachoLink.Table := ⟨"table",32,table.val.length⟩

theorem held (t : alloc.vec.Vec Std.U8) : At (image t) (place t).offset (bytes t.val) := ⟨MachoOpcodeRebase.zeros 32,.empty,by simp [image],MachoOpcodeRebase.zeros_size 32⟩

theorem wide {n : Nat} (h : n ≤ 2^64-1) : n ≤ Std.U64.max := by simpa [Std.U64.max,Std.U64.numBits] using h
theorem big : 2^32-1 ≤ Std.Usize.max := by scalar_tac

/-! ## Rebases -/

def second : Rebase := ⟨1#u8,16#u64,none⟩
def first : Rebase := ⟨1#u8,8#u64,none⟩
def rebases : alloc.vec.Vec Rebase := .from [second,first] (by simp; scalar_tac)
theorem rebases_val : rebases.val = [second,first] := by simp [rebases]

theorem fits {k : Nat} (h : k+8 ≤ 32) : Fits view (1#u8 : Std.U8).val k := ⟨segment,rfl,Nat.le_trans h (by decide)⟩

theorem two {α : Type} {P : List α → Prop} {l : List α} {a b : α} (perm : l.Perm [a,b]) (aa : P [a,a]) (ab : P [a,b]) (ba : P [b,a]) (bb : P [b,b]) : P l := by
  have m : ∀ x ∈ l, x = a ∨ x = b := fun x m => by simpa using perm.subset m
  match l, perm.length_eq, m with
  | [x,y], _, m =>
    rcases m x (by simp) with rfl | rfl <;> rcases m y (by simp) with rfl | rfl <;> assumption

/-- **dyld slides both pointers.** The rows came in the other order. -/
theorem rebased : ∃ w ps, encode_rebase_for_width rebases .Bits64 = ok (.Ok w) ∧ MachoLink.Image.rebases (image w) view (place w) = .ok ps ∧
    (ps.toList.map (·.address)).Perm [0x100004010,0x100004008] := by
  have room : ∀ first rest, (first :: rest).Perm rebases.val → (MachoOpcodeRebase.stream 8 first rest).size+8 ≤ Std.Usize.max := by
    intro x rest perm
    rw [rebases_val] at perm
    have := two (P := fun l => ∀ x rest, l = x :: rest → (MachoOpcodeRebase.stream 8 x rest).size ≤ 100) perm
      (by rintro _ _ ⟨⟩; decide +kernel) (by rintro _ _ ⟨⟩; decide +kernel) (by rintro _ _ ⟨⟩; decide +kernel) (by rintro _ _ ⟨⟩; decide +kernel) x rest rfl
    have := big; omega
  have rows : ∀ r ∈ rebases.val, r = second ∨ r = first := fun r m => by simpa [rebases_val] using m
  obtain ⟨w,run,_⟩ := MachoTableReads.rebases_runs room (fun r m => by rcases rows r m with rfl | rfl <;> exact ⟨by decide,wide (by decide)⟩)
  obtain ⟨ps,read,is⟩ := MachoTableReads.rebases_right run room (view := view) (held w) rfl
    (fun r m => by
      rcases rows r m with rfl | rfl
      · exact ⟨by decide,fits (by decide),wide (by decide)⟩
      · exact ⟨by decide,fits (by decide),wide (by decide)⟩)
    (fun r m => by
      have size : 32 ≤ (image w).size := by simp [image,MachoOpcodeRebase.zeros_size]
      rcases rows r m with rfl | rfl
      · exact ⟨16,by decide +kernel,by omega⟩
      · exact ⟨8,by decide +kernel,by omega⟩)
  exact ⟨w,ps,run,read,by rw [rebases_val] at is; exact is⟩
#print axioms rebased

/-! ## Bindings -/

def text (l : List Std.U8) (h : l.length ≤ 100) : alloc.vec.Vec Std.U8 := .from l (by have := big; omega)
def a : alloc.vec.Vec Std.U8 := text [95#u8,97#u8] (by decide)
def b : alloc.vec.Vec Std.U8 := text [95#u8,98#u8] (by decide)
theorem a_val : a.val = [95#u8,97#u8] := by simp [a,text]
theorem b_val : b.val = [95#u8,98#u8] := by simp [b,text]

def binds : Slice Bind := .from [⟨1#u8,0#u64,1#i64,a,0#i64,false,none⟩,⟨1#u8,24#u64,(-2)#i64,b,8#i64,true,none⟩] (by simp; scalar_tac)

/-- **dyld binds both pointers**, one to a library, and one to any image that has the name. -/
theorem bound : ∃ w, encode_bind binds = ok (.Ok w) ∧ MachoLink.Image.bindings (image w) view .plain (place w) = .ok ([
    { address := 0x100004000, word := .bind (MachoOpcodeBindReads.owner 1) "_a" 0 false },
    { address := 0x100004018, word := .bind (MachoOpcodeBindReads.owner (-2)) "_b" 8 true }],[]) := by
  have rows : ∀ r ∈ binds.val, r = ⟨1#u8,0#u64,1#i64,a,0#i64,false,none⟩ ∨ r = ⟨1#u8,24#u64,(-2)#i64,b,8#i64,true,none⟩ := fun r m => by simpa [binds] using m
  have room : (MachoOpcodeBinds.stream binds.val).size+8 ≤ Std.Usize.max := by
    have : (MachoOpcodeBinds.stream binds.val).size ≤ 100 := by simp only [binds,Slice.from_val]; decide +kernel
    have := big; omega
  obtain ⟨w,run,_⟩ := MachoTableReads.binds_runs room (fun r m => by rcases rows r m with rfl | rfl <;> exact ⟨by decide,by decide⟩)
  have read := MachoTableReads.binds_right run room (view := view) (held w) rfl (fun r m => by
    rcases rows r m with rfl | rfl
    · exact ⟨by decide,by decide,by rw [a_val]; decide,fits (by decide),by decide⟩
    · exact ⟨by decide,by decide,by rw [b_val]; decide,fits (by decide),by decide⟩)
  refine ⟨w,run,read.trans ?_⟩
  simp only [binds,Slice.from_val]
  rfl
#print axioms bound

/-! ## Weak bindings -/

/-- The weak bindings are written. -/
theorem weak_runs {v : alloc.vec.Vec WeakBind} {strong : Slice (Slice Std.U8)} (count : 8+4*v.val.length ≤ Std.Usize.max)
    (room : ∀ l s, l.Perm v.val → (∀ x ∈ s, x ∈ strong.val.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max)
    (sound : ∀ r ∈ v.val, r.seg.val ≤ 15) : ∃ w, encode_weak_bind v strong = ok (.Ok w) := by
  have empty_v : alloc.vec.Vec.is_empty v = ok (decide (v.val = [])) := by simp [alloc.vec.Vec.is_empty,List.length_eq_zero_iff]
  have empty_s : core.slice.Slice.is_empty strong = ok (decide (strong.val = [])) := by simp [core.slice.Slice.is_empty,Slice.length,List.length_eq_zero_iff]
  have size : (alloc.vec.Vec.len v).val = v.val.length := by simp
  obtain ⟨n,times,times',vn⟩ := Straight.timesSize 4#usize (alloc.vec.Vec.len v) (by rw [size]; change 4*_ ≤ _; omega)
  obtain ⟨c,plus,plus',vc⟩ := Straight.plusSize 8#usize n (by rw [vn,size]; change 8+4*_ ≤ _; omega)
  obtain ⟨l,copy,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec (Shared0T.Insts.CoreCloneClone (Slice Std.U8)) strong fun x _ => rfl)
  obtain ⟨s,d,sort,dedup,sorted,once,members⟩ := MachoTableReads.strong_right (v := strong) (l := l.slice) (by rw [← is])
  obtain ⟨o,sort',perm⟩ := MachoTableReads.weak_perm v.slice
  replace perm : o.val.Perm v.val := perm
  have hl {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have ho : (⟨o⟩ : alloc.vec.Vec WeakBind).val = o.val := by simp [alloc.vec.Vec.val]
  obtain ⟨z,_,put,_⟩ := MachoOpcodeWeak.put_weak_binds (out := alloc.vec.Vec.with_capacity Std.U8 c)
    (l := alloc.vec.Vec.deref ⟨o⟩) (strong := alloc.vec.Vec.deref d) (fun r m => sound r (perm.subset (by rwa [hl] at m))) (by
      rw [hl,hl,ho,show (alloc.vec.Vec.with_capacity Std.U8 c).val = [] from rfl]
      have := room o.val (d.val.map (·.val)) perm (fun x m => by simp only [List.mem_map] at m ⊢; obtain ⟨y,m,e⟩ := m; exact ⟨y,(members y).mp m,e⟩) once
      simpa using this)
  unfold encode_weak_bind
  simp only [empty_v,empty_s,bind_ok,times,times',plus,plus',copy,lift,alloc.vec.Vec.deref_mut,uncurry_apply_pair,sort,dedup,sort',put]
  split
  · split <;> exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

def later : WeakBind := ⟨1#u8,16#u64,b,0#i64,none⟩
def sooner : WeakBind := ⟨1#u8,0#u64,a,4#i64,none⟩
def weak : alloc.vec.Vec WeakBind := .from [later,sooner] (by simp; scalar_tac)
def strong : Slice (Slice Std.U8) := .from [a.slice] (by simp; scalar_tac)
theorem weak_val : weak.val = [later,sooner] := by simp [weak]
theorem strong_val : strong.val = [a.slice] := by simp [strong]
theorem a_slice : a.slice.val = [95#u8,97#u8] := a_val

/-- **dyld binds both shared pointers, and learns of the definition that replaces others.** -/
theorem merged : ∃ w ps names, encode_weak_bind weak strong = ok (.Ok w) ∧ MachoLink.Image.bindings (image w) view .weak (place w) = .ok (ps,names) ∧
    ps.Perm (weak.val.map (shared view)) ∧ ∀ n, n ∈ names ↔ n = "_a" := by
  have rows : ∀ r ∈ weak.val, r = later ∨ r = sooner := fun r m => by simpa [weak_val] using m
  have room : ∀ l s, l.Perm weak.val → (∀ x ∈ s, x ∈ strong.val.map (·.val)) → s.Nodup → (MachoOpcodeWeak.stream l s).size+8 ≤ Std.Usize.max := by
    intro l s perm sub once
    rw [weak_val] at perm
    simp only [strong_val,List.map_cons,List.map_nil,List.mem_singleton,a_slice] at sub
    have : (MachoOpcodeWeak.stream l s).size ≤ 100 := by
      have : s = [] ∨ s = [[95#u8,97#u8]] := by
        match s, sub, once with
        | [], _, _ => exact .inl rfl
        | [x], sub, _ => rw [sub x (by simp)]; exact .inr rfl
        | x :: y :: _, sub, once => exact absurd ((sub x (by simp)).trans (sub y (by simp)).symm) (by simp at once; exact once.1)
      rcases this with rfl | rfl
      · exact two (P := fun l => (MachoOpcodeWeak.stream l []).size ≤ 100) perm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact two (P := fun l => (MachoOpcodeWeak.stream l [[95#u8,97#u8]]).size ≤ 100) perm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have := big; omega
  obtain ⟨w,run⟩ := weak_runs (by rw [weak_val]; have := big; simp only [List.length_cons,List.length_nil]; omega) room (fun r m => by rcases rows r m with rfl | rfl <;> decide)
  obtain ⟨ps,names,read,perm,own⟩ := MachoTableReads.weak_right run room (view := view) (held w) rfl
    (fun r m => by
      rcases rows r m with rfl | rfl
      · exact ⟨by decide,by change _ ∉ b.val; rw [b_val]; decide,fits (by decide),by decide⟩
      · exact ⟨by decide,by change _ ∉ a.val; rw [a_val]; decide,fits (by decide),by decide⟩)
    (fun x m => by rw [strong_val,List.mem_singleton] at m; subst m; rw [a_slice]; decide)
  refine ⟨w,ps,names,run,read,perm,fun n => (own n).trans ?_⟩
  simp only [strong_val,List.mem_singleton,exists_eq_left,a_slice]
  exact ⟨fun h => h.symm,fun h => h.symm⟩
#print axioms merged

/-- Two rows and a definition, all in the order of their names. -/
theorem ordered : (MachoOpcodeSorted.names (MachoOpcodeWeak.steps [sooner,later] none [[95#u8,97#u8]] 0)).Pairwise MachoOpcodeSorted.Le :=
  MachoOpcodeSorted.steps_sorted [sooner,later] none [[95#u8,97#u8]] 0
    (List.pairwise_pair.mpr (by change MachoOpcodeSorted.Le a.val b.val; rw [a_val,b_val]; change MachoOpcodeWeak.before _ _ = false; decide)) (List.pairwise_singleton _ _)
#print axioms ordered
end MachoTableExample
