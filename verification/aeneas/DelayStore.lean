import PeDelayImport
import PeLinkRelocProofs
import PeStore
import PeParts

/-! The steps of Bald's delay import writers. Each one either stores its
bytes or reports an error, and never panics. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target low)
open PeParts
namespace DelayStore
set_option linter.unusedSimpArgs false

abbrev Ran := core.result.Result Unit write.Fault

/-- Each part is inside a buffer of `n` bytes. -/
def Fit (n : Nat) (ps : List Part) : Prop := ∀ p ∈ ps, p.off+p.bytes.length ≤ n

/-- A step runs, keeps the size of the buffer, and if it reports no error,
stores the parts and has the given facts. -/
def Runs (m : Result (Ran × Slice Std.U8)) (buf : Slice Std.U8) (ps : List Part) (facts : Prop) : Prop :=
  ∃ r out, m = ok (r,out) ∧ out.val.length = buf.val.length ∧
    (r = .Ok () → raw out.val = run into (raw buf.val) ps ∧ Fit buf.val.length ps ∧ facts)

/-- One part. -/
def at_ (k : Nat) (x : List UInt8) : Part := ⟨false,k,x,false⟩

theorem Fit.append {n : Nat} {x y : List Part} (hx : Fit n x) (hy : Fit n y) : Fit n (x ++ y) := by
  intro p hp; rcases List.mem_append.mp hp with hp | hp
  · exact hx p hp
  · exact hy p hp

/-- After a step that stored `x`, one that stores `y`. -/
theorem Runs.next {m : Result (Ran × Slice Std.U8)} {buf b : Slice Std.U8} {x y : List Part} {p q : Prop}
    (h : Runs m b y q) (len : b.val.length = buf.val.length) (are : raw b.val = run into (raw buf.val) x)
    (fit : Fit buf.val.length x) (hp : p) : Runs m buf (x ++ y) (p ∧ q) := by
  obtain ⟨r,out,go,size,post⟩ := h
  refine ⟨r,out,go,by omega,fun ok_ => ?_⟩
  obtain ⟨is,fits,hq⟩ := post ok_
  rw [len] at fits
  exact ⟨by rw [is,are,run_append],fit.append fits,hp,hq⟩

theorem Runs.with {m : Result (Ran × Slice Std.U8)} {buf : Slice Std.U8} {x y : List Part} {p q : Prop}
    (h : Runs m buf x p) (same : x = y) (imp : p → q) : Runs m buf y q := by
  obtain ⟨r,out,go,size,post⟩ := h
  exact ⟨r,out,go,size,fun ok_ => ⟨same ▸ (post ok_).1,same ▸ (post ok_).2.1,imp (post ok_).2.2⟩⟩

theorem Runs.done (buf : Slice Std.U8) {p : Prop} (hp : p) : Runs (ok (.Ok (),buf)) buf [] p :=
  ⟨_,_,rfl,rfl,fun _ => ⟨rfl,by simp [Fit],hp⟩⟩

theorem Runs.stop (buf b : Slice Std.U8) (e : write.Fault) {ps : List Part} {p : Prop}
    (len : b.val.length = buf.val.length) : Runs (ok (.Err e,b)) buf ps p := ⟨_,_,rfl,len,nofun⟩

/-! Loops over a list. -/

/-- One turn of a loop: it goes on in a `good` state, or stops with an error. -/
def Went {T : Type} (m : Result (ControlFlow T (Ran × Slice Std.U8))) (buf : Slice Std.U8) (ps : List Part)
    (facts : Prop) (good : T → Slice Std.U8 → Prop) : Prop :=
  (∃ s b, m = ok (.cont s) ∧ good s b ∧ b.val.length = buf.val.length ∧
      raw b.val = run into (raw buf.val) ps ∧ Fit buf.val.length ps ∧ facts) ∨
    ∃ e b, m = ok (.done (.Err e,b)) ∧ b.val.length = buf.val.length

theorem Went.stop {T : Type} (buf b : Slice Std.U8) (e : write.Fault) {ps : List Part} {p : Prop}
    {good : T → Slice Std.U8 → Prop} (len : b.val.length = buf.val.length) :
    Went (ok (.done (.Err e,b))) buf ps p good := .inr ⟨_,_,rfl,len⟩

theorem loop_runs {T A : Type} {body : T → Result (ControlFlow T (Ran × Slice Std.U8))} {parts : A × Nat → List Part}
    {facts : A × Nat → Prop} (at_ : List A → Nat → T → Slice Std.U8 → Prop)
    (last : ∀ k s b, at_ [] k s b → body s = ok (.done (.Ok (),b)))
    (turn : ∀ x xs k s b, at_ (x::xs) k s b → Went (body s) b (parts (x,k)) (facts (x,k)) (at_ xs (k+1))) :
    ∀ xs k s b, at_ xs k s b →
      Runs (loop body s) b ((xs.zipIdx k).flatMap parts) (∀ x ∈ xs.zipIdx k, facts x) := by
  intro xs
  induction xs with
  | nil =>
    intro k s b h
    rw [loop,last k s b h]
    simp only [bind_ok]
    exact ⟨_,_,rfl,rfl,fun _ => ⟨rfl,by simp [Fit],by simp⟩⟩
  | cons x xs ih =>
    intro k s b h
    rw [loop]
    rcases turn x xs k s b h with ⟨s',b',go,good,len,are,fit,fact⟩ | ⟨e,b',go,len⟩
    · rw [go]
      simp only [bind_ok,List.zipIdx_cons,List.flatMap_cons,List.forall_mem_cons]
      exact (ih (k+1) s' b' good).next len are fit fact
    · rw [go]; simp only [bind_ok]; exact ⟨_,_,rfl,len,fun h => by cases h⟩

/-- The rest of an iterator's list. -/
def Ahead {A : Type} (it : core.slice.iter.Iter A) (xs : List A) : Prop := it.slice.val.drop it.i = xs

theorem next_none {A : Type} {it : core.slice.iter.Iter A} (h : Ahead it []) :
    ∃ it', core.slice.iter.IteratorSliceIter.next it = ok (none,it') := by
  have : ¬ it.i < it.slice.len := by have := List.drop_eq_nil_iff.mp h; simp; omega
  exact ⟨it,by simp [core.slice.iter.IteratorSliceIter.next]; simpa using this⟩

theorem next_some {A : Type} {it : core.slice.iter.Iter A} {x : A} {xs : List A} (h : Ahead it (x::xs)) :
    ∃ it', core.slice.iter.IteratorSliceIter.next it = ok (some x,it') ∧ Ahead it' xs := by
  unfold Ahead at h
  have more : it.i < it.slice.val.length := by
    by_contra far
    rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons more] at h
  obtain ⟨is,rest⟩ := List.cons.inj h
  refine ⟨⟨it.slice,it.i+1⟩,?_,rest⟩
  simp [core.slice.iter.IteratorSliceIter.next,more]
  exact is

theorem sum_ok (a b : Std.U64) : ∃ r, write.sum a b = ok r ∧ ∀ v, r = .Ok v → v.val = a.val+b.val := by
  have spec := Std.U64.checked_add_bv_spec a b
  unfold write.sum
  cases h : Std.U64.checked_add a b with
  | none => exact ⟨.Err .Address,by simp only [lift,bind_ok,h],nofun⟩
  | some v =>
    rw [h] at spec
    exact ⟨.Ok v,by simp only [lift,bind_ok,h],fun w e => by cases e; exact spec.2.1⟩

/-- `let v = sum(a, b)?;` -/
macro "sums " a:term:max b:term:max " as " v:ident is:ident : tactic => `(tactic| (
  obtain ⟨r,go,post⟩ := sum_ok $a $b
  simp only [go,bind_ok]
  rcases r with $v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    first | exact Runs.stop _ _ _ (by omega) | exact Went.stop _ _ _ (by omega)
  have $is := post _ rfl
  clear post go
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

/-- `step?;` before another step. -/
macro "steps " h:term " as " b:ident len:ident are:ident fit:ident fact:ident : tactic => `(tactic| (
  obtain ⟨r,$b,go,$len,post⟩ := $h
  simp only [go,bind_ok,uncurry_apply_pair]
  rcases r with u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    first | exact Runs.stop _ _ _ (by omega) | exact Went.stop _ _ _ (by omega)
  obtain ⟨$are,$fit,$fact⟩ := post rfl
  clear post go
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

theorem put_runs (buf : Slice Std.U8) (k : Std.U64) (x : Slice Std.U8) :
    Runs (write.put buf k x) buf [at_ k.val (raw x.val)] True := by
  obtain ⟨r,go,post⟩ := usize_of k ⟨0#_⟩
  unfold write.put
  simp only [go,bind_ok]
  cases r with
  | Err e => exact Runs.stop _ _ _ rfl
  | Ok s =>
  simp only at post
  have spec := Std.Usize.checked_add_bv_spec s x.len
  simp only [lift,bind_ok]
  cases h : Std.Usize.checked_add s x.len with
  | none => exact Runs.stop _ _ _ rfl
  | some e =>
    rw [h] at spec
    have is : e.val = s.val+x.val.length := by have := spec.2.1; simpa using this
    simp only [h]
    split
    · rename_i le
      have room : s.val+x.val.length ≤ buf.val.length := by
        have : e.val ≤ buf.len.val := le
        rw [← is]; simpa using this
      obtain ⟨a,back,out,cut,copy,put,are⟩ := PeStore.copy buf x s e is room
      simp only [cut,bind_ok,uncurry_apply_pair,copy,put]
      refine ⟨_,_,rfl,?_,fun _ => ⟨by rw [are,post]; rfl,?_,trivial⟩⟩
      · rw [← PeBytes.raw_length,are,PeStore.store_length (by simpa using room),PeBytes.raw_length]
      · intro p hp
        rw [List.mem_singleton.mp hp]
        simp only [at_,PeBytes.raw_length]; omega
    · exact Runs.stop _ _ _ rfl

theorem put32_runs (buf : Slice Std.U8) (k v : Std.U64) :
    Runs (write.put32 buf k v) buf [at_ k.val (leBytes 4 v.val)] (v.val < 2^32) := by
  obtain ⟨r,go,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  unfold write.put32
  simp only [go,bind_ok]
  cases r with
  | Err e => exact Runs.stop _ _ _ rfl
  | Ok n =>
    have small : v.val < 2^32 := by
      by_contra far
      exact absurd (wide (by scalar_tac)) nofun
    obtain ⟨m,same,is⟩ := fits (by scalar_tac)
    cases same
    simp only [lift,bind_ok]
    refine (put_runs buf k _).with ?_ (fun _ => small)
    rw [PeBytes.whole,PeBytes.raw32,is]

/-- Bytes in a pointer. -/
def width : Machine → Nat | .I386 => 4 | _ => 8

theorem width_ok (machine : Machine) : ∃ w, write.width machine = ok w ∧ w.val = width machine := by
  cases machine <;> exact ⟨_,rfl,rfl⟩

theorem word_runs (buf : Slice Std.U8) (k v : Std.U64) (machine : Machine) :
    Runs (write.put_word buf k v machine) buf [at_ k.val (leBytes (width machine) v.val)] (v.val < 2^(8*width machine)) := by
  have wide : Runs (write.put buf k (core.num.U64.to_le_bytes v).to_slice) buf [at_ k.val (leBytes 8 v.val)] (v.val < 2^(8*8)) :=
    (put_runs buf k _).with (by rw [PeBytes.whole,PeBytes.raw64]) fun _ => v.hmax
  cases machine with
  | I386 => exact put32_runs buf k v
  | Amd64 | Arm64 => simp only [write.put_word,lift,bind_ok]; exact wide

theorem rawI32 (v : Std.I32) : raw (core.num.I32.to_le_bytes v).val = leBytes 4 (low 32 v.val) := by
  have e : (core.num.I32.to_le_bytes v).val = (core.num.U32.to_le_bytes ⟨v.bv⟩).val := by
    simp [core.num.I32.to_le_bytes,core.num.U32.to_le_bytes]
  rw [e,PeBytes.raw32]
  congr 1
  change v.bv.toNat = (v.bv.toInt % _).toNat
  rw [BitVec.toInt_eq_toNat_bmod]
  have := v.bv.isLt
  change v.bv.toNat < 2^32 at this
  change _ = (Int.bmod _ (2^32) % ((2^32 : Nat) : Int)).toNat
  rw [Int.bmod_emod]; omega

/-- What the reference linker puts in the field `word` at `place`, for a
target below or above the image. -/
def filled (r : Rule) (place target word : Nat) : Nat :=
  match Rule.apply r ⟨0,place⟩ {rva := Int.bmod target (2^64)} 0 word with
  | .ok v => v
  | .error _ => 0

/-- The reference linker accepts the field. -/
def Fills (r : Rule) (place target word : Nat) : Prop :=
  Rule.apply r ⟨0,place⟩ {rva := Int.bmod target (2^64)} 0 word = .ok (filled r place target word)

theorem Fills.of {r : Rule} {place target word v : Nat}
    (h : Rule.apply r ⟨0,place⟩ {rva := Int.bmod target (2^64)} 0 word = .ok v) :
    Fills r place target word ∧ filled r place target word = v := by
  have : filled r place target word = v := by simp only [filled,h]
  exact ⟨by rw [Fills,this]; exact h,this⟩

theorem applied {r : Rule} {p : Place} {t : Target} {extra v : Int} {w out : Nat}
    (value : r.value p t extra w = .ok v) (write : r.field.write w v = .ok out) : r.apply p t extra w = .ok out := by
  simp only [Rule.apply,value,Bind.bind,Except.bind,write]

/-- A distance from the end of its field. -/
def near : Rule := ⟨.relative 4,.bytes 4 .signed⟩

private theorem wrapped {t q : Nat} (hq : q < 2^64) :
    Int.bmod (((t+(2^64-q))%2^64 : Nat) : Int) (2^64) = Int.bmod ((t : Int)-q) (2^64) := by
  have : (((t+(2^64-q))%2^64 : Nat) : Int) = ((t : Int)-q)%((2^64 : Nat) : Int) := by omega
  rw [this,Int.emod_bmod]

theorem distance (target q : Std.U64) :
    (UScalar.hcast .I64 (core.num.U64.wrapping_sub target q)).val = Int.bmod ((target.val : Int)-q.val) (2^64) := by
  have hq : q.val < 2^64 := by scalar_tac
  rw [UScalar.hcast_val_eq,core.num.U64.wrapping_sub_val_eq,show UScalar.size .U64 = 2^64 by rw [UScalar.size]; rfl]
  exact wrapped hq

theorem signed_apart {t q : Nat} (_ : t < 2^64) (hq : q < 2^62)
    (inside : -2^31 ≤ Int.bmod ((t : Int)-q) (2^64) ∧ Int.bmod ((t : Int)-q) (2^64) < 2^31) :
    Int.bmod ((t : Int)-q) (2^64) = Int.bmod (t : Int) (2^64)-q := by
  simp only [Int.bmod_def] at inside ⊢
  split_ifs at inside ⊢ <;> omega

theorem rel_runs (buf : Slice Std.U8) (k rva target : Std.U64) (low_ : rva.val+k.val+4 < 2^62) :
    Runs (write.rel32 buf k rva target) buf [at_ k.val (leBytes 4 (filled near (rva.val+k.val) target.val 0))]
      (Fills near (rva.val+k.val) target.val 0) := by
  unfold write.rel32
  sums rva k as p isp
  sums p 4#u64 as q isq
  have isq : q.val = rva.val+k.val+4 := by rw [isq,isp]; rfl
  have ht : target.val < 2^64 := by scalar_tac
  have cast := distance target q
  simp only [lift,bind_ok,core.convert.num.TryFromI32I64.try_from]
  split_ifs with fits
  · have inside : -2^31 ≤ Int.bmod ((target.val : Int)-q.val) (2^64) ∧ Int.bmod ((target.val : Int)-q.val) (2^64) < 2^31 := by
      rw [← cast]; constructor <;> scalar_tac
    have apart := signed_apart ht (by omega) inside
    rw [isq] at apart
    rw [isq] at inside cast
    generalize Int.bmod ((target.val : Int)-(rva.val+k.val+4 : Nat)) (2^64) = v at apart inside cast
    have wrote : Rule.apply near ⟨0,rva.val+k.val⟩ {rva := Int.bmod target.val (2^64)} 0 0 =
        .ok (low 32 v) := by
      have value : Rule.value near ⟨0,rva.val+k.val⟩ {rva := Int.bmod target.val (2^64)} 0 0 =
          .ok v := by
        rw [apart]
        simp only [Rule.value,near,PeLink.Reloc.Formula.compute,PeLink.Reloc.Field.read]
        exact congrArg Except.ok (by
          rw [show PeLink.Reloc.extend (8*4) 0 = 0 by decide]; push_cast; omega)
      refine applied value ?_
      simp only [near,PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
      rw [show decide _ = true from decide_eq_true (by constructor <;> push_cast <;> omega)]
      rfl
    obtain ⟨ok_,is⟩ := Fills.of wrote
    simp only [bind_ok]
    refine (put_runs buf k _).with ?_ (fun _ => ok_)
    rw [PeBytes.whole,is,rawI32,show (I32.ofIntCore _ fits).val = _ from I32.ofInt_val_eq fits]
    exact congrArg (fun v => [at_ k.val (leBytes 4 (low 32 v))]) cast
  · simp only [bind_ok]
    exact Runs.stop _ _ _ rfl

/-- A part that lands inside the one before it. -/
theorem store_inside {l x y : List α} {k j : Nat} (room : k+x.length ≤ l.length) (inside : j+y.length ≤ x.length) :
    store (store l k x) (k+j) y = store l k (store x j y) := by
  have len : (store x j y).length = x.length := PeStore.store_length inside
  apply List.ext_getElem?
  intro i
  rw [PeStore.store_get (by rw [PeStore.store_length room]; omega),PeStore.store_get room,
    PeStore.store_get (by rw [len]; exact room),PeStore.store_get inside,len]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem inside_run (l : List UInt8) {k j n : Nat} {x y : List UInt8} (fit : Fit l.length [at_ k x]) (is : n = k+j)
    (inside : j+y.length ≤ x.length) : run into l [at_ k x,at_ n y] = run into l [at_ k (store x j y)] := by
  subst is
  exact store_inside (fit (at_ k x) (by simp)) inside

#print axioms rel_runs

end DelayStore
