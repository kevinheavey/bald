import IncrementalElf

/-! Two successive repairs of the immediate in mov edi, status. The file is a
fixed-address Linux x86-64 executable with one RX LOAD. The two inputs model
the unchanged caller and the changing definition by their contributions.
This exercises the transition premises, not the Rust parser or the system linker. -/
namespace IncrementalElf.Example
open RelinkAllowed ChangedNames.Example
set_option maxRecDepth 4096

def le (width value : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (value >>> (8*i))

def header : List UInt8 :=
  [127,69,76,70,2,1,1] ++ List.replicate 9 0 ++ le 2 2 ++ le 2 62 ++ le 4 1 ++
  le 8 0x400078 ++ le 8 64 ++ le 8 0 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 1 ++
  le 6 0 ++ le 4 1 ++ le 4 5 ++ le 8 0 ++ le 8 0x400000 ++ le 8 0x400000 ++
  le 8 132 ++ le 8 132 ++ le 8 4096 ++ [0xb8,60,0,0,0,0xbf]

def exe (v : UInt8) : ByteArray := ⟨(header ++ [v,0,0,0,15,5]).toArray⟩

private theorem header_length : header.length = 126 := by decide

theorem size (v : UInt8) : (exe v).size = 132 := by
  change (header ++ [v,0,0,0,15,5]).toArray.size = 132
  simp [header_length]

theorem immediate (v : UInt8) : bytes (exe v) 126 = some v := by
  simp only [bytes,exe,List.toList_toArray]
  rw [List.getElem?_append_right (Nat.le_of_eq header_length),header_length]
  rfl

theorem outside (v w : UInt8) (j : Nat) (away : j ≠ 126) :
    bytes (exe v) j = bytes (exe w) j := by
  simp only [bytes,exe,List.toList_toArray]
  by_cases h : j < header.length
  · rw [List.getElem?_append_left h,List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  rw [header_length] at h ⊢
  generalize e : j - 126 = i
  cases i with
  | zero => omega
  | succ => rfl

/-- The new executable can actually be obtained by a single store in the old one. -/
def store (u v : UInt8) : ByteArray := (exe u).set 126 v (by rw [size]; decide)

theorem store_exact (u v : UInt8) : store u v = exe v := by
  apply bytes_injective
  funext j
  by_cases h : j = 126
  · subst j
    rw [immediate]
    simp only [bytes,store,ByteArray.data_set,Array.getElem?_toList,Array.getElem?_set_self]
  · rw [outside v u j h]
    simp only [bytes,store,ByteArray.data_set,Array.getElem?_toList,Array.getElem?_set_ne _ (Ne.symm h)]

def part (v : UInt8) : ReplacedLink.Placed Unit UInt8 :=
  ⟨⟨[v],[],fun _ _ _ => none,fun _ _ => rfl,1,true,false,true⟩,0x40007e,1,126,127⟩

def layout (v : UInt8) : ReplacedLink.Layout Unit UInt8 :=
  ⟨[⟨0x400000,132,0,132,false,true⟩],fun _ => 0x40007e,[part v],
    bytes (exe 0),fun _ _ _ => 0,0,none⟩

theorem placed (v : UInt8) : ReplacedLink.Sound (layout v) where
  apart := by simp [layout]
  stamp := by simp [layout]
  suits p mem := by
    obtain rfl : p = part v := by simpa [layout] using mem
    refine ⟨Nat.one_dvd _,fun _ => ⟨⟨0x400000,132,0,132,false,true⟩,by simp [layout],?_⟩⟩
    change 0x400000 ≤ 0x40007e ∧ 0x40007e + 1 ≤ 0x400000 + 132 ∧
      (126 < 127 → 126 + 0x400000 = 0x40007e + 0 ∧ 127 ≤ 0 + 132) ∧
      (false = true → false = true) ∧ (true = true → true = true)
    decide

def single (v : UInt8) : ByteArray := ⟨#[v]⟩
def caller : ByteArray := ⟨#[0x0f,5]⟩
def inputs (v : UInt8) (p : String) : Option Seen :=
  if p = "caller" then some ⟨2,caller,⟨1,1⟩⟩
  else if p = "status" then some ⟨1,single v,⟨1,v.toNat+1⟩⟩ else none

def cache (v : UInt8) : Cached String :=
  ⟨some 1,none,none,[⟨"caller",2,15,⟨1,1⟩⟩,⟨"status",1,v.toNat,⟨1,v.toNat+1⟩⟩],
    [],false,132,1,1,1,1,false,none⟩

def model : Model Bool Unit Nat where
  hashes := ⟨fun b => b.data[0]!.toNat,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩
  rules := ⟨fun _ => True,fun _ => True,fun _ => False,fun _ => True,fun _ => []⟩
  read b := b.data[0]?.map fun v => ⟨cache v,layout v,file (· = true)⟩
  command := command
  quiet _ := True

def rev (v : UInt8) : Revision Bool Unit Nat :=
  ⟨⟨[.other "-static",.input "caller",.input "status"],inputs v,⟨exe v,1,1,1,1⟩⟩,
    single v,cache v,layout v,exe v,link v.toNat,file (· = true)⟩

theorem spec (v : UInt8) : Spec model (rev v) where
  names := full _
  written := by
    funext j
    change bytes (exe v) j = (layout v).written.plain j
    by_cases h : j = 126
    · subst j
      exact immediate v
    have miss : ¬ ((part v).piece (layout v).names).Has j := by
      change ¬(126 ≤ j ∧ j < 127)
      omega
    unfold PatchedLink.Written.plain
    rw [show (layout v).written.pieces = [(part v).piece (layout v).names] from rfl,
      List.find?_cons_of_neg (by simpa using miss)]
    exact outside v 0 j h

theorem saved (v : UInt8) : Saved model (rev v) where
  opens := rfl
  notes := by
    refine ⟨fun _ h => (Option.some.inj h).symm,by simp [rev,cache],by simp [rev,cache],?_,
      ⟨(size v).symm,rfl,rfl,rfl,rfl⟩,by simp [rev,cache]⟩
    intro n mem
    simp only [rev,cache,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨⟨2,caller,⟨1,1⟩⟩,rfl,rfl,rfl,.inl rfl⟩
    · exact ⟨⟨1,single v,⟨1,v.toNat+1⟩⟩,rfl,rfl,rfl,.inl rfl⟩

theorem seen {v : UInt8} {p : String} {s : Seen} (h : inputs v p = some s) :
    s = ⟨2,caller,⟨1,1⟩⟩ ∨ s = ⟨1,single v,⟨1,v.toNat+1⟩⟩ := by
  unfold inputs at h
  split at h
  · exact .inl (Option.some.inj h).symm
  split at h
  · exact .inr (Option.some.inj h).symm
  contradiction

theorem patch (u v : UInt8) : Step model (rev u) (rev v) .patch := by
  refine .patch (seen := (rev u).link.output) (retained := ⟨cache u,layout u,file (· = true)⟩) (edit := ⟨id,["status"]⟩)
    (copied := False) (linked := False) rfl ?_ ?_ ?_ ?_
  · refine ⟨?_,?_,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    · intro _ _ _ _ a b
      rcases seen a with rfl | rfl <;> rcases seen b with rfl | rfl
      · exact fun _ _ _ => rfl
      · simp
      · simp
      · intro _ eq _
        exact congrArg single (UInt8.toNat_inj.mp (Nat.succ.inj (congrArg Times.stamp eq)))
    · intro _ _ b
      rcases seen b with rfl | rfl <;> simp
    · intro _ _ _ _ a b
      rcases seen a with rfl | rfl <;> rcases seen b with rfl | rfl
      · exact fun _ _ => rfl
      · simp
      · simp
      · simp only [model,single]
        exact fun _ eq => congrArg single (UInt8.toNat_inj.mp eq)
  · refine ⟨.inl ⟨rfl,rfl⟩,⟨.inr ⟨size u,rfl,rfl,rfl,.inl rfl⟩,by simp [cache]⟩,?_,
      by simp [cache],by simp,by simp [cache],trivial⟩
    intro n mem same
    simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨⟨2,caller,⟨1,1⟩⟩,rfl,.times rfl rfl⟩
    · exact absurd (by simp) same
  · intro _
    change ChangedNames.Checked command (fun _ => True) (link u.toNat) (link v.toNat)
      (file (· = true)) (file (· = true))
    refine ⟨?_,fun _ _ => by simp [link],fun _ _ _ _ _ => by simp [link],
      fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
      fun _ h => h ▸ rfl,?_,?_,fun s h => .inl ((kept _ s).mp h),fun _ h _ => h⟩
    · intro f h
      cases f
      · exact absurd rfl (h.resolve_right (by simp [link]))
      · rfl
    · rintro ⟨f,_⟩ _ _ h
      cases f <;> exact h.elim
    · intro _ _ _ _ _ _ h
      cases h
      rfl
  · intro _
    let piece := fun w => (part w).piece (layout w).names
    refine .inplace (pairs := [(piece u,piece v)]) (after := bytes (store u v))
      ⟨rfl,rfl,by simp [piece,part,ReplacedLink.Placed.piece]⟩ (placed v) ?_ ?_ (by rw [store_exact]; rfl)
    · intro x mem
      obtain rfl := List.mem_singleton.mp mem
      refine .resized ⟨(fun _ _ _ h => by cases h),?_,?_⟩
      · intro k hk _
        change k < 1 at hk
        obtain rfl : k = 0 := by omega
        rw [store_exact]
        exact immediate v
      · change ∀ j, 126 + 1 ≤ j → j < 127 → _
        omega
    · intro j free _
      rw [store_exact]
      apply outside v u
      rintro rfl
      exact free (piece v) (by simp [rev,layout,ReplacedLink.Layout.written,piece]) (show 126 ≤ 126 ∧ 126 < 127 by decide)

theorem full_ready (v : UInt8) : Ready model (rev v) :=
  ⟨spec v,saved v,rfl,placed v,⟨by simp [rev,link],by simp [rev,link],fun _ _ _ _ => rfl⟩⟩

/-- Even a fallback that consumed no old record can seed the next patch. -/
theorem fallback_patch (a : Revision Bool Unit Nat) :
    History model a [rev 2,rev 3] [.fallback,.patch] :=
  .cons (spec 2) (saved 2) (.fallback rfl (placed 2) (full_ready 2).sound)
    (.cons (spec 3) (saved 3) (patch 2 3) (.nil _))

theorem after_fallback (a : Revision Bool Unit Nat) : Ready model (rev 3) :=
  (fallback_patch a).ready (by simp) _ (by simp)

theorem two_steps : History model (rev 1) [rev 2,rev 3] [.patch,.patch] ∧
    Ready model (rev 2) ∧ Ready model (rev 3) ∧ exe 1 ≠ exe 2 ∧ exe 2 ≠ exe 3 := by
  have initial := full_ready 1
  have run : History model (rev 1) [rev 2,rev 3] [.patch,.patch] :=
    .cons (spec 2) (saved 2) (patch 1 2) (.cons (spec 3) (saved 3) (patch 2 3) (.nil _))
  refine ⟨run,run.ready (fun _ => initial) _ (by simp),run.ready (fun _ => initial) _ (by simp),?_,?_⟩
  all_goals
    intro h
    have := congrArg (fun b => bytes b 126) h
    simp [immediate] at this

#print axioms after_fallback
#print axioms two_steps
end IncrementalElf.Example
