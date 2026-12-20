import RelrAuthImage

/-! Join the planner, retry, RELA accounting, table and three site
visits. The witnesses are actual extracted plans and returned images.
The two unused words and any slack in the reservation retain their
initial values, which need not be the same. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

def publish (s : Slice Std.U8) (v : Std.I64) (w : Std.U64) (u : Std.I64)
    (big active : Bool) (size : Std.U64) (ws : Slice Std.U64) :
    Result (Option (Nat × Slice Std.U8)) :=
  if !active then ok (some (0,s)) else do
    let (res,t) ← write_table s 32#u64 size ws big
    match res with
    | .Err _ => ok none
    | .Ok () =>
      let (p,b) ← auth.apply t (.Data (data v w)) 24#u64 big
      match p with
      | .Err _ => ok none
      | .Ok first =>
        let (q,c) ← auth.apply b (.Data (data v w)) 24#u64 big
        match q with
        | .Err _ => ok none
        | .Ok second =>
          let (r,out) ← auth.apply c (.Got (got 4112#u64 u) true) 24#u64 big
          match r with
          | .Err _ => ok none
          | .Ok last => ok (some (first.toNat + second.toNat + last.toNat, out))

def Image.final (a : Image) (v u : Std.I64) : Image :=
  ((a.reserved (fits v) (fits u)).withData v).withGot u

theorem publishImage (s : Slice Std.U8) (a : Image) (v u : Std.I64)
    (big : Bool) (ws : Slice Std.U64) (bytesIn : s.val = a.contents big)
    (words : ws.val = stream true (fits v) (fits u)) :
    publish s v a.dataWord u big (fits v || fits u) (bytes (fits v) (fits u)) ws
      ⦃ r => ∃ t, r = some ((count (fits v) (fits u)).val,t) ∧ t.val = (a.final v u).contents big ⦄ := by
  have len : s.val.length = 48 := by rw [bytesIn, imageSize]
  let b := a.reserved (fits v) (fits u)
  unfold publish
  split
  · rename_i off
    simp at off
    apply (WP.spec_ok _).mpr
    refine ⟨s, ?_, ?_⟩
    · simp [off, count]
    · simp [bytesIn, Image.final, off, Image.withData, Image.withGot, Image.reserved, finalWord]
  have amount : (bytes (fits v) (fits u)).val = ws.val.length * 8 := by
    rw [words]
    cases fits v <;> cases fits u <;> rfl
  have room : (32#u64).val + (bytes (fits v) (fits u)).val ≤ s.val.length := by
    rw [len]
    cases fits v <;> cases fits u <;> decide
  apply WP.spec_bind (table s 32#u64 _ ws big amount room)
  rintro ⟨_,t⟩ ⟨rfl, ht⟩
  have tab : t.val = b.contents big := by
    rw [ht, bytesIn, words]
    exact reservedImage _ _ _ _
  apply WP.spec_bind (dataPatch t v b.dataWord big (by rw [tab,imageSize]; decide))
  rintro ⟨_,x⟩ ⟨rfl,hx⟩
  rw [dataImage _ _ _ _ tab] at hx
  apply WP.spec_bind (dataPatch x v b.dataWord big (by rw [hx,imageSize]; decide))
  rintro ⟨_,y⟩ ⟨rfl,hy⟩
  rw [again _ _ _ _ hx] at hy
  apply WP.spec_bind (gotPatch y u (b.withData v).gotWord big (by rw [hy, gotBlock]))
  rintro ⟨_,z⟩ ⟨rfl,hz⟩
  rw [gotImage _ _ _ _ hy] at hz
  apply (WP.spec_ok _).mpr
  have packed := (partitionSize (fits v) (fits u)).2.1
  rw [packed, two_mul]
  exact ⟨z,rfl,hz⟩

def Observed (s : Slice Std.U8) (big : Bool) (i : Nat) (w : Std.U64) : Prop :=
  ∃ bs : Block, (s.val.drop i).take 8 = bs.val ∧ read big bs = w

def Correct (s : Slice Std.U8) (a : Image) (v u : Std.I64) (big : Bool) : Prop :=
  s.val = (a.final v u).contents big ∧
  Observed s big 0 a.left ∧ Observed s big 16 a.middle ∧
  Observed s big 32 (if fits v then 4096#u64 else if fits u then 4112#u64 else a.literal) ∧
  Observed s big 40 (if fits v && fits u then 5#u64 else a.bitmap) ∧
  (∃ w, Observed s big 8 w ∧ Preserved a.dataWord v w) ∧
  (∃ w, Observed s big 24 w ∧ Preserved a.gotWord u w)

private theorem field (s : Slice Std.U8) (big : Bool) (i : Nat) (w : Std.U64)
    (h : (s.val.drop i).take 8 = (wire big w).val) : Observed s big i w :=
  ⟨_,h,readWire _ _⟩

private theorem fields (s : Slice Std.U8) (b : Image) (big : Bool)
    (image : s.val = b.contents big) :
    Observed s big 0 b.left ∧ Observed s big 16 b.middle ∧
    Observed s big 32 b.literal ∧ Observed s big 40 b.bitmap ∧
    Observed s big 8 b.dataWord ∧ Observed s big 24 b.gotWord := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply field
    rw [image]
    simp (disch := decide) [Image.contents, payload, List.take_append, List.drop_append,
      takeBlock, dropBlock]

private theorem observed (s : Slice Std.U8) (a : Image) (v u : Std.I64) (big : Bool)
    (image : s.val = (a.final v u).contents big) : Correct s a v u big := by
  obtain ⟨l,m,lit,bit,d,g⟩ := fields s _ big image
  exact ⟨image,l,m,lit,bit,⟨_,d,preserved a.dataWord v⟩,⟨_,g,preserved a.gotWord u⟩⟩

theorem joined (s : Slice Std.U8) (a : Image) (v u : Std.I64) (big : Bool)
    (image : s.val = a.contents big) :
    EqualLayout v a.dataWord u (fits v) (fits u) ∧
    planned (pending (fits v) (fits u)).fallback v a.dataWord (location true) u
      ⦃ result => ∃ p, result = .Ok p ∧
        publish s v a.dataWord u big (fits v || fits u) (hint (fits v) (fits u)).bytes p.words.slice
          ⦃ r => ∃ t, r = some (p.packed.val,t) ∧ Correct t a v u big ⦄ ⦄ := by
  have layout := relayout v a.dataWord u
  refine ⟨layout,?_⟩
  apply WP.spec_mono layout.2.2.2.2.2.1
  rintro _ ⟨p,rfl,packed,words,_⟩
  refine ⟨p,rfl,?_⟩
  apply WP.spec_mono (publishImage s a v u big p.words.slice image words)
  rintro _ ⟨t,rfl,out⟩
  exact ⟨t,by rw [packed],observed _ _ _ _ _ out⟩

#print axioms publishImage
#print axioms joined
end Relr.Extracted.AuthSites
