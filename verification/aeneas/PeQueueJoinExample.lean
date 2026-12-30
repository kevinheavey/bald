import PeQueueJoin
import PeQueueWitness

/-! The link of `PeQueueWitness` as the Lean linker sees it: what `selects_same` takes for granted is true of it, and its selection, run here, loads
the files that Bald loads. -/
open PeLink CoreLink PeQueueRust
open PeQueue (Setting Member)
namespace PeQueueJoin

/-- `xor eax, eax; ret` -/
def text : PeLink.Section := ⟨".text",0x60000020,some 16,3,⟨#[0x31,0xc0,0xc3]⟩,#[],none⟩
/-- The object of the command line. -/
def user : ObjectFile := ⟨"m.obj",some .x64,#[text],#[⟨"m",.inside 0,0,2,false,none⟩,⟨"a",.undefined,0,2,false,none⟩,⟨"d",.undefined,0,2,false,none⟩],["/alternatename:d=a"],0,#[]⟩
/-- The member of the first library. -/
def giver : ObjectFile := ⟨"first.lib(a.obj)",some .x64,#[text],#[⟨"a",.inside 0,0,2,false,none⟩,⟨"b",.inside 0,2,2,false,none⟩,⟨"c",.undefined,0,2,false,none⟩],[],0,#[]⟩

deriving instance DecidableEq for Selection
deriving instance DecidableEq for Claim
deriving instance DecidableEq for Offer
deriving instance DecidableEq for Demand
deriving instance DecidableEq for Summary

/-- The only entry of the second library. -/
def importer : ImportFile := ⟨"second.dll",.x64,"second.dll","c",.code,.named "c" 0⟩

/-! What the Lean linker reads in the files, and in the one that it makes for the alternate name. -/
theorem user_sums (join : Join Claim) (t : Table Claim) : user.summary (user.losers join t) = ⟨"m.obj",#[⟨"m",0,.regular⟩],#[⟨"a",1,true,true⟩,⟨"d",2,true,true⟩]⟩ := by
  rw [show user.losers join t = {} by simp [ObjectFile.losers,user,text]]
  decide +kernel
theorem giver_sums (join : Join Claim) (t : Table Claim) : giver.summary (giver.losers join t) = ⟨"first.lib(a.obj)",#[⟨"a",0,.regular⟩,⟨"b",1,.regular⟩],#[⟨"c",2,true,true⟩]⟩ := by
  rw [show giver.losers join t = {} by simp [ObjectFile.losers,giver,text]]
  decide +kernel
theorem stand_sums (join : Join Claim) (t : Table Claim) : (alternate ("d","a")).summary ((alternate ("d","a")).losers join t) =
    ⟨"</alternatename:d=a>",#[⟨"d",0,.fallback (some "a") false 3⟩],#[⟨"a",1,true,true⟩]⟩ := by
  rw [show (alternate ("d","a")).losers join t = {} by simp [ObjectFile.losers,alternate]]
  decide +kernel
theorem import_sums : importer.summary = ⟨"second.dll",#[⟨"__imp_c",0,.imported⟩,⟨"c",1,.imported⟩],#[]⟩ := by decide +kernel

theorem parts : "d=a".splitOn "=" = ["d","a"] := by
  rw [String.splitOn,ite_eq_right (by decide),String.splitOnAux,ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel),
    String.splitOnAux,ite_eq_right (by decide +kernel),ite_eq_left (by decide +kernel)]
  dsimp only
  rw [ite_eq_left (by decide +kernel),
    String.splitOnAux,ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel),String.splitOnAux,ite_eq_left (by decide +kernel)]
  decide +kernel

theorem user_words : user.values "include" = [] ∧ user.values "alternatename" = ["d=a"] ∧ user.libraries [] = ([],[]) := by decide +kernel
theorem giver_words : giver.values "include" = [] ∧ giver.values "alternatename" = [] ∧ giver.libraries [] = ([],[]) := by decide +kernel
theorem stand_words : (alternate ("d","a")).values "include" = [] ∧ (alternate ("d","a")).values "alternatename" = [] ∧ (alternate ("d","a")).libraries [] = ([],[]) := by decide +kernel
theorem user_needs : (user.symbols.toList.filter Symbol.needs).map (·.name) = ["a","d"] := by decide +kernel
theorem giver_needs : (giver.symbols.toList.filter Symbol.needs).map (·.name) = ["c"] := by decide +kernel
theorem stand_needs : ((alternate ("d","a")).symbols.toList.filter Symbol.needs).map (·.name) = ["a"] := by decide +kernel

/-- What the indexes of the libraries say, with places in the pool. -/
def rows0 : List (String × Nat) := [("a",1),("b",1)]
def rows1 : List (String × Nat) := [("__imp_c",5),("c",5)]
def pool : Pool PeLink.Task := #[none,some [.load (.object giver)],some [.offer rows1],none,none,some [.load (.import importer)]]
def shelves : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert "second.lib" 2
/-- The Lean linker, the command line read, and what is asked for besides. -/
def start : Choosing := {libraries := shelves}
def asks : Request := {inputs := [],defaults := ["second.lib"],entry := ["a"],offered := ["c"]}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000 in
/-- **The Lean linker's selection, run.** -/
theorem selected : ∃ r, selects asks start pool [.load (.object user),.offer rows0] = .ok r := by
  simp [selects,asks,rows0,rows1,pool,Choosing.walk,Walk.run,Walk.go,Choosing.step,Choosing.load,start,Resolved.load,user_sums,
    user_words.1,user_words.2.1,user_words.2.2,user_needs,giver_sums,giver_words.1,giver_words.2.1,giver_words.2.2,giver_needs,
    stand_sums,stand_words.1,stand_words.2.1,stand_words.2.2,stand_needs,import_sums,Table.add,Table.put,Table.need,Resolved.ask,
    Table.define,Table.demand,Resolved.join,bind,Except.bind,pure,Except.pure,Std.HashMap.getElem?_insert,Std.HashMap.getElem_insert,
    Std.HashMap.contains_insert,Table.supplier,Table.missing,Table.find?,parts,Pool.take,Pool.work?,Global.missing,Table.offer,shelves,
    leavesOut,Choosing.ask,Choosing.settle,Choosing.sorted,Choosing.substituteReady,Choosing.offers,Choosing.guesses,Choosing.importable,
    Choosing.supply,Choosing.slotless,Choosing.leads,Choosing.substitute,Table.undefined,throw,throwThe,MonadExceptOf.throw]

/-- What the numbers of the walk mean there. -/
def g : Setting :=
  { w := little, names := 6, spell := fun id => called[id]?.getD "", file := fun _ => .object user
    member := fun m => if m.1 = 0 then .object giver else .import importer
    -- Library 0 is on the command line, and 8 is the place of the only member of each library.
    place := fun m => 2*Nat.pair m.1 (m.2 ^^^ 8)+1, shelf := fun l => 2*l
    rows := fun l => if l = 0 then rows0 else if l = 1 then rows1 else [] }
def There (m : PeQueue.Member) : Prop := m = (0,8) ∨ m = (1,8)
def Read (l : Nat) : Prop := l = 0 ∨ l = 1
def Groupless (o : ObjectFile) : Prop := ∀ n : Nat, (o.sections[n]!).comdat = none

/-! Both read the same in the files. -/
theorem user_facts : readsOf wanting none = ⟨[4],[0,3],[],[],[(3,0)]⟩ := by simp [readsOf,names,wanting,parsed,PeQueueCases.few,pairs]
theorem giver_facts : readsOf giving none = ⟨[0,1],[2],[],[],[]⟩ := by simp [readsOf,names,giving,parsed,PeQueueCases.few,pairs]
theorem import_facts : readsOf importing none = ⟨[5,2],[],[],[],[]⟩ := by simp [readsOf,names,importing,parsed,PeQueueCases.few,pairs]

theorem user_reads : g.Describes Read shelves (.object user) (readsOf wanting none) := by
  rw [user_facts]
  refine .object (by simp [g]) (fun n => ?_) ?_ ?_ (by simp) (fun n l _ h => ?_) ?_ (by simp [g])
  · rw [show (user.summary {}).offers.toList.map (·.name) = [4].map g.spell by decide +kernel]
  · rw [user_words.1]; decide +kernel
  · rw [user_words.2.2]; rfl
  · rw [user_words.2.2]; rfl
  · unfold PeQueue.alternatesOf; rw [user_words.2.1]; simp [parts,g,called]
theorem giver_reads : g.Describes Read shelves (.object giver) (readsOf giving none) := by
  rw [giver_facts]
  refine .object (by simp only [g,List.mem_cons,List.not_mem_nil,or_false]; omega) (fun n => ?_) ?_ ?_ (by simp) (fun n l _ h => ?_) ?_ (by simp)
  · rw [show (giver.summary {}).offers.toList.map (·.name) = [0,1].map g.spell by decide +kernel]
  · rw [giver_words.1]; decide +kernel
  · rw [giver_words.2.2]; rfl
  · rw [giver_words.2.2]; rfl
  · unfold PeQueue.alternatesOf; rw [giver_words.2.1]; rfl
theorem import_reads : g.Describes Read shelves (.import importer) (readsOf importing none) := by
  rw [import_facts]
  exact .import (by simp [g]) (fun n => by rw [show importer.summary.offers.toList.map (·.name) = [5,2].map g.spell by decide +kernel]) rfl rfl rfl rfl

theorem fair : Fair g There Read shelves Groupless bytesOf where
  placed := {
    members := fun ⟨a,b⟩ ⟨c,d⟩ h => by
      have := Nat.pair_eq_pair.mp (show Nat.pair a (b ^^^ 8) = Nat.pair c (d ^^^ 8) by simp only [g] at h; omega)
      rw [this.1,Nat.xor_left_injective this.2]
    shelves := fun l l' h => by simp only [g] at h; omega
    apart := fun m l h => by simp only [g] at h; omega }
  spells := by decide +kernel
  ordered := by decide +kernel
  files := fun _ => user_reads
  members := by rintro m (rfl | rfl) <;> [exact giver_reads; exact import_reads]
  index := by rintro l (rfl | rfl) <;> simp [g,little,rows0,rows1,called,There] <;> decide
  inputs := by
    have user_ : Groupless user := fun n => by match n with | 0 => rfl | n+1 => simp [user]; rfl
    have giver_ : Groupless giver := fun n => by match n with | 0 => rfl | n+1 => simp [giver]; rfl
    intro j o h
    match j with
    | .file _ => cases h; exact user_
    | .library _ => cases h
    | .member m _ =>
      simp only [Setting.input,g] at h
      split at h <;> cases h
      exact giver_
  agree := fun a b h _ n c k k' _ hc => by rw [h n] at hc; cases hc
  stands := fun a _ b _ n => by simp [alternate]; rfl

/-- Both have the command line before them, and nothing else. -/
theorem begins : Between g There Read shelves Groupless bytesOf (fun _ => False) (errand.foldl (enter spot_.whole) (opening [])) start pool
    [.load (.object user),.offer rows0] where
  sim := {
    named := {
      exact_ := Table.empty_sound.exact
      has := fun id _ => by simp [PeQueue.Has,start,Table.find?,PeQueue.State.closed,errand,enter,opening]
      asks := fun id _ _ => by simp [PeQueue.Asks,start,Table.find?,errand,enter,opening]
      offered := fun id _ m h => by simp [errand,enter,opening] at h
      open_ := fun id _ _ => .inr (by simp [start]) }
    pooled := {
      aliased := fun id h => by simp [errand,enter,opening] at h
      settled := fun id h => by simp [errand,enter,opening] at h
      offered := fun id m h => by simp [errand,enter,opening] at h
      members := fun m there => by
        have none_ : ¬(errand.foldl (enter spot_.whole) (opening [])).takes m := by simp [PeQueue.State.takes,errand,enter,opening,spot_]
        refine ⟨fun h => absurd h none_,fun _ => ?_⟩
        rcases there with rfl | rfl <;> rfl
      shelves := by rintro l (rfl | rfl) <;> rfl
      work := .file (.library .nil)
      real := by simp [errand,enter,opening,PeQueue.Real,Read] }
    libraries := rfl
    bars := fun n l _ _ => by simp [start,leavesOut,errand,enter,opening]
    alts := ⟨[],rfl,rfl,by simp⟩ }
  filed := ⟨rfl,fun n g h => by simp [start,Table.find?] at h,fun b h => by simp [start] at h,fun b h => by simp [start] at h⟩
  plain := ⟨rfl,fun _ => rfl⟩
  asked := by constructor <;> simp [errand,enter,opening,spot_]
  taken := fun id h => by simp [errand,enter,opening] at h

/-- **The example for `selects_same`**: the Lean linker loads the object, both members that Bald loads, and its own file for the alternate name. -/
theorem joined (wide : System.Platform.numBits = 64) : ∃ r res, Ends g There Read shelves Groupless (errand.foldl (enter spot_.whole) (opening [])) r start res ∧
    r.loaded.filterMap spot_.member = [(0,8),(1,8)] := by
  obtain ⟨r,walks,loaded⟩ := walked wide
  obtain ⟨res,ran⟩ := selected
  exact ⟨r,res,selects_same fair all_hold.1 (q := asks) (x := ⟨[1],[0],[2]⟩) (by decide +kernel) (by decide +kernel) (by simp [asks,shelves,g]) (by simp [g]) (by simp [g])
    (by simp [Read]) walks begins ran,loaded⟩
#print axioms joined

end PeQueueJoin
