import SystemExampleRead
import SystemLinkGroups

/-! An object with a COMDAT group for the example of `SystemGroups`. The group `f` lists `.text.f`, and `.meta` describes this section with SHF_LINK_ORDER from outside the group.
The link has the object twice, and drops both sections of the second copy. -/
namespace SystemGroupsLink
open SystemLink LinkEvaluate
open Relr.Elf.Objects (FileInfo readInfoAs)
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def bytes : ByteArray := LinkShared.bytesOf [
  0x10102464c457f,0,0x1003e0001,0,0,0xb0,0x4000000000,0x5000600400000,0x200000001,0,0,0,0,0x2002200000001,0,1,0x6f72672e006600c3,0x747865742e007075,0x6174656d2e00662e,
  0x6261746d79732e00,0x6261747274732e00,0,0,0,0,0,0,0,0,0,0x1100000003,0,0,0x40,8,0x100000004,4,4,0x10000000a,0x206,0,0x80,1,0,1,0,0x100000012,0x82,0,0x48,8,2,8,0,0x200000018,0,0,
  0x50,0x30,0x100000005,8,0x18,0x300000020,0,0,0x81,0x28,0,1,0]

def info : FileInfo := ⟨#[⟨0,0,0,0,0,0,0,0⟩,⟨1,17,0,0x40,8,4,1,4⟩,⟨2,1,0x206,0x80,1,0,0,0⟩,⟨3,1,0x82,0x48,8,2,0,0⟩,⟨4,2,0,0x50,48,5,1,24⟩,⟨5,3,0,0x81,40,0,0,0⟩],4,
  #[⟨[],0,0,0,0,0⟩,⟨[102],2,0x22,0,0,1⟩]⟩

theorem read_info : readInfoAs 8 1 bytes = .ok info := by kernel_rfl

def file (path : String) : ObjectFile := ⟨path,.x86,0,#[⟨0,"",0,0,1,0,0,0,.empty,#[]⟩,⟨1,".group",17,0,4,8,4,4,.empty,#[]⟩,⟨2,".text.f",1,0x206,1,1,0,0,⟨#[0xc3]⟩,#[]⟩,
    ⟨3,".meta",1,0x82,8,8,0,2,⟨#[0,0,0,0,0,0,0,0]⟩,#[]⟩,⟨4,".symtab",2,0,8,48,24,5,.empty,#[]⟩,⟨5,".strtab",3,0,1,40,0,0,.empty,#[]⟩],
  #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"f",2,2,0,.inside 2,0,1,0⟩],[⟨"f",[2,3]⟩],[[2]],0,[],false,bytes,#[],false⟩

theorem read_one : ObjectFile.read "one.o" bytes = .ok (file "one.o") := (SystemExample.plain_is "one.o" bytes).trans (by kernel_rfl)
theorem read_two : ObjectFile.read "two.o" bytes = .ok (file "two.o") := (SystemExample.plain_is "two.o" bytes).trans (by kernel_rfl)

theorem signed : Groups.Signed bytes info := by
  intro s ms
  have : s = ⟨1,17,0,0x40,8,4,1,4⟩ := by
    have all : LinkObjects.groupHeaders bytes info true = [⟨1,17,0,0x40,8,4,1,4⟩] := by kernel_rfl
    rw [all] at ms; simpa using ms
  subst this
  exact ⟨_,[102],rfl,by kernel_rfl,by decide⟩

theorem groups_is : Groups.groups bytes info = [([102],[2])] := by kernel_rfl

def request : Request := {}
def run : CoreLink.Result Choosing := do
  let c ← request.begin_
  let c ← c.load (.object (file "one.o") true ((file "one.o").summary {}))
  c.load (.object (file "two.o") true ((file "two.o").summary {}))
def chosen : Choosing := run.toOption.getD {}

section
attribute [local cbv_eval] Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashSet.insertMany_cons Std.HashSet.insertMany_nil Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
theorem loads : run.toOption.isSome = true := by cbv
end

theorem history : ∃ x y l m, chosen.History request.base [] [.object (file "one.o") x l,.object (file "two.o") y m] := by
  obtain ⟨c,ran⟩ : ∃ c, run = .ok c := by
    have := loads
    cases h : run with
    | error => rw [h] at this; cases this
    | ok c => exact ⟨c,rfl⟩
  have is : chosen = c := by rw [chosen,ran]; rfl
  rw [is]
  unfold run at ran
  obtain ⟨c0,r0,ran⟩ := CoreLink.bind_ok.mp ran
  obtain ⟨c1,r1,r2⟩ := CoreLink.bind_ok.mp ran
  have h0 := (Request.begin_history r0).1
  obtain ⟨e1,i1,h1,_⟩ := Choosing.load_history h0 (supplied := {}) (x := .object (file "one.o") true ((file "one.o").summary {})) rfl r1
  obtain ⟨e2,i2,h2,_⟩ := Choosing.load_history h1 (supplied := {}) (x := .object (file "two.o") true ((file "two.o").summary {})) rfl r2
  cases e1 with
  | shared => cases i1
  | object o x l =>
  cases i1
  cases e2 with
  | shared => cases i2
  | object o y m =>
  cases i2
  exact ⟨x,y,l,m,h2⟩

theorem tables (x l y m) : Groups.Tables [.object (file "one.o") x l,.object (file "two.o") y m] (fun _ => bytes) fun _ => info := by
  intro p o tidy lost at_
  match p with
  | 0 => cases at_; exact ⟨rfl,Reader.retained read_one rfl read_info,Accepted.names read_one rfl read_info,signed⟩
  | 1 => cases at_; exact ⟨rfl,Reader.retained read_two rfl read_info,Accepted.names read_two rfl read_info,signed⟩
  | n+2 => cases at_

#print axioms history
#print axioms tables
end SystemGroupsLink
