import SystemExampleWrites

/-! The file as one number, from which evaluation reads single bytes quickly. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
def shape : {x : Nat × List (Nat × ByteArray) // own = paint x.1 x.2} := ⟨(_,_),rfl⟩
-- The bytes of the file are the digits of `whole`, the first one lowest. Lean computes and checks 128 of them at a time, which takes less memory.
noncomputable def part (n : Nat) : Nat := (List.range 128).foldr (fun p n' => (look shape.1.2 (128*n+p)).toNat + 256*n') 0
computed part0 : Nat := part 0
computed part1 : Nat := part 1
computed part2 : Nat := part 2
computed part3 : Nat := part 3
computed part4 : Nat := part 4
computed part5 : Nat := part 5
computed part6 : Nat := part 6
computed part7 : Nat := part 7
computed part8 : Nat := part 8
computed part9 : Nat := part 9
computed part10 : Nat := part 10
computed part11 : Nat := part 11
computed part12 : Nat := part 12
computed part13 : Nat := part 13
computed part14 : Nat := part 14
computed part15 : Nat := part 15
computed part16 : Nat := part 16
computed part17 : Nat := part 17
computed part18 : Nat := part 18
computed part19 : Nat := part 19
computed part20 : Nat := part 20
computed part21 : Nat := part 21
computed part22 : Nat := part 22
computed part23 : Nat := part 23
computed part24 : Nat := part 24
computed part25 : Nat := part 25
computed part26 : Nat := part 26
computed part27 : Nat := part 27
computed part28 : Nat := part 28
computed part29 : Nat := part 29
computed part30 : Nat := part 30
computed part31 : Nat := part 31
computed part32 : Nat := part 32
computed part33 : Nat := part 33
computed part34 : Nat := part 34
computed part35 : Nat := part 35
computed part36 : Nat := part 36
computed part37 : Nat := part 37
computed part38 : Nat := part 38
computed part39 : Nat := part 39
computed part40 : Nat := part 40
computed part41 : Nat := part 41
computed part42 : Nat := part 42
computed part43 : Nat := part 43
computed part44 : Nat := part 44
computed part45 : Nat := part 45
computed part46 : Nat := part 46
computed part47 : Nat := part 47
computed part48 : Nat := part 48
computed part49 : Nat := part 49
computed part50 : Nat := part 50
computed part51 : Nat := part 51
computed part52 : Nat := part 52
computed part53 : Nat := part 53
computed part54 : Nat := part 54
computed part55 : Nat := part 55
computed part56 : Nat := part 56
computed part57 : Nat := part 57
computed part58 : Nat := part 58
computed part59 : Nat := part 59
computed part60 : Nat := part 60
computed part61 : Nat := part 61
computed part62 : Nat := part 62
computed part63 : Nat := part 63
computed part64 : Nat := part 64
computed part65 : Nat := part 65
computed part66 : Nat := part 66
computed part67 : Nat := part 67
computed part68 : Nat := part 68
computed part69 : Nat := part 69
computed part70 : Nat := part 70
computed part71 : Nat := part 71
computed part72 : Nat := part 72
computed part73 : Nat := part 73
computed part74 : Nat := part 74
computed part75 : Nat := part 75
computed part76 : Nat := part 76
computed part77 : Nat := part 77
computed part78 : Nat := part 78
computed part79 : Nat := part 79
computed part80 : Nat := part 80
computed part81 : Nat := part 81
computed part82 : Nat := part 82
computed part83 : Nat := part 83
computed part84 : Nat := part 84
computed part85 : Nat := part 85
computed part86 : Nat := part 86
computed part87 : Nat := part 87
computed part88 : Nat := part 88
computed part89 : Nat := part 89
computed part90 : Nat := part 90
computed part91 : Nat := part 91
computed part92 : Nat := part 92
computed part93 : Nat := part 93
computed part94 : Nat := part 94
computed part95 : Nat := part 95
computed part96 : Nat := part 96
computed part97 : Nat := part 97
computed part98 : Nat := part 98
computed part99 : Nat := part 99
computed part100 : Nat := part 100
computed part101 : Nat := part 101
computed part102 : Nat := part 102
computed whole : Nat := part0 <<< 0 + part1 <<< 1024 + part2 <<< 2048 + part3 <<< 3072 + part4 <<< 4096 + part5 <<< 5120 + part6 <<< 6144 + part7 <<< 7168 + part8 <<< 8192 + part9 <<< 9216 + part10 <<< 10240 + part11 <<< 11264 + part12 <<< 12288 + part13 <<< 13312 + part14 <<< 14336 + part15 <<< 15360 + part16 <<< 16384 + part17 <<< 17408 + part18 <<< 18432 + part19 <<< 19456 + part20 <<< 20480 + part21 <<< 21504 + part22 <<< 22528 + part23 <<< 23552 + part24 <<< 24576 + part25 <<< 25600 + part26 <<< 26624 + part27 <<< 27648 + part28 <<< 28672 + part29 <<< 29696 + part30 <<< 30720 + part31 <<< 31744 + part32 <<< 32768 + part33 <<< 33792 + part34 <<< 34816 + part35 <<< 35840 + part36 <<< 36864 + part37 <<< 37888 + part38 <<< 38912 + part39 <<< 39936 + part40 <<< 40960 + part41 <<< 41984 + part42 <<< 43008 + part43 <<< 44032 + part44 <<< 45056 + part45 <<< 46080 + part46 <<< 47104 + part47 <<< 48128 + part48 <<< 49152 + part49 <<< 50176 + part50 <<< 51200 + part51 <<< 52224 + part52 <<< 53248 + part53 <<< 54272 + part54 <<< 55296 + part55 <<< 56320 + part56 <<< 57344 + part57 <<< 58368 + part58 <<< 59392 + part59 <<< 60416 + part60 <<< 61440 + part61 <<< 62464 + part62 <<< 63488 + part63 <<< 64512 + part64 <<< 65536 + part65 <<< 66560 + part66 <<< 67584 + part67 <<< 68608 + part68 <<< 69632 + part69 <<< 70656 + part70 <<< 71680 + part71 <<< 72704 + part72 <<< 73728 + part73 <<< 74752 + part74 <<< 75776 + part75 <<< 76800 + part76 <<< 77824 + part77 <<< 78848 + part78 <<< 79872 + part79 <<< 80896 + part80 <<< 81920 + part81 <<< 82944 + part82 <<< 83968 + part83 <<< 84992 + part84 <<< 86016 + part85 <<< 87040 + part86 <<< 88064 + part87 <<< 89088 + part88 <<< 90112 + part89 <<< 91136 + part90 <<< 92160 + part91 <<< 93184 + part92 <<< 94208 + part93 <<< 95232 + part94 <<< 96256 + part95 <<< 97280 + part96 <<< 98304 + part97 <<< 99328 + part98 <<< 100352 + part99 <<< 101376 + part100 <<< 102400 + part101 <<< 103424 + part102 <<< 104448
computed length : Nat := shape.1.1
theorem small : whole >>> (8*length) = 0 := by decide +kernel
def Same (q : Nat) : Prop := ((List.range 128).all fun p => (look shape.1.2 (128*q+p)).toNat == whole >>> (8*(128*q+p)) % 256) = true
noncomputable instance (q : Nat) : Decidable (Same q) := by unfold Same; infer_instance
private theorem same0 : Same 0 := by decide +kernel
private theorem same1 : Same 1 := by decide +kernel
private theorem same2 : Same 2 := by decide +kernel
private theorem same3 : Same 3 := by decide +kernel
private theorem same4 : Same 4 := by decide +kernel
private theorem same5 : Same 5 := by decide +kernel
private theorem same6 : Same 6 := by decide +kernel
private theorem same7 : Same 7 := by decide +kernel
private theorem same8 : Same 8 := by decide +kernel
private theorem same9 : Same 9 := by decide +kernel
private theorem same10 : Same 10 := by decide +kernel
private theorem same11 : Same 11 := by decide +kernel
private theorem same12 : Same 12 := by decide +kernel
private theorem same13 : Same 13 := by decide +kernel
private theorem same14 : Same 14 := by decide +kernel
private theorem same15 : Same 15 := by decide +kernel
private theorem same16 : Same 16 := by decide +kernel
private theorem same17 : Same 17 := by decide +kernel
private theorem same18 : Same 18 := by decide +kernel
private theorem same19 : Same 19 := by decide +kernel
private theorem same20 : Same 20 := by decide +kernel
private theorem same21 : Same 21 := by decide +kernel
private theorem same22 : Same 22 := by decide +kernel
private theorem same23 : Same 23 := by decide +kernel
private theorem same24 : Same 24 := by decide +kernel
private theorem same25 : Same 25 := by decide +kernel
private theorem same26 : Same 26 := by decide +kernel
private theorem same27 : Same 27 := by decide +kernel
private theorem same28 : Same 28 := by decide +kernel
private theorem same29 : Same 29 := by decide +kernel
private theorem same30 : Same 30 := by decide +kernel
private theorem same31 : Same 31 := by decide +kernel
private theorem same32 : Same 32 := by decide +kernel
private theorem same33 : Same 33 := by decide +kernel
private theorem same34 : Same 34 := by decide +kernel
private theorem same35 : Same 35 := by decide +kernel
private theorem same36 : Same 36 := by decide +kernel
private theorem same37 : Same 37 := by decide +kernel
private theorem same38 : Same 38 := by decide +kernel
private theorem same39 : Same 39 := by decide +kernel
private theorem same40 : Same 40 := by decide +kernel
private theorem same41 : Same 41 := by decide +kernel
private theorem same42 : Same 42 := by decide +kernel
private theorem same43 : Same 43 := by decide +kernel
private theorem same44 : Same 44 := by decide +kernel
private theorem same45 : Same 45 := by decide +kernel
private theorem same46 : Same 46 := by decide +kernel
private theorem same47 : Same 47 := by decide +kernel
private theorem same48 : Same 48 := by decide +kernel
private theorem same49 : Same 49 := by decide +kernel
private theorem same50 : Same 50 := by decide +kernel
private theorem same51 : Same 51 := by decide +kernel
private theorem same52 : Same 52 := by decide +kernel
private theorem same53 : Same 53 := by decide +kernel
private theorem same54 : Same 54 := by decide +kernel
private theorem same55 : Same 55 := by decide +kernel
private theorem same56 : Same 56 := by decide +kernel
private theorem same57 : Same 57 := by decide +kernel
private theorem same58 : Same 58 := by decide +kernel
private theorem same59 : Same 59 := by decide +kernel
private theorem same60 : Same 60 := by decide +kernel
private theorem same61 : Same 61 := by decide +kernel
private theorem same62 : Same 62 := by decide +kernel
private theorem same63 : Same 63 := by decide +kernel
private theorem same64 : Same 64 := by decide +kernel
private theorem same65 : Same 65 := by decide +kernel
private theorem same66 : Same 66 := by decide +kernel
private theorem same67 : Same 67 := by decide +kernel
private theorem same68 : Same 68 := by decide +kernel
private theorem same69 : Same 69 := by decide +kernel
private theorem same70 : Same 70 := by decide +kernel
private theorem same71 : Same 71 := by decide +kernel
private theorem same72 : Same 72 := by decide +kernel
private theorem same73 : Same 73 := by decide +kernel
private theorem same74 : Same 74 := by decide +kernel
private theorem same75 : Same 75 := by decide +kernel
private theorem same76 : Same 76 := by decide +kernel
private theorem same77 : Same 77 := by decide +kernel
private theorem same78 : Same 78 := by decide +kernel
private theorem same79 : Same 79 := by decide +kernel
private theorem same80 : Same 80 := by decide +kernel
private theorem same81 : Same 81 := by decide +kernel
private theorem same82 : Same 82 := by decide +kernel
private theorem same83 : Same 83 := by decide +kernel
private theorem same84 : Same 84 := by decide +kernel
private theorem same85 : Same 85 := by decide +kernel
private theorem same86 : Same 86 := by decide +kernel
private theorem same87 : Same 87 := by decide +kernel
private theorem same88 : Same 88 := by decide +kernel
private theorem same89 : Same 89 := by decide +kernel
private theorem same90 : Same 90 := by decide +kernel
private theorem same91 : Same 91 := by decide +kernel
private theorem same92 : Same 92 := by decide +kernel
private theorem same93 : Same 93 := by decide +kernel
private theorem same94 : Same 94 := by decide +kernel
private theorem same95 : Same 95 := by decide +kernel
private theorem same96 : Same 96 := by decide +kernel
private theorem same97 : Same 97 := by decide +kernel
private theorem same98 : Same 98 := by decide +kernel
private theorem same99 : Same 99 := by decide +kernel
private theorem same100 : Same 100 := by decide +kernel
private theorem same101 : Same 101 := by decide +kernel
private theorem same102 : Same 102 := by decide +kernel
theorem same_all : ∀ q ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102], Same q := by
  simp only [List.forall_mem_cons]
  exact ⟨same0,same1,same2,same3,same4,same5,same6,same7,same8,same9,same10,same11,same12,same13,same14,same15,same16,same17,same18,same19,same20,same21,same22,same23,same24,same25,same26,same27,same28,same29,same30,same31,same32,same33,same34,same35,same36,same37,same38,same39,same40,same41,same42,same43,same44,same45,same46,same47,same48,same49,same50,same51,same52,same53,same54,same55,same56,same57,same58,same59,same60,same61,same62,same63,same64,same65,same66,same67,same68,same69,same70,same71,same72,same73,same74,same75,same76,same77,same78,same79,same80,same81,same82,same83,same84,same85,same86,same87,same88,same89,same90,same91,same92,same93,same94,same95,same96,same97,same98,same99,same100,same101,same102,fun _ no => nomatch no⟩
theorem same (q : Nat) (lt : q < 103) : Same q := same_all q (show q ∈ List.range 103 from List.mem_range.mpr lt)
theorem table : ((List.range length).all fun p => (look shape.1.2 p).toNat == whole >>> (8*p) % 256) = true := by
  refine List.all_eq_true.mpr fun p mem => ?_
  have lt : p < 13096 := List.mem_range.mp mem
  have := List.all_eq_true.mp (same (p/128) (by omega)) (p%128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [show 128*(p/128)+p%128 = p from by omega] at this
/-- The same file, which evaluation reads from the number. -/
noncomputable opaque filePack : {b : ByteArray // b = own} := ⟨own,rfl⟩
noncomputable def file : ByteArray := filePack.1
theorem file_is : file = own := filePack.2
theorem file_size : file.size = length := by rw [file_is,shape.2,size_paint]; exact length_is
theorem file_bytes (p : Nat) : bytes file p = whole >>> (8*p) % 256 := by
  rw [file_is,shape.2,bytes_paint,length_is]
  split
  · rename_i h; simpa using List.all_eq_true.mp table p (List.mem_range.mpr h)
  · rename_i h
    have h := Nat.not_lt.mp h
    rw [show 8*p = 8*length+8*(p-length) from by omega,Nat.shiftRight_add,small]; simp
theorem file_extract (a b : Nat) : file.extract a b = ⟨((List.range (min b length - a)).map fun i => UInt8.ofNat (whole >>> (8*(a+i)) % 256)).toArray⟩ := by
  have e : file.extract a b = (paint shape.1.1 shape.1.2).extract a b := by rw [file_is,← shape.2]
  rw [e,extract_paint,length_is]
  apply ByteArray.ext
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i mem
  have h := List.mem_range.mp mem
  have t := List.all_eq_true.mp table (a+i) (List.mem_range.mpr (by omega))
  rw [← eq_of_beq t]; simp
attribute [cbv_opaque] file
attribute [cbv_eval] file_size file_bytes file_extract
end SystemExample
