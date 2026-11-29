import FiveHighBatches.Part0000
import FiveHighBatches.Part0001
import FiveHighBatches.Part0002
import FiveHighBatches.Part0003
import FiveHighBatches.Part0004
import FiveHighBatches.Part0005
import FiveHighBatches.Part0006
import FiveHighBatches.Part0007
import FiveHighBatches.Part0008
import FiveHighBatches.Part0009
import FiveHighBatches.Part0010
import FiveHighBatches.Part0011
import FiveHighBatches.Part0012
import FiveHighBatches.Part0013
import FiveHighBatches.Part0014
import FiveHighBatches.Part0015
import FiveHighBatches.Part0016
import FiveHighBatches.Part0017
import FiveHighBatches.Part0018
import FiveHighBatches.Part0019
import FiveHighBatches.Part0020
import FiveHighBatches.Part0021
import FiveHighBatches.Part0022
import FiveHighBatches.Part0023
import FiveHighBatches.Part0024

/-! Assemble independently checked finite subtrees. -/
namespace FiveHigh.Kernel
theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 542 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [33554167, 4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 33554168 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4431871, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 4431872 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded3 C
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [69247, 18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 69248 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 542 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded5 C
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37, 19, 17, 13, 11, 7, 5, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded0 C
  · exact excluded4 C
  · exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [34303, 16381, 13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 34304 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded8 C
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [151, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61] [3] 152 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 192 → False := by
  apply sharpSound C _ _ _ _ _ _ good11
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good12
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [2096893, 1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 2096894 → False := by
  apply sharpSound C _ _ _ _ _ _ good13
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9344 → False := by
  apply sharpSound C _ _ _ _ _ _ good14
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded13 C
theorem excluded15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good15
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good16
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded14 C
  · exact excluded15 C
theorem excluded17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 16382 → False := by
  apply sharpSound C _ _ _ _ _ _ good17
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 12242 → False := by
  apply sharpSound C _ _ _ _ _ _ good18
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded17 C
theorem excluded19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6122 → False := by
  apply sharpSound C _ _ _ _ _ _ good19
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded18 C
theorem excluded20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 12554 → False := by
  apply sharpSound C _ _ _ _ _ _ good20
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good21
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded20 C
theorem excluded22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good22
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good23
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good24
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded23 C
theorem excluded25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1532 → False := by
  apply sharpSound C _ _ _ _ _ _ good25
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded19 C
  · exact excluded21 C
  · exact excluded22 C
  · exact excluded24 C
theorem excluded26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good26
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded11 C
  · exact excluded12 C
  · exact excluded16 C
  · exact excluded25 C
theorem excluded27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [3181, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 3182 → False := by
  apply sharpSound C _ _ _ _ _ _ good27
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 108632 → False := by
  apply sharpSound C _ _ _ _ _ _ good28
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good29
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 121952 → False := by
  apply sharpSound C _ _ _ _ _ _ good30
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded29 C
theorem excluded31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 132072 → False := by
  apply sharpSound C _ _ _ _ _ _ good31
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 195072 → False := by
  apply sharpSound C _ _ _ _ _ _ good32
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good33
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good34
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048448 → False := by
  apply sharpSound C _ _ _ _ _ _ good35
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good36
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded35 C
theorem excluded37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good37
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good38
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good39
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded38 C
theorem excluded40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 210944 → False := by
  apply sharpSound C _ _ _ _ _ _ good40
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded34 C
  · exact excluded36 C
  · exact excluded37 C
  · exact excluded39 C
theorem excluded41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good41
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good42
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded41 C
theorem excluded43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 407222 → False := by
  apply sharpSound C _ _ _ _ _ _ good43
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good44
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good45
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded44 C
theorem excluded46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good46
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded42 C
  · exact excluded43 C
  · exact excluded45 C
theorem excluded47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 372872 → False := by
  apply sharpSound C _ _ _ _ _ _ good47
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good48
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded31 C
  · exact excluded32 C
  · exact excluded33 C
  · exact excluded40 C
  · exact excluded46 C
  · exact excluded47 C
theorem excluded49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good49
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good50
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded28 C
  · exact excluded30 C
  · exact excluded48 C
  · exact excluded49 C
theorem excluded51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good51
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 5504 → False := by
  apply sharpSound C _ _ _ _ _ _ good52
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded50 C
  · exact excluded51 C
theorem excluded53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048448 → False := by
  apply sharpSound C _ _ _ _ _ _ good53
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good54
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1572608 → False := by
  apply sharpSound C _ _ _ _ _ _ good55
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good56
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded53 C
  · exact excluded54 C
  · exact excluded55 C
theorem excluded57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good57
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded56 C
theorem excluded58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 210944 → False := by
  apply sharpSound C _ _ _ _ _ _ good58
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good59
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded57 C
  · exact excluded58 C
theorem excluded60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 24572 → False := by
  apply sharpSound C _ _ _ _ _ _ good60
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6144 → False := by
  apply sharpSound C _ _ _ _ _ _ good61
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded59 C
  · exact excluded60 C
theorem excluded62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 56822 → False := by
  apply sharpSound C _ _ _ _ _ _ good62
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good63
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good64
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded62 C
  · exact excluded63 C
theorem excluded65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 15242 → False := by
  apply sharpSound C _ _ _ _ _ _ good65
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good66
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 243872 → False := by
  apply sharpSound C _ _ _ _ _ _ good67
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 16382 → False := by
  apply sharpSound C _ _ _ _ _ _ good68
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded66 C
  · exact excluded67 C
theorem excluded69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good69
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good70
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8808 → False := by
  apply sharpSound C _ _ _ _ _ _ good71
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded69 C
  · exact excluded70 C
theorem excluded72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good72
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 11744 → False := by
  apply sharpSound C _ _ _ _ _ _ good73
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded72 C
theorem excluded74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good74
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good75
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded74 C
theorem excluded76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good76
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 150344 → False := by
  apply sharpSound C _ _ _ _ _ _ good77
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 18794 → False := by
  apply sharpSound C _ _ _ _ _ _ good78
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded76 C
  · exact excluded77 C
theorem excluded79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good79
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good80
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good81
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded80 C
theorem excluded82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good82
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded81 C
theorem excluded83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good83
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good84
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded83 C
theorem excluded85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good85
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded84 C
theorem excluded86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 11744 → False := by
  apply sharpSound C _ _ _ _ _ _ good86
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded82 C
  · exact excluded85 C
theorem excluded87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good87
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good88
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded71 C
  · exact excluded73 C
  · exact excluded75 C
  · exact excluded78 C
  · exact excluded79 C
  · exact excluded86 C
  · exact excluded87 C
theorem excluded89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 368 → False := by
  apply sharpSound C _ _ _ _ _ _ good89
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded27 C
  · exact excluded52 C
  · exact excluded61 C
  · exact excluded64 C
  · exact excluded65 C
  · exact excluded68 C
  · exact excluded88 C
theorem excluded90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good90
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9398 → False := by
  apply sharpSound C _ _ _ _ _ _ good91
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded90 C
theorem excluded92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4811581, 2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4811582 → False := by
  apply sharpSound C _ _ _ _ _ _ good92
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good93
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded92 C
theorem excluded94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 75182 → False := by
  apply sharpSound C _ _ _ _ _ _ good94
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded93 C
theorem excluded95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1048574 → False := by
  apply sharpSound C _ _ _ _ _ _ good95
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good96
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded95 C
theorem excluded97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 52322 → False := by
  apply sharpSound C _ _ _ _ _ _ good97
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded96 C
theorem excluded98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 98048 → False := by
  apply sharpSound C _ _ _ _ _ _ good98
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good99
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded91 C
  · exact excluded94 C
  · exact excluded97 C
  · exact excluded98 C
theorem excluded100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 13184 → False := by
  apply sharpSound C _ _ _ _ _ _ good100
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 18794 → False := by
  apply sharpSound C _ _ _ _ _ _ good101
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 15824 → False := by
  apply sharpSound C _ _ _ _ _ _ good102
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good103
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded101 C
  · exact excluded102 C
theorem excluded104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 384 → False := by
  apply sharpSound C _ _ _ _ _ _ good104
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded99 C
  · exact excluded100 C
  · exact excluded103 C
theorem excluded105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good105
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good106
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded105 C
theorem excluded107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good107
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded106 C
theorem excluded108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 3182 → False := by
  apply sharpSound C _ _ _ _ _ _ good108
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 37592 → False := by
  apply sharpSound C _ _ _ _ _ _ good109
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1524 → False := by
  apply sharpSound C _ _ _ _ _ _ good110
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good111
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded109 C
  · exact excluded110 C
theorem excluded112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good112
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded89 C
  · exact excluded104 C
  · exact excluded107 C
  · exact excluded108 C
  · exact excluded111 C
theorem excluded113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [43, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 44 → False := by
  apply sharpSound C _ _ _ _ _ _ good113
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded26 C
  · exact excluded112 C
theorem excluded114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good114
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good115
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 262112 → False := by
  apply sharpSound C _ _ _ _ _ _ good116
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 9152 → False := by
  apply sharpSound C _ _ _ _ _ _ good117
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded114 C
  · exact excluded115 C
  · exact excluded116 C
theorem excluded118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1472 → False := by
  apply sharpSound C _ _ _ _ _ _ good118
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded117 C
theorem excluded119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 3301, 2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good119
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 2162 → False := by
  apply sharpSound C _ _ _ _ _ _ good120
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded119 C
theorem excluded121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good121
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded118 C
  · exact excluded120 C
theorem excluded122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good122
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 1628 → False := by
  apply sharpSound C _ _ _ _ _ _ good123
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded122 C
theorem excluded124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 104 → False := by
  apply sharpSound C _ _ _ _ _ _ good124
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded123 C
theorem excluded125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4194272 → False := by
  apply sharpSound C _ _ _ _ _ _ good125
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good126
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 26162 → False := by
  apply sharpSound C _ _ _ _ _ _ good127
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61] [3] 524 → False := by
  apply sharpSound C _ _ _ _ _ _ good128
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded125 C
  · exact excluded126 C
  · exact excluded127 C
theorem excluded129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good129
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 6008 → False := by
  apply sharpSound C _ _ _ _ _ _ good130
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded129 C
theorem excluded131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 4832 → False := by
  apply sharpSound C _ _ _ _ _ _ good131
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded130 C
theorem excluded132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 28388 → False := by
  apply sharpSound C _ _ _ _ _ _ good132
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good133
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded132 C
theorem excluded134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 824 → False := by
  apply sharpSound C _ _ _ _ _ _ good134
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [47, 43, 23, 19, 13, 11, 7, 5, 31, 61] [3] 48 → False := by
  apply sharpSound C _ _ _ _ _ _ good135
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded131 C
  · exact excluded133 C
  · exact excluded134 C
theorem excluded136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [23, 19, 13, 11, 7, 5, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good136
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded113 C
  · exact excluded121 C
  · exact excluded124 C
  · exact excluded128 C
  · exact excluded135 C
theorem excluded137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [19, 13, 11, 7, 5, 31, 61] [3] 20 → False := by
  apply sharpSound C _ _ _ _ _ _ good137
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded136 C
theorem excluded138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11, 7, 5, 31, 61] [3] 12 → False := by
  apply sharpSound C _ _ _ _ _ _ good138
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded7 C
  · exact excluded9 C
  · exact excluded10 C
  · exact excluded137 C
theorem excluded139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good139
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded138 C
end FiveHigh.Kernel
