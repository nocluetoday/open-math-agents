import FiveFixed3Batches.Part0000
import FiveFixed3Batches.Part0001
import FiveFixed3Batches.Part0002

/-! Assemble independently checked finite subtrees. -/
namespace FiveFixed3.Kernel
theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [24571, 8191, 6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 24572 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [6143, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 6144 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded0 C
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 367, 73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [73, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [367, 103, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 368 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [524287, 391711, 150343, 131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 524288 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 18793, 12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded5 C
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [12241, 9397, 8191, 6121, 3061, 1663, 1531, 733, 383, 367, 127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 12242 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 37, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded7 C
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [8191, 6007, 1471, 1213, 751, 607, 127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 8192 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [127, 103, 47, 23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 128 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded9 C
theorem excluded11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [23, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good11
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded3 C
  · exact excluded4 C
  · exact excluded8 C
  · exact excluded10 C
theorem excluded12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37, 19, 13, 7, 5, 11, 43, 257, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good12
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [7, 5, 11, 43, 257, 31, 61] [3] 8 → False := by
  apply sharpSound C _ _ _ _ _ _ good13
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded11 C
  · exact excluded12 C
theorem excluded14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [11, 43, 257, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good14
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded13 C
end FiveFixed3.Kernel
