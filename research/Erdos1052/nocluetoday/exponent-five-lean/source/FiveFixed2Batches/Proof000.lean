import FiveFixed2Batches.Part0000
import FiveFixed2Batches.Part0001

/-! Assemble independently checked finite subtrees. -/
namespace FiveFixed2.Kernel
theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [1213, 607, 367, 127, 23, 19, 13, 11, 7, 5, 17, 31, 61] [3] 1214 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [23, 19, 13, 11, 7, 5, 17, 31, 61] [3] 24 → False := by
  apply sharpSound C _ _ _ _ _ _ good1
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded0 C
theorem excluded2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [9133, 8191, 4567, 571, 191, 127, 73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 9134 → False := by
  apply sharpSound C _ _ _ _ _ _ good2
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [73, 37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 74 → False := by
  apply sharpSound C _ _ _ _ _ _ good3
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded2 C
theorem excluded4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [37, 19, 13, 11, 7, 5, 17, 31, 61] [3] 38 → False := by
  apply sharpSound C _ _ _ _ _ _ good4
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded3 C
theorem excluded5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [607, 103, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 608 → False := by
  apply sharpSound C _ _ _ _ _ _ good5
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [131071, 8191, 1663, 751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 131072 → False := by
  apply sharpSound C _ _ _ _ _ _ good6
  exact fun _ _ h => (List.not_mem_nil h).elim
theorem excluded7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [751, 607, 127, 47, 43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 752 → False := by
  apply sharpSound C _ _ _ _ _ _ good7
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded6 C
theorem excluded8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [43, 19, 13, 11, 7, 5, 17, 31, 61] [3] 44 → False := by
  apply sharpSound C _ _ _ _ _ _ good8
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded5 C
  · exact excluded7 C
theorem excluded9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [13, 11, 7, 5, 17, 31, 61] [3] 14 → False := by
  apply sharpSound C _ _ _ _ _ _ good9
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact excluded1 C
  · exact excluded4 C
  · exact excluded8 C
theorem excluded10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [17, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good10
  intro X N h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  exact excluded9 C
end FiveFixed2.Kernel
