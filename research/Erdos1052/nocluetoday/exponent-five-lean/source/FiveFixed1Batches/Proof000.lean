import FiveFixed1Batches.Part0000

/-! Assemble independently checked finite subtrees. -/
namespace FiveFixed1.Kernel
theorem excluded0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P [5, 31, 61] [3] 3 → False := by
  apply sharpSound C _ _ _ _ _ _ good0
  exact fun _ _ h => (List.not_mem_nil h).elim
end FiveFixed1.Kernel
