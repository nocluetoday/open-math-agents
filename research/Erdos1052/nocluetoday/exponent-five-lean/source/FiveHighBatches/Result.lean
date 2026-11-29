import FiveHighBatches.Proof000

namespace FiveHigh
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : 512 ∣ padicValNat 2 n ∨ padicValNat 2 n % 2 = 1) : False := by
  obtain ⟨P,C,start⟩ := initial_cases hn hc he hm ht
  exact Kernel.excluded139 C start
#print axioms excluded
end FiveHigh
