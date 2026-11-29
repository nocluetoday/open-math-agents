import FiveFixed1Batches.Proof000

namespace FiveFixed1
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : 256 ≤ padicValNat 2 n) (ht : padicValNat 2 n % 4 = 2) : False := by
  obtain ⟨P,C,start⟩ := initial hn hc he hm ht
  exact Kernel.excluded0 C start
#print axioms excluded
end FiveFixed1
