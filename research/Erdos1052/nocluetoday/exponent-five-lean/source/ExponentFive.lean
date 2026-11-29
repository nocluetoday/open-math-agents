import FiveHighBatches.Result
import FiveFixed1Batches.Result
import FiveFixed2Batches.Result
import FiveFixed3Batches.Result
import FivePartition

/-! A unitary perfect integer cannot have 3 as its only repeated odd prime
when the exponent at 3 is exactly five. -/
namespace FiveClosure

theorem exponent_five_excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5) : False := by
  by_cases hsmall : padicValNat 2 n < 256
  · exact small_excluded hn hc he hsmall
  have hm : 256 ≤ padicValNat 2 n := Nat.le_of_not_gt hsmall
  obtain ⟨P,hP,h3,E⟩ := value_balance hn hc he
  rcases partition hP h3 E with h | h | h | h | h
  · exact FiveHigh.excluded hn hc he hm (Or.inr h)
  · exact FiveFixed1.excluded hn hc he hm h
  · exact FiveFixed2.excluded hn hc he hm h
  · exact FiveFixed3.excluded hn hc he hm h
  · exact FiveHigh.excluded hn hc he hm (Or.inl h)

#print axioms exponent_five_excluded
end FiveClosure
