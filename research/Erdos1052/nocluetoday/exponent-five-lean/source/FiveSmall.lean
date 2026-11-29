import FiveClosure

/-! The exact unitary balance fails for every dyadic exponent at most 255.
The merged exponent sieve covers 10 through 255 except 11 and 13.
The small residual closures are checked separately. -/
namespace FiveClosure

theorem small_balance_excluded {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hm : m < 256) : False := by
  by_cases hcases : m ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({17,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,7,13,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,43,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({11,31,43,61,257} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61,683} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
    · apply closed_kill hP h3 E ({5,19,31,61,683,2731} : Finset ℕ) 64
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · decide +kernel
      · decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hcases
    have except : m ∉ ({11, 13} : Finset ℕ) := by simpa using (show m ≠ 11 ∧ m ≠ 13 by omega)
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E
      m (by omega) (by omega) except
    exact Nat.mod_eq_of_lt (by omega)

theorem small_excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hm : padicValNat 2 n < 256) : False := by
  obtain ⟨P,hP,h3,E⟩ := value_balance hn hc he
  exact small_balance_excluded hP h3 E hm

#print axioms small_excluded
end FiveClosure
